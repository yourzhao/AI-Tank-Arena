/*
 * Aegis / 神盾 — AI 坦克竞技场 v1
 * 单文件、同步、无依赖。入口 decide(state, api)。
 * 连续碰撞预测 + 有限时域避险 + 提前量 / 双墙反弹射击。
 * 仅保存本局历史；不修改 state、地图或规则。
 */
var AegisController = (function () {
  'use strict';
  var PI = Math.PI, TAU = 2 * PI, DT = 0.1, STEPS = 18;
  var cache = null, history = Object.create(null), tick = 0;
  var previousTime = -1, lastMove = null, lockedShot = null;
  var route = null, routeTick = -100, visits = null;
  var R, M, E, B, S, API, work, shotWork;
  function clamp(x, a, b) { return x < a ? a : x > b ? b : x; }
  function wrap(a) { a %= TAU; return a > PI ? a - TAU : a < -PI ? a + TAU : a; }
  function sq(x) { return x * x; }
  function distance(a, b) { return Math.sqrt(sq(a.x - b.x) + sq(a.y - b.y)); }
  function turn(a, b, d) { return a + clamp(wrap(b - a), -d, d); }
  function finite(x, fallback) { return typeof x === 'number' && isFinite(x) ? x : fallback; }
  function pointSegment(x, y, ax, ay, bx, by) {
    var dx = bx - ax, dy = by - ay;
    var t = clamp(((x - ax) * dx + (y - ay) * dy) / (dx * dx + dy * dy || 1), 0, 1);
    return sq(x - ax - t * dx) + sq(y - ay - t * dy);
  }
  function initialize(map) {
    var size = map.cell || 100, nx = Math.max(1, Math.ceil(map.width / size));
    var ny = Math.max(1, Math.ceil(map.height / size)), bins = new Array(nx * ny);
    for (var i = 0; i < bins.length; i++) bins[i] = [];
    var walls = [], pad = Math.max(R.radius, R.shell) + R.wall / 2 + 2;
    for (i = 0; i < map.walls.length; i++) {
      var a = map.walls[i], dx = a[2] - a[0], dy = a[3] - a[1];
      var len = Math.sqrt(dx * dx + dy * dy);
      if (len < 0.0001) continue;
      var w = {ax:a[0], ay:a[1], bx:a[2], by:a[3], ux:dx / len, uy:dy / len, len:len};
      var index = walls.length; walls.push(w);
      var x0 = clamp(Math.floor((Math.min(a[0], a[2]) - pad) / size), 0, nx - 1);
      var x1 = clamp(Math.floor((Math.max(a[0], a[2]) + pad) / size), 0, nx - 1);
      var y0 = clamp(Math.floor((Math.min(a[1], a[3]) - pad) / size), 0, ny - 1);
      var y1 = clamp(Math.floor((Math.max(a[1], a[3]) + pad) / size), 0, ny - 1);
      for (var y = y0; y <= y1; y++) for (var x = x0; x <= x1; x++) bins[y * nx + x].push(index);
    }
    cache = {seed:map.seed, width:map.width, height:map.height, wallCount:map.walls.length,
      size:size, nx:nx, ny:ny, bins:bins, walls:walls, seen:new Int32Array(walls.length), stamp:0,
      graph:map.graph || [], cols:map.cols || nx, rows:map.rows || ny};
    history = Object.create(null); tick = 0; lastMove = null; lockedShot = null;
    route = null; routeTick = -100; visits = new Float64Array(cache.cols * cache.rows);
  }
  // Sweep a point against the capsule formed by a wall and the object's radius.
  // The same continuous query is used for bullets, tank sliding, and sight lines.
  function cast(x, y, dx, dy, radius) {
    work++;
    var c = cache, rr = radius + R.wall / 2, best = 1.000001, normalX = 0, normalY = 0, wallId = -1;
    var aa = dx * dx + dy * dy;
    if (aa < 1e-12) return null;
    var stamp = ++c.stamp;
    if (stamp > 2000000000) { c.seen.fill(0); c.stamp = stamp = 1; }
    var gx = clamp(Math.floor(x / c.size), 0, c.nx - 1), gy = clamp(Math.floor(y / c.size), 0, c.ny - 1);
    var sx = dx > 0 ? 1 : -1, sy = dy > 0 ? 1 : -1;
    var tx = Math.abs(dx) < 1e-10 ? Infinity : (((sx > 0 ? gx + 1 : gx) * c.size) - x) / dx;
    var ty = Math.abs(dy) < 1e-10 ? Infinity : (((sy > 0 ? gy + 1 : gy) * c.size) - y) / dy;
    var dtx = Math.abs(c.size / dx), dty = Math.abs(c.size / dy);
    for (var gridSteps = 0; gridSteps < c.nx + c.ny + 4; gridSteps++) {
      var bin = c.bins[gy * c.nx + gx];
      for (var k = 0; k < bin.length; k++) {
        var id = bin[k]; if (c.seen[id] === stamp) continue; c.seen[id] = stamp;
        var w = c.walls[id], qx = x - w.ax, qy = y - w.ay;
        var along = qx * w.ux + qy * w.uy, across = -qx * w.uy + qy * w.ux;
        var va = dx * w.ux + dy * w.uy, vn = -dx * w.uy + dy * w.ux;
        if (Math.abs(vn) > 1e-10) {
          var side = vn > 0 ? -1 : 1;
          var t = (side * rr - across) / vn;
          if (t < 0 && Math.abs(across) < rr && across * vn < 0) t = 0;
          var u = along + va * t;
          if (t >= -1e-9 && t < best && u >= 0 && u <= w.len) {
            best = Math.max(0, t); normalX = -w.uy * side; normalY = w.ux * side; wallId = id;
          }
        }
        for (var end = 0; end < 2; end++) {
          var ex = x - (end ? w.bx : w.ax), ey = y - (end ? w.by : w.ay);
          var bb = ex * dx + ey * dy, cc = ex * ex + ey * ey - rr * rr;
          if (bb >= 0) continue;
          var disc = bb * bb - aa * cc;
          if (disc < 0) continue;
          var et = cc <= 0 ? 0 : (-bb - Math.sqrt(disc)) / aa;
          if (et >= 0 && et < best) {
            var hx = ex + et * dx, hy = ey + et * dy, hn = Math.sqrt(hx * hx + hy * hy) || 1;
            best = et; normalX = hx / hn; normalY = hy / hn; wallId = id;
          }
        }
      }
      var next = Math.min(tx, ty);
      if (best <= next + 1e-9 || next > 1) break;
      if (tx < ty) { gx += sx; tx += dtx; } else { gy += sy; ty += dty; }
      if (gx < 0 || gx >= c.nx || gy < 0 || gy >= c.ny) break;
    }
    return wallId >= 0 && best <= 1 ? {t:best, nx:normalX, ny:normalY, wall:wallId} : null;
  }
  function clear(a, b, radius) { return !cast(a.x, a.y, b.x - a.x, b.y - a.y, radius === undefined ? R.shell : radius); }
  function slide(p, dx, dy) {
    for (var i = 0; i < 3; i++) {
      var h = cast(p.x, p.y, dx, dy, R.radius + 0.15);
      if (!h) { p.x += dx; p.y += dy; return; }
      var f = Math.max(0, h.t - 0.001);
      p.x += dx * f; p.y += dy * f;
      dx *= 1 - f; dy *= 1 - f;
      var into = dx * h.nx + dy * h.ny;
      if (into < 0) { dx -= into * h.nx; dy -= into * h.ny; }
      if (dx * dx + dy * dy < 0.00001) return;
    }
  }
  function trace(x, y, vx, vy, duration, bounces, uncertainty, offset) {
    var result = [], time = offset || 0, endTime = time + duration, ricochets = bounces || 0;
    for (var i = 0; i < 22 && time < endTime - 0.00001; i++) {
      var left = endTime - time, dx = vx * left, dy = vy * left;
      var hit = cast(x, y, dx, dy, R.shell), part = hit ? hit.t : 1;
      var ex = x + dx * part, ey = y + dy * part, finish = time + left * part;
      if (finish > time + 1e-7) result.push({x:x,y:y,ex:ex,ey:ey,t:time,end:finish,
        uncertainty:(uncertainty || 0) + 2.5 * (ricochets - (bounces || 0)), bounce:ricochets});
      if (!hit || ricochets >= R.bounces) break;
      var dot = vx * hit.nx + vy * hit.ny;
      vx -= 2 * dot * hit.nx; vy -= 2 * dot * hit.ny;
      x = ex + hit.nx * 0.035; y = ey + hit.ny * 0.035;
      time = finish + 0.00001; ricochets++;
    }
    return result;
  }
  function cell(p) {
    return clamp(Math.floor(p.y / cache.size), 0, cache.rows - 1) * cache.cols +
      clamp(Math.floor(p.x / cache.size), 0, cache.cols - 1);
  }
  function center(id) { return {x:(id % cache.cols + 0.5) * cache.size, y:(Math.floor(id / cache.cols) + 0.5) * cache.size}; }
  function bfs(start) {
    var n = cache.cols * cache.rows, ds = new Int32Array(n), prev = new Int32Array(n), q = new Int32Array(n);
    ds.fill(-1); prev.fill(-1); ds[start] = 0; q[0] = start;
    for (var head = 0, tail = 1; head < tail; head++) {
      var u = q[head], neighbors = cache.graph[u] || [];
      for (var j = 0; j < neighbors.length; j++) {
        var v = neighbors[j];
        if (v < 0 || v >= n || ds[v] >= 0) continue;
        ds[v] = ds[u] + 1; prev[v] = u; q[tail++] = v;
      }
    }
    return {d:ds,prev:prev};
  }
  function updateEnemies() {
    E = [];
    var enemies = S.enemies || [];
    for (var i = 0; i < enemies.length; i++) {
      var e = enemies[i]; if (e.alive === false) continue;
      var old = history[e.id], elapsed = old ? S.time - old.time : 0;
      var vx = finite(e.vx, 0), vy = finite(e.vy, 0), speed = Math.sqrt(vx * vx + vy * vy);
      var omega = old && elapsed > 0 && elapsed < 0.5 ? clamp(wrap(e.dir - old.dir) / elapsed, -R.turn, R.turn) : 0;
      var stable = old ? old.stable : 0;
      if (old && sq(vx - old.vx) + sq(vy - old.vy) < 200 && Math.abs(omega) < 0.2) stable = Math.min(3, stable + elapsed);
      else stable = Math.max(0, stable - 0.3);
      history[e.id] = {time:S.time,dir:e.dir,vx:vx,vy:vy,stable:stable};
      var pred = [{x:e.x,y:e.y}], p = {x:e.x,y:e.y}, direction = speed > 2 ? Math.atan2(vy,vx) : e.dir;
      speed = Math.min(speed, R.speed * 1.05);
      for (var j = 1; j <= 36; j++) {
        direction += omega * DT * Math.exp(-j * DT * 1.8);
        if (speed > 1) slide(p, Math.cos(direction) * speed * DT, Math.sin(direction) * speed * DT);
        pred.push({x:p.x,y:p.y});
      }
      var visible = clear(M,e), d = distance(M,e);
      E.push({tank:e,pred:pred,speed:speed,stable:stable,omega:omega,d:d,visible:visible,
        priority:(visible ? 160 : 0) - d * 0.18 + (e.cooldown || 0) * 25 + stable * 8});
    }
    E.sort(function(a,b){return b.priority-a.priority;});
  }
  function predict(e, t) {
    var f = clamp(t / DT, 0, e.pred.length - 1), j = Math.floor(f), k = Math.min(j + 1, e.pred.length - 1);
    return {x:e.pred[j].x + (e.pred[k].x-e.pred[j].x)*(f-j),y:e.pred[j].y+(e.pred[k].y-e.pred[j].y)*(f-j)};
  }
  function navigation() {
    var here = cell(M); visits[here] += DT;
    if (!E.length) return {point:{x:M.x,y:M.y},target:null};
    var target = E[0].tank;
    if (!route || tick - routeTick >= 5 || route.enemyCount !== E.length || distance(M, route.point) < 16) {
      var from = bfs(here), enemyFields = [];
      for (var i = 0; i < E.length; i++) enemyFields.push(bfs(cell(E[i].tank)).d);
      var choices = [], duel = E.length === 1;
      for (var c = 0; c < from.d.length; c++) {
        var travel = from.d[c]; if (travel < 0 || travel > (duel ? 5 : 4)) continue;
        var nearest = 1000, pressure = 0;
        for (i = 0; i < enemyFields.length; i++) {
          var dd = enemyFields[i][c]; if (dd < 0) continue;
          nearest = Math.min(nearest, dd); pressure += Math.max(0, 3 - dd);
        }
        var degree = (cache.graph[c] || []).length, p = center(c);
        var desired = duel ? 1 : E.length >= 4 ? 4 : 2.5;
        var score = -Math.abs(nearest - desired) * (duel ? 23 : 14) - travel * 3.5 - pressure * (duel ? 0 : 10);
        score += Math.min(3, degree) * 3 - (degree <= 1 ? 10 : 0) - Math.min(15, visits[c] * 0.7);
        if (c === here) score += 2;
        if (S.remaining < 15) score -= nearest * 7;
        choices.push({id:c,p:p,score:score});
      }
      choices.sort(function(a,b){return b.score-a.score;});
      var best = null;
      for (var z = 0; z < Math.min(10, choices.length); z++) {
        var choice = choices[z], exposed = 0;
        for (i = 0; i < E.length; i++) {
          if (distance(choice.p,E[i].tank) < 850 && clear(choice.p,E[i].tank)) exposed++;
        }
        choice.score -= Math.max(0,exposed-1) * 25;
        if (duel && exposed === 1 && distance(choice.p,target) > 170) choice.score += 12;
        if (!best || choice.score > best.score) best = choice;
      }
      var goal = best ? best.id : here, next = goal;
      while (from.prev[next] >= 0 && from.prev[next] !== here) next = from.prev[next];
      var point = center(next);
      if (next === here) {
        if (duel && !E[0].visible) {
          var path = API && API.path ? API.path(M,target) : [];
          if (path && path.length) point = {x:path[0].x,y:path[0].y};
        } else if (E[0].visible && distance(M,target) < 170) {
          var away = Math.atan2(M.y-target.y,M.x-target.x);
          var retreat = {x:M.x+Math.cos(away)*65,y:M.y+Math.sin(away)*65};
          if (clear(M,retreat,R.radius+0.2)) point = retreat;
        }
      }
      if (!clear(M,point,R.radius+0.3)) point = center(here);
      route = {point:point,goal:goal,enemyCount:E.length}; routeTick=tick;
    }
    return {point:route.point,target:target};
  }
  function emptyField() { var f=[]; for(var i=0;i<STEPS;i++) f.push([]); return f; }
  function putTrace(field, segments, weight, owner, synthetic) {
    for(var j=0;j<segments.length;j++) {
      var s=segments[j], start=Math.max(0,Math.floor(s.t/DT)), finish=Math.min(STEPS-1,Math.floor(s.end/DT));
      for(var k=start;k<=finish;k++) {
        var ta=Math.max(k*DT,s.t), tb=Math.min((k+1)*DT,s.end); if(tb-ta<1e-8) continue;
        var fa=(ta-s.t)/(s.end-s.t), fb=(tb-s.t)/(s.end-s.t);
        field[k].push({x:s.x+(s.ex-s.x)*fa,y:s.y+(s.ey-s.y)*fa,
          dx:(s.ex-s.x)*(fb-fa),dy:(s.ey-s.y)*(fb-fa),a:(ta-k*DT)/DT,b:(tb-k*DT)/DT,
          margin:Math.min(13,s.uncertainty+ta*1.3),weight:weight,own:owner===M.id,
          outbound:owner===M.id&&s.bounce===0,synthetic:!!synthetic});
      }
    }
  }
  function dangerField() {
    var field=emptyField(); B=S.bullets||[];
    for(var i=0;i<B.length;i++) {
      var b=B[i], life=R.lifetime-finite(b.age,0)/R.hz;
      if(life<=0) continue;
      putTrace(field,trace(b.x,b.y,b.vx,b.vy,Math.min(STEPS*DT,life),b.bounces||0,1.0),1,b.owner,false);
    }
    // A ready enemy's present barrel is an observable threat, even before firing.
    for(i=0;i<Math.min(E.length,5);i++) {
      var e=E[i].tank, wait=Math.max(0.045,finite(e.cooldown,0)), gap=distance(M,e);
      if(wait>0.45 || gap>650) continue;
      var flying=0;
      for(var bi=0;bi<B.length;bi++)if(B[bi].owner===e.id)flying++;
      if(flying>=R.maxShots)continue;
      var delta=Math.abs(wrap(Math.atan2(M.y-e.y,M.x-e.x)-e.gun));
      if(!E[i].visible)continue;
      if(delta<0.5) {
        var mx=e.x+Math.cos(e.gun)*(R.radius+R.shell+2), my=e.y+Math.sin(e.gun)*(R.radius+R.shell+2);
        if(!cast(e.x,e.y,mx-e.x,my-e.y,R.shell))
          putTrace(field,trace(mx,my,Math.cos(e.gun)*R.shotSpeed,Math.sin(e.gun)*R.shotSpeed,0.9,0,2,wait),0.14,e.id,true);
      }
      // Anticipate a barrel that can turn onto us before the next few decisions.
      // This is a soft threat: an existing real shell always has higher priority.
      var launch=Math.max(wait,Math.max(0,delta-0.06)/R.turret+0.035);
      if(launch>0.5)continue;
      var ep=predict(E[i],launch), lead=Math.min(0.8,launch+gap/R.shotSpeed)*0.65;
      var px=M.x+finite(M.vx,0)*lead,py=M.y+finite(M.vy,0)*lead;
      var direction=Math.atan2(py-ep.y,px-ep.x);
      if(delta<0.12&&Math.abs(wrap(direction-e.gun))<0.10)continue;
      mx=ep.x+Math.cos(direction)*(R.radius+R.shell+2);my=ep.y+Math.sin(direction)*(R.radius+R.shell+2);
      if(!cast(ep.x,ep.y,mx-ep.x,my-ep.y,R.shell))
        putTrace(field,trace(mx,my,Math.cos(direction)*R.shotSpeed,Math.sin(direction)*R.shotSpeed,0.9,0,1,launch),0.09,e.id,true);
    }
    return field;
  }
  function makeControl(angle, hold) {
    var f=Math.abs(wrap(angle-M.dir)), r=Math.abs(wrap(angle+PI-M.dir));
    return {heading:wrap(r+0.02<f?angle+PI:angle),move:r+0.02<f?-1:1,hold:hold||10};
  }
  function movementOptions(nav) {
    var list=[{heading:M.dir,move:0,hold:10}];
    function add(a) {
      var c=makeControl(a,10);
      for(var i=1;i<list.length;i++) if(list[i].move===c.move&&Math.abs(wrap(list[i].heading-c.heading))<0.08)return;
      list.push(c);
    }
    add(Math.atan2(nav.point.y-M.y,nav.point.x-M.x));
    if(lastMove&&lastMove.move) add(lastMove.heading+(lastMove.move<0?PI:0));
    for(var i=0;i<12;i++)add(M.dir+i*TAU/12);
    for(i=0;i<Math.min(2,E.length);i++) {
      if(!E[i].visible)continue;
      var a=Math.atan2(E[i].tank.y-M.y,E[i].tank.x-M.x); add(a+PI/2);add(a-PI/2);
    }
    var nearest=null, nearestD=Infinity;
    for(i=0;i<B.length;i++) {
      var d=pointSegment(M.x,M.y,B[i].x,B[i].y,B[i].x+B[i].vx*.7,B[i].y+B[i].vy*.7);
      if(d<nearestD){nearestD=d;nearest=B[i];}
    }
    if(nearest){var ba=Math.atan2(nearest.vy,nearest.vx);add(ba+PI/2);add(ba-PI/2);}
    return list;
  }
  function evaluateMovement(control, field, nav, cutoff) {
    var p={x:M.x,y:M.y}, dir=M.dir, score=0, risk=0, hits=0, first=Infinity;
    var path=[{x:p.x,y:p.y}], travel=0;
    for(var k=0;k<STEPS;k++) {
      var ox=p.x,oy=p.y,move=k*DT<control.hold?control.move:0;
      for(var sub=0;sub<2;sub++) {
        dir=turn(dir,control.heading,R.turn*DT/2);
        if(move) slide(p,Math.cos(dir)*R.speed*DT/2*move,Math.sin(dir)*R.speed*DT/2*move);
      }
      path.push({x:p.x,y:p.y}); var dx=p.x-ox,dy=p.y-oy; travel+=Math.sqrt(dx*dx+dy*dy);
      var threats=field[k];
      for(var j=0;j<threats.length;j++) {
        var b=threats[j], rx=ox+dx*b.a-b.x,ry=oy+dy*b.a-b.y;
        var rdx=dx*(b.b-b.a)-b.dx,rdy=dy*(b.b-b.a)-b.dy;
        var t=clamp(-(rx*rdx+ry*rdy)/(rdx*rdx+rdy*rdy||1),0,1);
        var dd=sq(rx+rdx*t)+sq(ry+rdy*t), radius=R.radius+R.shell+b.margin;
        var when=(k+b.a+(b.b-b.a)*t)*DT, decay=1/(1+when*when*1.9);
        if(dd<radius*radius) {
          var value=(3200+1600*(1-dd/(radius*radius)))*decay*b.weight;
          score+=value;risk+=value;
          if(!b.synthetic){hits++;first=Math.min(first,when);}
        } else if(dd<sq(radius+24)&&!b.outbound) {
          var near=65*sq(1-(Math.sqrt(dd)-radius)/24)*decay*b.weight;
          score+=near;risk+=near;
        }
      }
      // Avoid body overlap and needless close-range crossfire.
      if(k===4||k===10||k===17) {
        for(j=0;j<E.length;j++) {
          var ep=E[j].pred[Math.min(k+1,E[j].pred.length-1)];
          var ds=sq(p.x-ep.x)+sq(p.y-ep.y);
          if(ds<sq(R.radius*2+7))score+=180;
          else if(ds<sq(105)&&E[j].visible)score+=(105-Math.sqrt(ds))*0.35;
        }
      }
      if(score>cutoff+500&&first<0.5) return {score:score,risk:risk,hits:hits,first:first,control:control,path:path};
    }
    var initial=distance(M,nav.point), final=distance(p,nav.point);
    score+=(final-initial)*(E.length===1?0.30:0.20);
    var displacement=distance(M,p);
    if(control.move && travel<15)score+=19;
    if(control.move && displacement<8)score+=8;
    if(lastMove && control.move!==lastMove.move)score+=1.2;
    if(lastMove)score+=Math.abs(wrap(control.heading-lastMove.heading))*0.6;
    for(var z=0;z<Math.min(3,E.length);z++) {
      var en=E[z]; if(!en.visible)continue;
      var pa=path[Math.min(5,path.length-1)], ex=en.tank.x-M.x,ey=en.tank.y-M.y;
      var lateral=Math.abs((pa.x-M.x)*ey-(pa.y-M.y)*ex)/(en.d||1);
      var ready=clamp(1.2-finite(en.tank.cooldown,0),0.1,1.2);
      score+=Math.max(0,27-lateral)*ready*(en.d<450?0.72:0.28);
    }
    return {score:score,risk:risk,hits:hits,first:first,control:control,path:path};
  }
  function chooseMovement(field,nav,options) {
    var best=null,ranked=[];
    for(var i=0;i<options.length;i++) {
      var candidate=evaluateMovement(options[i],field,nav,best?best.score:Infinity);
      ranked.push(candidate);if(!best||candidate.score<best.score)best=candidate;
    }
    ranked.sort(function(a,b){return a.score-b.score;});
    // Receding-horizon braking: do not reject a good first move just because
    // holding the throttle for the entire horizon would meet a later bullet.
    for(i=0;i<Math.min(3,ranked.length);i++) {
      var base=ranked[i].control;if(!base.move)continue;
      for(var j=0;j<2;j++) {
        var c={heading:base.heading,move:base.move,hold:j?0.8:0.35};
        var v=evaluateMovement(c,field,nav,best.score);if(v.score<best.score)best=v;
      }
    }
    return best;
  }
  function muzzle(angle) {
    var reach=R.radius+R.shell+2,dx=Math.cos(angle)*reach,dy=Math.sin(angle)*reach;
    if(cast(M.x,M.y,dx,dy,R.shell))return null;
    return {x:M.x+dx,y:M.y+dy};
  }
  function shotTrace(angle,duration) {
    var m=muzzle(angle);if(!m)return [];
    return trace(m.x,m.y,Math.cos(angle)*R.shotSpeed,Math.sin(angle)*R.shotSpeed,
      Math.min(duration,R.lifetime),0,0.35);
  }
  function assessShot(angle, enemy, segments) {
    shotWork++;
    segments=segments||shotTrace(angle,3.4);
    var best=0,hitTime=0,bounce=0,miss=Infinity;
    var limit=R.radius+R.shell;
    for(var i=0;i<segments.length;i++) {
      var s=segments[i];if(s.bounce>4)break;
      var k0=Math.max(0,Math.floor(s.t/DT)),k1=Math.min(enemy.pred.length-2,Math.floor(s.end/DT));
      for(var k=k0;k<=k1;k++) {
        var ta=Math.max(k*DT,s.t),tb=Math.min((k+1)*DT,s.end);if(tb<=ta)continue;
        var ea=predict(enemy,ta),eb=predict(enemy,tb);
        var f=(ta-s.t)/(s.end-s.t),g=(tb-ta)/(s.end-s.t);
        var rx=s.x+(s.ex-s.x)*f-ea.x,ry=s.y+(s.ey-s.y)*f-ea.y;
        var dx=(s.ex-s.x)*g-eb.x+ea.x,dy=(s.ey-s.y)*g-eb.y+ea.y;
        var u=clamp(-(rx*dx+ry*dy)/(dx*dx+dy*dy||1),0,1);
        var d=Math.sqrt(sq(rx+dx*u)+sq(ry+dy*u)),t=ta+(tb-ta)*u;
        miss=Math.min(miss,d);
        if(d>limit-1)continue;
        var uncertainty=(enemy.speed>8?10:5)*t+Math.abs(enemy.omega)*t*9;
        uncertainty*=enemy.stable>0.5?0.65:1;
        var quality=(limit+4-d)/(limit+4+uncertainty)*Math.exp(-0.21*t-0.12*s.bounce);
        if(quality>best){best=quality;hitTime=t;bounce=s.bounce;}
      }
    }
    return {quality:best,time:hitTime,bounce:bounce,angle:wrap(angle),target:enemy.tank.id,miss:miss,segments:segments};
  }
  function wallSurfaces(p,limit) {
    var list=[],rr=R.wall/2+R.shell;
    for(var i=0;i<cache.walls.length;i++) {
      var w=cache.walls[i];if(Math.abs(w.ux)>0.001&&Math.abs(w.uy)>0.001)continue;
      var vertical=Math.abs(w.ux)<0.5,plane=vertical?w.ax:w.ay;
      var side=(vertical?p.x:p.y)>=plane?1:-1;plane+=side*rr;
      var d=pointSegment(p.x,p.y,w.ax,w.ay,w.bx,w.by);
      list.push({vertical:vertical,plane:plane,id:i,d:d});
    }
    list.sort(function(a,b){return a.d-b.d;});
    // Collinear adjacent segments share an unfolding plane.
    var result=[];
    for(i=0;i<list.length&&result.length<limit;i++) {
      var duplicate=false;
      for(var j=0;j<result.length;j++)if(result[j].vertical===list[i].vertical&&Math.abs(result[j].plane-list[i].plane)<0.01){duplicate=true;break;}
      if(!duplicate)result.push(list[i]);
    }
    return result;
  }
  function reflectPoint(p,w) { return w.vertical?{x:2*w.plane-p.x,y:p.y}:{x:p.x,y:2*w.plane-p.y}; }
  function proposal(enemy,w1,w2,lead) {
    var t=Math.max(0,(enemy.d-R.radius-R.shell)/R.shotSpeed),p;
    for(var k=0;k<3;k++) {
      p=predict(enemy,t*lead);
      if(w2)p=reflectPoint(p,w2);if(w1)p=reflectPoint(p,w1);
      t=Math.max(0,(distance(M,p)-R.radius-R.shell-2)/R.shotSpeed);
    }
    return {angle:Math.atan2(p.y-M.y,p.x-M.x),time:t};
  }
  function aimAndShot() {
    var best=null,current=null,targets=E.slice(0,3),angles=[];
    var barrelTrace=shotTrace(M.gun,3.4);
    function consider(angle,enemy,segs) {
      for(var j=0;j<angles.length;j++)if(angles[j].id===enemy.tank.id&&Math.abs(wrap(angles[j].a-angle))<0.004)return;
      angles.push({a:angle,id:enemy.tank.id});
      var s=assessShot(angle,enemy,segs);
      var aimDelay=Math.abs(wrap(angle-M.gun))/R.turret;
      var merit=s.quality-aimDelay*0.09;
      if(!best||merit>best.merit){s.merit=merit;best=s;}
      return s;
    }
    for(var i=0;i<targets.length;i++) {
      var e=targets[i],actual=consider(M.gun,e,barrelTrace);
      if(actual&&(!current||actual.quality>current.quality))current=actual;
      consider(proposal(e,null,null,1).angle,e);
      consider(proposal(e,null,null,0.65).angle,e);
      if(lockedShot&&lockedShot.target===e.tank.id) {
        var saved=proposal(e,lockedShot.w1,lockedShot.w2,1);
        var tested=consider(saved.angle,e);
        if(tested){tested.w1=lockedShot.w1;tested.w2=lockedShot.w2;}
      }
    }
    // Geometry work is capped; wall-pair search rotates through possibilities
    // over successive ticks instead of blocking one decision on exhaustive search.
    var first=wallSurfaces(M,10), budget=B.length>12?12:24;
    for(i=0;i<Math.min(2,targets.length);i++) {
      e=targets[i];var second=wallSurfaces(e.tank,8);
      for(var j=0;j<first.length&&budget>0;j++) {
        if(work>3500)break;
        var w1=first[(j+tick*3)%first.length],p=proposal(e,w1,null,1);
        if(p.time>3.2)continue;
        var one=consider(p.angle,e);budget--;
        if(one)one.w1=w1;
      }
      for(j=0;j<12&&budget>0&&first.length&&second.length;j++) {
        if(work>3500)break;
        var index=(tick*13+j*7+i*17)%(first.length*second.length);
        w1=first[index%first.length];var w2=second[Math.floor(index/first.length)];
        if(w1.vertical===w2.vertical&&Math.abs(w1.plane-w2.plane)<0.01)continue;
        p=proposal(e,w1,w2,1);if(p.time>3.2)continue;
        var two=consider(p.angle,e);budget--;
        if(two){two.w1=w1;two.w2=w2;}
      }
    }
    if(best&&best.quality>0.16)lockedShot={target:best.target,w1:best.w1||null,w2:best.w2||null};
    else lockedShot=null;
    if(!best||best.quality<0.1) {
      var enemy=targets[0];
      if(enemy)best={angle:proposal(enemy,null,null,1).angle,target:enemy.tank.id,quality:0};
      else best={angle:M.gun,target:null,quality:0};
    }
    return {best:best,current:current};
  }
  function normalizeRules(r) {
    r=r||{};
    return {radius:finite(r.radius,18),wall:finite(r.wall,6),shell:finite(r.shell,5),
      speed:finite(r.speed,112),turn:finite(r.turn,3.8),turret:finite(r.turret,6.5),
      shotSpeed:finite(r.shotSpeed,315),reload:finite(r.reload,1.1),maxShots:finite(r.maxShots,3),
      lifetime:finite(r.lifetime,6),bounces:finite(r.bounces,8),hz:finite(r.hz,60)};
  }
  function run(state,api) {
    S=state;API=api;M=state.me;R=normalizeRules(state.rules);work=0;shotWork=0;
    if(!M||M.alive===false||!state.map)return {};
    var map=state.map;
    if(!cache||cache.seed!==map.seed||cache.width!==map.width||cache.height!==map.height||
      cache.wallCount!==map.walls.length||finite(state.time,0)<previousTime)initialize(map);
    previousTime=finite(state.time,0);tick++;
    updateEnemies();var nav=navigation(),field=dangerField(),options=movementOptions(nav);
    var movement=chooseMovement(field,nav,options),aim=aimAndShot(),fire=false;
    var ammo=finite(state.ammo,R.maxShots),actual=aim.current;
    var threshold=E.length===1?0.34:0.43;
    if(ammo<=1)threshold+=0.08;
    if(actual&&actual.time<0.5)threshold-=0.06;
    if(actual&&actual.quality>=threshold&&ammo>0&&finite(M.cooldown,0)<=0.018) {
      var ownTrace=shotTrace(M.gun,Math.min(R.lifetime,STEPS*DT));
      var withShot=[];
      for(var i=0;i<field.length;i++)withShot.push(field[i].slice());
      putTrace(withShot,ownTrace,1,M.id,false);
      var safe=evaluateMovement(movement.control,withShot,nav,Infinity);
      // Replan around a proposed shot only when it actually changes the safe path.
      if(safe.hits>movement.hits||safe.risk>movement.risk+35) safe=chooseMovement(withShot,nav,options);
      if(safe.hits===0&&safe.risk<=movement.risk+65&&safe.path.length===STEPS+1) {
        fire=true;movement=safe;
      }
    }
    lastMove=movement.control;
    var action={heading:wrap(movement.control.heading),move:movement.control.move,
      aim:wrap(aim.best.angle),fire:fire,waypoint:{x:nav.point.x,y:nav.point.y}};
    if(aim.best.target!==null&&aim.best.target!==undefined)action.target=aim.best.target;
    return action;
  }
  return {run:run};
})();

function decide(state, api) {
  return AegisController.run(state, api);
}

if (typeof module !== 'undefined' && module.exports) module.exports = decide;

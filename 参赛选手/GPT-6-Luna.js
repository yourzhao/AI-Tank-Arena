// 游隼.js — AI 坦克竞技场生存与拦截策略
var __init = false;
var __side = 1;
var __lastTarget = -1;
var __lastHeading = 0;

function __finite(v, d) { return typeof v === "number" && isFinite(v) ? v : d; }
function __clamp(v, a, b) { return v < a ? a : (v > b ? b : v); }
function __wrap(a) { return Math.atan2(Math.sin(a), Math.cos(a)); }
function __dist2(ax, ay, bx, by) { var x = ax - bx, y = ay - by; return x*x + y*y; }
function __dist(ax, ay, bx, by) { return Math.sqrt(__dist2(ax, ay, bx, by)); }
function __cross(ax, ay, bx, by) { return ax*by - ay*bx; }
function __segDist(px, py, x1, y1, x2, y2) {
  var vx = x2-x1, vy = y2-y1, den = vx*vx + vy*vy;
  var t = den > 1e-9 ? ((px-x1)*vx + (py-y1)*vy)/den : 0;
  t = __clamp(t, 0, 1);
  return __dist(px, py, x1+t*vx, y1+t*vy);
}
function __wallHit(ax, ay, bx, by, w) {
  var rx = bx-ax, ry = by-ay, sx = w[2]-w[0], sy = w[3]-w[1];
  var den = __cross(rx, ry, sx, sy);
  if (Math.abs(den) < 1e-8) return null;
  var qx = w[0]-ax, qy = w[1]-ay;
  var t = __cross(qx, qy, sx, sy)/den;
  var u = __cross(qx, qy, rx, ry)/den;
  if (t > 1e-5 && t <= 1.00001 && u >= -1e-6 && u <= 1.000001)
    return {t: __clamp(t, 0, 1), u: __clamp(u, 0, 1)};
  return null;
}
function __lineClear(a, b, radius, api, walls) {
  if (api && typeof api.clear === "function") {
    try { return !!api.clear(a, b, radius); } catch (e) {}
  }
  for (var i=0; i<walls.length; i++)
    if (__wallHit(a.x, a.y, b.x, b.y, walls[i])) return false;
  return true;
}
function __intercept(px, py, tx, ty, tvx, tvy, speed, maxTime) {
  var rx = tx-px, ry = ty-py;
  var a = tvx*tvx + tvy*tvy - speed*speed;
  var b = 2*(rx*tvx + ry*tvy);
  var c = rx*rx + ry*ry;
  var t = -1;
  if (Math.abs(a) < 1e-8) {
    if (Math.abs(b) > 1e-8) t = -c/b;
  } else {
    var disc = b*b - 4*a*c;
    if (disc >= 0) {
      var root = Math.sqrt(disc);
      var t1 = (-b-root)/(2*a), t2 = (-b+root)/(2*a);
      if (t1 > 1e-4) t = t1;
      if (t2 > 1e-4 && (t < 0 || t2 < t)) t = t2;
    }
  }
  if (!(t > 1e-4) || t > maxTime || !isFinite(t)) return null;
  return {t:t, x:tx+tvx*t, y:ty+tvy*t};
}
function __reflectPoint(x, y, w) {
  var vx=w[2]-w[0], vy=w[3]-w[1], d=vx*vx+vy*vy;
  if (d < 1e-9) return null;
  var t=((x-w[0])*vx+(y-w[1])*vy)/d;
  var qx=w[0]+t*vx, qy=w[1]+t*vy;
  return {x:2*qx-x, y:2*qy-y, ux:vx/Math.sqrt(d), uy:vy/Math.sqrt(d)};
}
function __validBank(me, image, w, wi, walls, margin) {
  var hit = __wallHit(me.x, me.y, image.x, image.y, w);
  if (!hit) return null;
  var len = Math.sqrt((w[2]-w[0])*(w[2]-w[0])+(w[3]-w[1])*(w[3]-w[1]));
  if (Math.min(hit.u,1-hit.u)*len < margin) return null;
  for (var j=0; j<walls.length; j++) {
    if (j === wi) continue;
    if (__wallHit(me.x, me.y, image.x, image.y, walls[j])) return null;
  }
  return {x:me.x+(image.x-me.x)*hit.t, y:me.y+(image.y-me.y)*hit.t};
}
function __shotFor(me, e, rules, api, walls) {
  var life = Math.max(0.15, __finite(rules.lifetime, 6));
  var sp = Math.max(1, __finite(rules.shotSpeed, 525));
  var tx=__finite(e.x,me.x), ty=__finite(e.y,me.y);
  var vx=__finite(e.vx,0), vy=__finite(e.vy,0);
  var direct=__intercept(me.x,me.y,tx,ty,vx,vy,sp,life);
  if (direct && __lineClear(me, direct, __finite(rules.shell,5), api, walls)) {
    return {angle:Math.atan2(direct.y-me.y,direct.x-me.x), time:direct.t, bank:false};
  }
  if (__finite(rules.bounces,0) < 1 || !walls.length) return null;
  var best=null, shell=__finite(rules.shell,5), margin=shell+__finite(rules.wall,6)+5;
  for (var i=0; i<walls.length; i++) {
    var im=__reflectPoint(tx,ty,walls[i]);
    if (!im) continue;
    var uv=im.ux*vx+im.uy*vy;
    var rvx=2*uv*im.ux-vx, rvy=2*uv*im.uy-vy;
    var hit=__intercept(me.x,me.y,im.x,im.y,rvx,rvy,sp,life);
    if (!hit) continue;
    var actual={x:tx+vx*hit.t,y:ty+vy*hit.t};
    var image={x:im.x+rvx*hit.t,y:im.y+rvy*hit.t};
    var cross=__validBank(me,image,walls[i],i,walls,margin);
    if (!cross) continue;
    if (__dist(cross.x,cross.y,actual.x,actual.y) < 1) continue;
    var angle=Math.atan2(image.y-me.y,image.x-me.x);
    var score=hit.t + Math.abs(__wrap(angle-__finite(me.gun,0)))*0.025;
    if (!best || score < best.score) best={angle:angle,time:hit.t,bank:true,score:score};
  }
  return best;
}
function __advanceShell(x, y, vx, vy, dt, walls, bouncesLeft) {
  var nx=x+vx*dt, ny=y+vy*dt, bestT=2, bestW=-1, bestHit=null;
  for (var i=0; i<walls.length; i++) {
    var h=__wallHit(x,y,nx,ny,walls[i]);
    if (h && h.t < bestT) { bestT=h.t; bestW=i; bestHit=h; }
  }
  if (bestW < 0) return {x:nx,y:ny,vx:vx,vy:vy,left:bouncesLeft,alive:true};
  if (bouncesLeft <= 0) return {x:x+(nx-x)*bestT,y:y+(ny-y)*bestT,vx:vx,vy:vy,left:0,alive:false};
  var w=walls[bestW], sx=w[2]-w[0], sy=w[3]-w[1], sl=Math.sqrt(sx*sx+sy*sy);
  if (sl < 1e-8) return {x:nx,y:ny,vx:vx,vy:vy,left:bouncesLeft,alive:true};
  sx/=sl; sy/=sl;
  var along=vx*sx+vy*sy, rvx=2*along*sx-vx, rvy=2*along*sy-vy;
  var hx=x+(nx-x)*bestT, hy=y+(ny-y)*bestT;
  var rem=dt*(1-bestT);
  var mag=Math.sqrt(rvx*rvx+rvy*rvy);
  var bump=mag>1e-8 ? 0.25/mag : 0;
  return {x:hx+rvx*(rem+bump),y:hy+rvy*(rem+bump),vx:rvx,vy:rvy,left:bouncesLeft-1,alive:true};
}
function __forecast(bullets, walls, rules, dt, n) {
  var out=[], hz=Math.max(1,__finite(rules.hz,60));
  var life=Math.max(0.1,__finite(rules.lifetime,6));
  var maxB=Math.max(0,__finite(rules.bounces,0));
  for (var i=0; i<bullets.length; i++) {
    var b=bullets[i], x=__finite(b.x,0), y=__finite(b.y,0);
    var vx=__finite(b.vx,0), vy=__finite(b.vy,0);
    var age=__finite(b.age,0)/hz, left=maxB-__finite(b.bounces,0), alive=age<life;
    var path=new Array(n+1); path[0]=alive?[x,y]:null;
    for (var k=1; k<=n; k++) {
      if (alive && age+k*dt<=life) {
        var s=__advanceShell(x,y,vx,vy,dt,walls,left);
        x=s.x; y=s.y; vx=s.vx; vy=s.vy; left=s.left; alive=s.alive;
      } else alive=false;
      path[k]=alive?[x,y]:null;
    }
    out.push(path);
  }
  return out;
}
function __simulate(me, heading, move, turn, speed, dt, n, walls, safeWall, width, height) {
  var p=new Array(n+1), x=me.x, y=me.y, dir=__finite(me.dir,0);
  p[0]=[x,y];
  var hard=false, near=0;
  for (var i=1; i<=n; i++) {
    var diff=__wrap(heading-dir), lim=turn*dt;
    dir=__wrap(dir+__clamp(diff,-lim,lim));
    var a=dir+(move<0?Math.PI:0);
    x+=Math.cos(a)*speed*move*dt;
    y+=Math.sin(a)*speed*move*dt;
    p[i]=[x,y];
    var edge=Math.min(x,y,width-x,height-y);
    if (edge < safeWall-1) hard=true;
    if (edge < safeWall+24) near += (safeWall+24-edge)*0.06;
    for (var j=0; j<walls.length; j++) {
      var d=__segDist(x,y,walls[j][0],walls[j][1],walls[j][2],walls[j][3]);
      if (d < safeWall-1) hard=true;
      else if (d < safeWall+26) near += (safeWall+26-d)*0.035;
    }
  }
  return {points:p, hard:hard, near:near};
}
function __relSegmentDist(ax,ay,bx,by) {
  var dx=bx-ax, dy=by-ay, den=dx*dx+dy*dy;
  var t=den>1e-9 ? __clamp(-(ax*dx+ay*dy)/den,0,1) : 0;
  return Math.sqrt((ax+t*dx)*(ax+t*dx)+(ay+t*dy)*(ay+t*dy));
}
function __scoreMove(sim, me, enemies, target, targetVisible, waypoint, shellPaths, rules, api, dt, width, height, safeWall, lastHeading, move, candidateHeading, walls) {
  if (sim.hard) return -100000;
  var pts=sim.points, n=pts.length-1, score=-sim.near;
  var startD=__dist(me.x,me.y,waypoint.x,waypoint.y);
  var end=pts[n], endD=__dist(end[0],end[1],waypoint.x,waypoint.y);
  score += (startD-endD)*0.52;
  if (move !== 0) score += 2.0;
  score -= Math.abs(__wrap(candidateHeading-lastHeading))*0.55;
  var tEnd=n*dt;
  if (target && targetVisible) {
    var tx=target.x+__finite(target.vx,0)*tEnd, ty=target.y+__finite(target.vy,0)*tEnd;
    var td=__dist(end[0],end[1],tx,ty);
    score -= Math.abs(td-245)*0.19;
  }
  var radius=__finite(rules.radius,18), shell=__finite(rules.shell,5);
  for (var i=0; i<enemies.length; i++) {
    var e=enemies[i], ex=__finite(e.x,0), ey=__finite(e.y,0);
    var evx=__finite(e.vx,0), evy=__finite(e.vy,0), minD=1e9;
    for (var k=1; k<=n; k+=2) {
      var t=k*dt, q=pts[k], d=__dist(q[0],q[1],ex+evx*t,ey+evy*t);
      if (d<minD) minD=d;
    }
    if (minD < radius*2+5) score -= 220 + (radius*2+5-minD)*8;
    else if (minD < 135) score -= (135-minD)*0.32;
  }
  var worst=0;
  for (var bi=0; bi<shellPaths.length; bi++) {
    var path=shellPaths[bi], minGap=1e9, hitT=0, prevValid=!!path[0];
    for (var k=1; k<=n; k++) {
      var bp=path[k], pp=pts[k], old=path[k-1], op=pts[k-1];
      if (bp && old) {
        var d=__relSegmentDist(op[0]-old[0],op[1]-old[1],pp[0]-bp[0],pp[1]-bp[1]);
        if (d < minGap) { minGap=d; hitT=k*dt; }
      } else if (bp) {
        var d0=__dist(pp[0],pp[1],bp[0],bp[1]);
        if (d0 < minGap) { minGap=d0; hitT=k*dt; }
      }
      prevValid=!!bp;
    }
    var gap=minGap-(radius+shell+5);
    var factor=0.25+0.75*Math.exp(-hitT*1.15);
    var danger=0;
    if (gap < 0) danger=2400+(-gap)*22;
    else if (gap < 38) danger=(38-gap)*3.4;
    if (danger*factor > worst) worst=danger*factor;
  }
  score -= worst;
  // Avoid opponents who can already see the predicted position with a nearly aligned gun.
  var idx=Math.min(n,Math.max(1,Math.round(0.35/dt))), look=pts[idx], lookT=idx*dt;
  for (var j=0; j<enemies.length; j++) {
    var foe=enemies[j], fx=__finite(foe.x,0)+__finite(foe.vx,0)*lookT;
    var fy=__finite(foe.y,0)+__finite(foe.vy,0)*lookT;
    var d=__dist(fx,fy,look[0],look[1]);
    var shotRange=Math.min(__finite(rules.shotSpeed,525)*__finite(rules.lifetime,6),1100);
    if (d > shotRange) continue;
    var ang=Math.atan2(look[1]-fy,look[0]-fx);
    var err=Math.abs(__wrap(ang-__finite(foe.gun,0)));
    if (err < 0.65 && __lineClear({x:fx,y:fy},{x:look[0],y:look[1]},shell,api,walls)) {
      score -= (0.65-err)*24/(1+d/450);
    }
  }
  return score;
}

function decide(state, api) {
  var me=state.me||{}, enemies=state.enemies||[], bullets=state.bullets||[];
  var rules=state.rules||{}, map=state.map||{};
  if (!__init) {
    __side=(api && typeof api.random==="function" && api.random()<0.5)?-1:1;
    __lastHeading=__finite(me.dir,0);
    __init=true;
  }
  var walls=Array.isArray(map.walls)?map.walls:[];
  var w=__finite(map.width,1000), h=__finite(map.height,1000);
  var radius=__finite(rules.radius,18), wall=__finite(rules.wall,6);
  var speed=__finite(rules.speed,112), turn=__finite(rules.turn,3.8);
  var decHz=Math.max(1,__finite(rules.decisionHz,10));
  var hz=Math.max(1,__finite(rules.hz,60));
  var dt=Math.min(0.05,Math.max(1/hz,1/decHz));
  var n=Math.max(1,Math.min(24,Math.ceil(0.9/dt)));
  var safeWall=radius+wall*0.5;
  var reload=Math.max(0.05,__finite(rules.reload,0.6));
  var shells=__forecast(bullets,walls,rules,dt,n);

  var target=null, shot=null, bestScore=-1e9, bestVisible=false;
  for (var i=0; i<enemies.length; i++) {
    var e=enemies[i];
    var d=__dist(me.x,me.y,e.x,e.y);
    var direct=__shotFor(me,e,rules,api,walls);
    var visible=!!(direct && !direct.bank);
    var threat=0;
    if (__lineClear(e,me,__finite(rules.shell,5),api,walls)) {
      var ea=Math.atan2(me.y-e.y,me.x-e.x);
      var ee=Math.abs(__wrap(ea-__finite(e.gun,0)));
      threat=ee<0.9 ? (0.9-ee)*0.85 : 0;
    }
    var engaged=0;
    for (var j=0; j<enemies.length; j++) {
      if (j!==i && __dist(e.x,e.y,enemies[j].x,enemies[j].y)<290) { engaged=0.48; break; }
    }
    var s=(visible?2.0:(direct?0.92:0.0)) - d*0.0022 + threat + engaged;
    if (direct) s -= direct.time*(0.10+0.08*reload);
    if (d<125) s-=0.55;
    s-=Math.min(4,__finite(e.kills,0))*0.10;
    if (e.id===__lastTarget) s+=0.38;
    if (!target || s>bestScore) { target=e; shot=direct; bestScore=s; bestVisible=visible; }
  }

  var navGoal={x:w*0.5,y:h*0.5};
  if (target) {
    var dx=me.x-target.x, dy=me.y-target.y, dist=Math.sqrt(dx*dx+dy*dy);
    var base=Math.atan2(dy,dx), range=245;
    if (bestVisible) {
      var off=dist>340?0:__side*(dist<210?0.72:0.46);
      navGoal={x:target.x+Math.cos(base+off)*range,y:target.y+Math.sin(base+off)*range};
    } else navGoal={x:target.x,y:target.y};
  } else {
    var roam=__finite(__lastHeading,0)+__side*0.7;
    navGoal={x:__clamp(me.x+Math.cos(roam)*180,100,w-100),y:__clamp(me.y+Math.sin(roam)*180,100,h-100)};
  }
  var edgeMargin=Math.min(safeWall+20,Math.min(w,h)*0.2);
  navGoal.x=__clamp(navGoal.x,edgeMargin,w-edgeMargin);
  navGoal.y=__clamp(navGoal.y,edgeMargin,h-edgeMargin);
  var waypoint=navGoal, route=[];
  if (api && typeof api.path==="function") {
    try { route=api.path(me,navGoal)||[]; } catch (e) { route=[]; }
  }
  if (route.length && route[0] && isFinite(route[0].x) && isFinite(route[0].y)) {
    waypoint=route[0];
    if (route.length>1 && __dist(me.x,me.y,waypoint.x,waypoint.y)<28 &&
        route[1] && isFinite(route[1].x) && isFinite(route[1].y)) waypoint=route[1];
  }

  var chosenHeading=__finite(me.dir,0), chosenMove=1, chosenScore=-1e12;
  var count=32;
  for (var c=0; c<count; c++) {
    var heading=-Math.PI + c*(Math.PI*2/count);
    for (var m=-1; m<=1; m+=2) {
      var sim=__simulate(me,heading,m,turn,speed,dt,n,walls,safeWall,w,h);
      var sc=__scoreMove(sim,me,enemies,target,bestVisible,waypoint,shells,rules,api,dt,w,h,safeWall,__lastHeading,m,heading,walls);
      // Mildly favor forward travel to reduce time spent turning away from the route.
      if (m>0) sc+=0.25;
      if (sc>chosenScore) { chosenScore=sc; chosenHeading=heading; chosenMove=m; }
    }
  }
  // If every route enters a wall, stay still and turn toward the reachable waypoint.
  if (chosenScore < -90000) { chosenHeading=Math.atan2(waypoint.y-me.y,waypoint.x-me.x); chosenMove=0; }

  var aim=shot?shot.angle:(target?Math.atan2(target.y-me.y,target.x-me.x):chosenHeading);
  if (!isFinite(aim)) aim=__finite(me.gun,chosenHeading);
  var aimErr=Math.abs(__wrap(aim-__finite(me.gun,aim)));
  var fireTol=shot?Math.atan2(Math.max(1,radius+__finite(rules.shell,5)-2),Math.max(80,shot.time*__finite(rules.shotSpeed,525))):0;
  fireTol=Math.min(0.055,Math.max(0.012,fireTol));
  var canFire=!!target && !!shot && __finite(state.ammo,0)>0 &&
    __finite(me.cooldown,0)<=0.001 && aimErr<=fireTol;
  __lastTarget=target?target.id:-1;
  __lastHeading=chosenHeading;
  var action={heading:__wrap(chosenHeading),move:chosenMove,aim:__wrap(aim),fire:canFire};
  if (target && target.id!==undefined) action.target=target.id;
  if (waypoint && isFinite(waypoint.x) && isFinite(waypoint.y)) action.waypoint={x:waypoint.x,y:waypoint.y};
  return action;
}

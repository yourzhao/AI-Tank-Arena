// 折锋.js  |  AI 坦克竞技场 · 接口 v1
// 角度采用屏幕坐标，预测时间均相对于本次决策。只保存本局需要的少量历史。
var zhefeng = (function () {
  "use strict";
  const PI = Math.PI, TAU = PI * 2, INF = 1e7;
  const abs = Math.abs, min = Math.min, max = Math.max, sqrt = Math.sqrt;
  const cos = Math.cos, sin = Math.sin, atan = Math.atan2, floor = Math.floor;
  function clamp(v, l, h) { return max(l, min(v, h)); }
  function sq(v) { return v * v; }
  function norm(x, y) { return sqrt(x*x + y*y); }
  function wrap(a) { return a - TAU * floor((a + PI) / TAU); }
  function axis(a) { return a - PI * floor(a / PI + 0.5); }
  function between(a, b) { return atan(b.y - a.y, b.x - a.x); }
  function dist(a, b) { return norm(b.x - a.x, b.y - a.y); }

  let s, m, r, map, dt, ds, spin, speed, hit, shell, body, muzzle, ticks;
  let cols, rows, cell, cells, walls, bins, wideWalls, stamp, stamps, faces;
  let prev, tracks, foes, nearest, ready, urgent, crowd, plan, stuck, last, hand;
  let ahead, protect, exposureTime, quiet, noSlot, rushWindow, commitment;
  let hdX, hdY, clipped, rounded, flightLoss;
  let casts, maxCasts, indexed, visit, distances, parent, queue;
  function col(x) { return clamp(floor(x / cell), 0, cols - 1); }
  function row(y) { return clamp(floor(y / cell), 0, rows - 1); }
  function tile(x, y) { return row(y) * cols + col(x); }
  function center(k) {
    return {x: (k % cols + 0.5) * cell, y: (floor(k / cols) + 0.5) * cell};
  }

  function reset(api) {
    ticks = 0; prev = null; tracks = Object.create(null);
    last = null; plan = null; stuck = 0; saved = [];
    quiet=0; exposureTime=0; commitment=null;
    hand = api.random() < 0.5 ? -1 : 1;
    muzzle = hit + 3;
    rounded = true; flightLoss = 0.18;
    cols = map.cols; rows = map.rows; cells = cols * rows; cell = map.cell || 100;
    indexed = cells <= 8192;
    walls = []; faces = []; bins = []; wideWalls = [];
    stamp = 0;
    if (indexed) {
      for (let k = 0; k < cells; k++) bins.push([]);
      distances = new Int32Array(cells); parent = new Int32Array(cells);
      queue = new Int32Array(cells); visit = new Float32Array(cells);
    }
    // 桶的边缘也收入相邻的墙，因而沿射线只需访问中心穿过的格子。
    const p = max(body + 5, shell + 2);
    for (let k = 0; k < map.walls.length; k++) {
      const a = map.walls[k], x0 = min(a[0],a[2]), x1 = max(a[0],a[2]);
      const y0 = min(a[1],a[3]), y1 = max(a[1],a[3]);
      const w = {x0, x1, y0, y1, v:x0 === x1};
      walls.push(w);
      const l = col(x0-p), h = col(x1+p), u = row(y0-p), d = row(y1+p);
      if (!indexed || (h-l+1)*(d-u+1) > 300) wideWalls.push(k);
      else for (let j = u; j <= d; j++) {
        for (let i = l; i <= h; i++) bins[j*cols+i].push(k);
      }
      if (w.v || y0 === y1) faces.push(w);
    }
    stamps = new Int32Array(walls.length);
  }

  // 射线对加厚墙段的首次碰撞。返回距离，同时给出碰撞法线及墙端标志。
  function cast(x, y, u, v, limit, p, round) {
    casts++;
    let best = limit, nx = 0, ny = 0, end = false;
    const sx = u < 0 ? -1 : 1, sy = v < 0 ? -1 : 1;
    const id = ++stamp, ix = abs(u) < 1e-10 ? sx*1e15 : 1/u;
    const iy = abs(v) < 1e-10 ? sy*1e15 : 1/v;
    let i = col(x), j = row(y);
    let tx = abs(u)<1e-10 ? INF : ((i+(sx>0?1:0))*cell-x)*ix;
    let ty = abs(v)<1e-10 ? INF : ((j+(sy>0?1:0))*cell-y)*iy;
    const ax = abs(ix)*cell, ay = abs(iy)*cell;
    for (let pass = wideWalls.length ? -1 : 0; pass < 96; pass++) {
      const bin = pass < 0 ? wideWalls : bins[j*cols+i];
      if (!bin) break;
      for (let k = 0; k < bin.length; k++) {
        const n = bin[k];
        if (stamps[n] === id) continue;
        stamps[n] = id;
        const a = walls[n];
        let lx = a.x0-x-p, hx = a.x1-x+p, ly = a.y0-y-p, hy = a.y1-y+p;
        if ((sx > 0 ? hx <= 0 : lx >= 0) || (sy > 0 ? hy <= 0 : ly >= 0)) continue;
        let t1 = (sx > 0 ? lx : hx)*ix, t2 = (sy > 0 ? ly : hy)*iy;
        let t = t1 > t2 ? t1 : t2;
        if (t >= best || t > (sx>0 ? hx : lx)*ix || t > (sy>0 ? hy : ly)*iy) continue;
        let qx = t1>t2 ? -sx : 0, qy = t1>t2 ? 0 : -sy;
        const px = x+u*max(0,t), py = y+v*max(0,t);
        let cap = a.v ? (py < a.y0 || py > a.y1) : (px < a.x0 || px > a.x1);
        if (round && cap) {
          const dx = x - clamp(px,a.x0,a.x1), dy = y - clamp(py,a.y0,a.y1);
          const proj = -dx*u-dy*v, det = p*p - sq(dx*v - dy*u);
          if (det <= 0 || proj <= 0) continue;
          t = proj - sqrt(det);
          if (t >= best) continue;
          qx = (dx+u*t)/p; qy = (dy+v*t)/p;
        } else if (t < -0.00001) {
          const rx = x - clamp(x,a.x0,a.x1), ry = y - clamp(y,a.y0,a.y1);
          if (rx*u+ry*v >= -1e-7) continue;
          if (a.v) { qx=-sx; qy=0; } else { qx=0; qy=-sy; }
        }
        best = max(0,t); nx=qx; ny=qy; end=cap;
      }
      if (pass < 0) { if (!indexed) break; continue; }
      if (tx >= best && ty >= best) break;
      if (tx < ty) { i += sx; tx += ax; if (i<0 || i>=cols) break; }
      else { j += sy; ty += ay; if (j<0 || j>=rows) break; }
    }
    hdX = nx; hdY = ny; clipped = end;
    return best;
  }
  function open(x,y,X,Y,p) {
    const l = norm(X-x, Y-y);
    return l < 0.01 || cast(x,y,(X-x)/l,(Y-y)/l,l,p,true) >= l-0.001;
  }

  // 车体短步位移。投影到墙面或圆形端点的切面，让车身能沿墙滑动。
  function slide(q, x, y) {
    const set = indexed ? bins[tile(x,y)] : wideWalls;
    for (let a=0; a<2; a++) {
      const list = a ? wideWalls : set;
      if (a && (!indexed || !list.length)) break;
      for (let j=0; j<list.length; j++) {
        const w = walls[list[j]];
        if (x<w.x0-body || x>w.x1+body || y<w.y0-body || y>w.y1+body) continue;
        const dx = x-clamp(x,w.x0,w.x1), dy = y-clamp(y,w.y0,w.y1);
        const z = dx*dx + dy*dy;
        if (z >= body*body || z < 1e-9) continue;
        const push = body/sqrt(z)-1;
        x += dx*push; y += dy*push;
      }
    }
    q.x = clamp(x,body,map.width-body); q.y = clamp(y,body,map.height-body);
  }

  // 从上一帧新出现的炮弹估计出膛距离和撞墙时损失的行程。
  function observe() {
    if (!prev) return;
    for (let i=0; i<s.bullets.length; i++) {
      const b=s.bullets[i], a=prev.shots[b.id], v=norm(b.vx,b.vy);
      if (v<1) continue;
      if (!a || a.age >= b.age || a.owner !== b.owner) {
        const shooter=prev.units[b.owner];
        if (!shooter || b.bounces || b.age>r.hz*dt+1) continue;
        const dx=b.x-shooter.x, dy=b.y-shooter.y;
        const d=(dx*b.vx+dy*b.vy)/v - v*b.age/r.hz;
        if (d>=r.radius-2 && d<r.radius+19 && abs(dx*b.vy-dy*b.vx)<5*v)
          muzzle = 0.65*muzzle+0.35*d;
      } else if (b.bounces===a.bounces+1) {
        const length = v*(b.age-a.age)/r.hz;
        if (length<1 || length>ds*1.5) continue;
        const ux=a.vx/v, uy=a.vy/v;
        const d=cast(a.x,a.y,ux,uy,length+2,shell,true);
        if (abs(a.vx*b.vy-a.vy*b.vx)>0.001*v*v &&
            (abs(abs(a.vx)-abs(b.vx))>0.5 || abs(abs(a.vy)-abs(b.vy))>0.5)) {
          rounded = true;
        } else if (clipped && d<length && abs(hdX*hdY)>0.06) {
          rounded = false;
        } else if (d<length && !clipped) {
          const rem=((b.x-a.x-ux*d)*b.vx+(b.y-a.y-uy*d)*b.vy)/v;
          const lost=(length-d-rem)*r.hz/v;
          if (lost>-0.3 && lost<1.3) flightLoss=0.86*flightLoss+0.14*max(0,lost);
        }
      }
    }
  }
  function remember(action) {
    const units=Object.create(null), shots=Object.create(null);
    units[m.id]=m;
    for (let i=0;i<s.enemies.length;i++) units[s.enemies[i].id]=s.enemies[i];
    for (let i=0;i<s.bullets.length;i++) shots[s.bullets[i].id]=s.bullets[i];
    prev={units, shots, time:s.time};
    last=action;
    return action;
  }

  // 同时保留短期速度和慢速趋势。频繁换向的对手，远期落点会向当前位置收缩。
  function scout() {
    const counts=Object.create(null), expires=Object.create(null);
    for (let i=0;i<s.bullets.length;i++) {
      const b=s.bullets[i], id=b.owner;
      counts[id]=(counts[id]||0)+1;
      let free=r.lifetime-b.age/r.hz;
      if (free>0.23 && r.bounces-b.bounces<=1) {
        const v=norm(b.vx,b.vy);
        if (v>1) {
          const p=trace(b.x,b.y,b.vx/v,b.vy/v,v,0,min(free,0.86),r.bounces-b.bounces+1,2,rounded);
          if (p.length>r.bounces-b.bounces+1) free=p[p.length-1].t;
        }
      }
      expires[id]=min(expires[id]===undefined?INF:expires[id],free);
    }
    noSlot=s.ammo===0 ? min(0.78,expires[m.id]||0.25) : 0;
    foes=[]; nearest=INF;
    for (let i=0;i<s.enemies.length;i++) {
      const t=s.enemies[i], old=prev && prev.units[t.id];
      const h=tracks[t.id] || {vx:t.vx,vy:t.vy,turn:0,err:0,still:0,idle:0,attempts:0,flips:0};
      const ax=old ? (t.x-old.x)/dt : t.vx, ay=old ? (t.y-old.y)/dt : t.vy;
      let vx=0.76*t.vx+0.24*ax, vy=0.76*t.vy+0.24*ay;
      const scale=min(1,speed/max(1,norm(vx,vy)));
      vx*=scale; vy*=scale;
      const diff=norm(h.vx-vx,h.vy-vy)/speed;
      h.flips*=0.97;
      if (vx*h.vx+vy*h.vy < -0.32*speed*speed) h.flips+=1;
      const rate=old ? clamp(wrap(t.dir-old.dir)/dt,-r.turn,r.turn) : 0;
      h.turn=0.55*rate+0.45*h.turn;
      h.err=0.73*h.err+0.27*min(1.7,diff);
      h.vx=0.62*h.vx+0.38*vx; h.vy=0.62*h.vy+0.38*vy;
      h.still=norm(ax,ay)<6 ? h.still+1 : 0;
      h.idle=old && h.still>0 && abs(wrap(t.gun-old.gun))<0.005 && !t.shots ? h.idle+1 : 0;
      tracks[t.id]=h;
      const d=dist(m,t), a=between(m,t), gun=abs(wrap(a+PI-t.gun));
      const sight=open(m.x,m.y,t.x,t.y,shell);
      const dry=(counts[t.id]||0)>=r.maxShots;
      const cd=dry ? max(min(0.83,expires[t.id]),t.cooldown) : t.cooldown;
      const threat=max(cd, max(0,gun-hit/max(1,d))/r.turret);
      const evasive=h.flips>1.2 || h.attempts>=2;
      const e={t,d,a,gun,sight,threat,cd,vx,vy,h,dry,evasive,points:[{x:t.x,y:t.y}]};
      let x=t.x,y=t.y;
      const N=d<900 ? 16 : 9;
      for (let j=1;j<=N;j++) {
        const time=(j-0.5)*dt, f=0.20*(1-Math.exp(-5*time));
        const w=f*h.turn, c=cos(w), z=sin(w);
        let conf=1/(1+max(0,time-0.12)*(0.40+3.2*h.err)+min(0.38,h.err*0.45));
        if (time<0.11) conf=max(conf,0.92);
        const p={x:0,y:0};
        slide(p,x+dt*conf*(c*vx-z*vy),y+dt*conf*(c*vy+z*vx));
        e.points.push(p);
        x=p.x; y=p.y;
      }
      nearest=min(nearest,d);
      e.priority= (sight ? 260 : 0) - d*0.46 + 44*max(0,1-threat*2)
        + (last && last.target===t.id ? 26 : 0) + min(24,h.still*3)
        - 26*abs(wrap(a-m.gun)) + 9*min(t.kills||0,3);
      foes.push(e);
    }
    foes.sort((a,b)=>b.priority-a.priority);
    ahead=foes.every(e=>m.kills>e.t.kills);
    protect=ahead && (s.remaining<max(16,r.limit*0.28) || foes.length===1);
    urgent=urgent && !ahead;
    crowd=(foes.length>=3 || protect) && !urgent;
    exposureTime=foes[0].sight ? exposureTime+dt : max(0,exposureTime-0.3);
    quiet=last && last.fire ? 0 : quiet+dt;
  }
  function predict(e,t) {
    const z=clamp(t/dt,0,e.points.length-1.00001), j=floor(z), f=z-j;
    const a=e.points[j], b=e.points[j+1];
    return {x:a.x+(b.x-a.x)*f,y:a.y+(b.y-a.y)*f};
  }
  // 连续几次射击被躲过后，改瞄对手看到新弹时的位置。
  // 这样朝两侧急退都要走较远的路，尤其适合压缩近距离的反应窗口。
  function impact(e,time,delay) {
    const flight=time-delay;
    if (e.evasive && e.sight && flight>dt && flight<0.61) {
      const f=e.h.attempts%4===3 && flight>0.33 ? 0.86 : 0.12;
      return predict(e,delay+dt+(flight-dt)*f);
    }
    return predict(e,time);
  }

  // 以连通图保证可达性。混战评估各格的交叉火力，残局改为找最短接敌路线。
  function route(api) {
    const f=foes[0], start=tile(m.x,m.y), enemy=tile(f.t.x,f.t.y);
    if (prev && last && abs(last.move)>0.5 && dist(m,prev.units[m.id])<dt*speed*0.25)
      stuck+=1;
    else stuck=max(0,stuck-0.6);
    if (!indexed || !map.graph || map.graph.length!==cells) {
      const way=api.path(m,f.t);
      return {goal:way[0]||f.t, target:f, retreat:false};
    }
    visit[start]=s.time+0.1;
    const ambush=crowd && !f.sight;
    const retreat=crowd && f.sight && (protect || (f.d<295 && f.threat<0.36 && !ready));
    const roam=ambush || retreat;
    if (!plan || ticks>=plan.expire || plan.start!==start || plan.roam!==roam ||
        (plan.enemy!==enemy && plan.id!==f.t.id) || stuck>3 || plan.n!==foes.length) {
      let first=0, tail=1;
      distances.fill(-1); distances[start]=0; queue[0]=start; parent[start]=-1;
      const goalTiles=foes.map(e=>tile(e.t.x,e.t.y));
      let best=-INF, dest=start, target=f, approach=INF;
      while (first<tail && first<2400) {
        const k=queue[first++], z=distances[k], g=map.graph[k];
        if (roam && z>5) break;
        if (!roam && z>approach+1) break;
        if (!roam) {
          for (let i=0;i<goalTiles.length;i++) {
            if (goalTiles[i]!==k) continue;
            const score=-z*70 + foes[i].priority*0.24;
            if (score>best) { dest=k; target=foes[i]; best=score; approach=z; }
          }
        } else {
          const p=center(k);
          let near=INF, exposure=0;
          for (let i=0;i<foes.length;i++) {
            const e=foes[i], d=dist(p,e.t);
            near=min(near,d);
            exposure+=max(0,440-d)*0.19;
            if (d<450 && casts<115 && open(p.x,p.y,e.t.x,e.t.y,shell))
              exposure+= (d<240 ? 90 : 24);
          }
          const gap=protect ? 590 : retreat ? 385 : 325;
          const score=-abs(near-gap)*0.30-exposure - 10*z + min(3,g.length)*10
            - (visit[k]>0 && s.time-visit[k]<3 ? 22 : 0)
            - (g.length<2 ? 50 : 0) + (plan && k===plan.dest ? 10 : 0);
          if (score>best) { best=score; dest=k; }
        }
        for (let i=0;i<g.length;i++) {
          const j=g[i];
          if (distances[j]!==-1) continue;
          distances[j]=z+1; parent[j]=k; queue[tail++]=j;
        }
      }
      const route=[];
      for (let k=dest;k!==start && k>=0 && route.length<cells;k=parent[k]) route.push(k);
      plan={start,enemy,dest,id:target.t.id,roam,route,expire:ticks+(roam?7:4),n:foes.length};
    }
    const dest=plan.dest;
    let focus=f;
    if (!f.sight && !roam) {
      for (let i=0;i<foes.length;i++) if (foes[i].t.id===plan.id) focus=foes[i];
    }
    let g=roam ? center(dest) : {x:focus.t.x,y:focus.t.y};
    const path=plan.route;
    if (!open(m.x,m.y,g.x,g.y,body) || stuck>=3) {
      g=center(start);
      for (let j=max(0,path.length-6);j<path.length;j++) {
        const p=center(path[j]);
        if (open(m.x,m.y,p.x,p.y,body+0.15)) { g=p; break; }
        if (j===path.length-1 && open(m.x,m.y,p.x,p.y,body)) g=p;
      }
      if (stuck>=5 && dist(m,center(start))>23) g=center(start);
    }
    // 目标在两格间反复横跳时，先通过已经选定的路口，避免跟着来回换路。
    if (!roam && !focus.sight && quiet>1.3 && stuck<3) {
      if (commitment && commitment.id===focus.t.id && ticks<commitment.expires &&
          dist(m,commitment.goal)>21 &&
          open(m.x,m.y,commitment.goal.x,commitment.goal.y,body)) {
        g=commitment.goal;
      } else {
        commitment={goal:g,id:focus.t.id,expires:ticks+8};
      }
    } else commitment=null;
    return {goal:g,target:focus,retreat:roam};
  }

  // 展开反弹轨迹。每段记录绝对起止时刻，后续可和任意候选车位做连续碰撞检测。
  function trace(x,y,u,v,V,t,end,left,depth,round) {
    const lines=[];
    let obscure=0;
    for (let i=0;i<=depth && t<end-0.0001;i++) {
      const reach=V*(end-t), d=cast(x,y,u,v,reach,shell,round);
      const stop=t+d/V;
      lines.push({x,y,u,v,V,t,end:stop,d,i,obscure});
      if (d>=reach-0.001 || i>=left || i===depth || (d<0.001 && i>1)) break;
      const a=hdX,b=hdY,h=2*(u*a+v*b);
      if (clipped) obscure++;
      x+=u*d+a*0.003; y+=v*d+b*0.003;
      u-=h*a; v-=h*b;
      const len=norm(u,v);
      if (len<0.01) break;
      u/=len; v/=len;
      t=stop+flightLoss/r.hz;
    }
    return lines;
  }
  function fromGun(t,angle,span,depth) {
    return trace(t.x,t.y,cos(angle),sin(angle),r.shotSpeed,-muzzle/r.shotSpeed,
      min(span,r.lifetime),r.bounces,depth,rounded);
  }

  let threats, horizon, layers, dangerCount, pressure, hazardCount, warnings;
  function addDanger(lines,kind) {
    // kind 0 实弹，1 可能在本帧发射，2 我准备打出的弹，3 另一种墙端碰撞模型。
    let close=false;
    for (let j=0;j<lines.length;j++) {
      const l=lines[j];
      if ((kind===2 && j===0) || l.end<0 || l.t>=horizon) continue;
      const a=max(0,l.t), b=min(horizon,l.end);
      const vx=l.u*l.V, vy=l.v*l.V;
      const x=l.x-vx*l.t, y=l.y-vy*l.t;
      const dx=x-m.x, dy=y-m.y;
      const near=clamp(-(dx*vx+dy*vy)/(l.V*l.V),a,b);
      const z=sq(dx+near*vx)+sq(dy+near*vy);
      if (z>sq(speed*b+hit+30)) continue;
      const margin=min(10,0.6+l.i*0.9+l.obscure*3.5);
      const critical=z<sq(hit+margin+speed*min(0.14,near)+4);
      if (critical && kind!==3) {
        close=true;
        if (near<0.65) pressure+=kind===1 ? 0.45 : 1;
      }
      if (kind!==3 && z<sq(hit+speed*near+22) && near<0.94) {
        warnings.push({x,y,u:l.u,v:l.v,V:l.V,a,b,near,margin,
          scale:kind===1 ? (l.i ? 0.32 : 0.77) : kind===2 ? 0.90 : 1});
      }
      for (let k=floor(a/dt);k<layers && k*dt<b-1e-6;k++) {
        const time=k*dt, lo=max(0,a-time), hi=min(dt,b-time);
        const rx=dx+vx*time, ry=dy+vy*time;
        const h=clamp(-(rx*vx+ry*vy)/(l.V*l.V),lo,hi);
        if (sq(rx+vx*h)+sq(ry+vy*h)>sq(speed*(time+hi)+hit+26)) continue;
        threats[k].push({x:x+vx*time,y:y+vy*time,vx,vy,lo,hi,margin,kind,
          uncertain:l.obscure>0 || l.i>2, bank:l.i});
        hazardCount++;
      }
    }
    if (close) dangerCount++;
  }
  function incoming() {
    layers=clamp(Math.ceil((0.51+280/r.shotSpeed)/dt),8,12);
    horizon=layers*dt;
    threats=[]; dangerCount=0; hazardCount=0; pressure=0; warnings=[];
    for (let k=0;k<layers;k++) threats.push([]);
    const far=speed*horizon+hit+32;
    for (let i=0;i<s.bullets.length;i++) {
      const b=s.bullets[i], V=norm(b.vx,b.vy), time=min(horizon,r.lifetime-b.age/r.hz);
      if (V<0.01 || time<=0 || dist(m,b)>V*time+far) continue;
      const path=trace(b.x,b.y,b.vx/V,b.vy/V,V,0,time,r.bounces-b.bounces,8,rounded);
      addDanger(path,0);
      if (path.length>1 && path[path.length-1].obscure>0 && casts<205) {
        const alt=trace(b.x,b.y,b.vx/V,b.vy/V,V,0,min(0.7,time),r.bounces-b.bounces,4,!rounded);
        addDanger(alt.slice(1),3);
      }
    }
    // 同步决策的第一步看不见新弹，预留对手立即开炮的可能。
    for (let i=0;i<foes.length;i++) {
      const e=foes[i];
      if (e.cd>0.001 || e.d>min(530,r.shotSpeed*0.76+muzzle+86) || e.h.idle>9) continue;
      if (e.gun>1.15 && e.d>270) continue;
      const path=fromGun(e.t,e.t.gun,min(0.76,horizon),2);
      if (path[0].d>=muzzle-2) addDanger(path,1);
    }
  }

  // 用实际炮管而非期望角度检查本次开火。每段先估算相遇时刻，再用预测车位校正。
  function trigger() {
    if (!ready) return null;
    const ray=fromGun(m,m.gun,min(1.65,1350/r.shotSpeed),4);
    if (ray[0].d<muzzle+2) return null;
    let candidate=null, best=0;
    for (let j=0;j<ray.length;j++) {
      const l=ray[j];
      if (j>0 && l.obscure) break;
      for (let i=0;i<foes.length;i++) {
        const e=foes[i], t=e.t;
        const tx=t.x-l.x, ty=t.y-l.y;
        let at=clamp(tx*l.u+ty*l.v,0,l.d);
        let time=max(0,l.t+at/l.V);
        if (sq(tx-at*l.u)+sq(ty-at*l.v)>sq(hit+speed*l.end+6)) continue;
        const miss0=norm(tx-at*l.u,ty-at*l.v);
        let p;
        for (let k=0;k<2;k++) {
          p=j ? predict(e,time) : impact(e,time,0);
          at=clamp((p.x-l.x)*l.u+(p.y-l.y)*l.v,0,l.d);
          time=max(0,l.t+at/l.V);
        }
        const miss=norm(p.x-l.x-l.u*at,p.y-l.y-l.v*at);
        const short=time<0.18, err=e.h.err;
        const stationary=e.h.still>=3 || norm(e.vx,e.vy)<10;
        const alt=short || stationary ? 16 : max(6,17-err*12);
        const weight=min(miss,miss0+alt);
        if (min(miss,miss0)>hit+1.5 || time>s.remaining+hit/l.V) continue;
        const spare=s.ammo>=min(3,r.maxShots), late=urgent || s.remaining<time+1.5;
        let tolerance=short || late ? hit+0.6 : min(hit-1,12+err*9+(spare?3:0));
        if (e.d<155 && j===0) tolerance=hit+0.7;
        if (weight>tolerance && !(time<0.28 && miss<hit-1 && e.threat<=dt)) continue;
        if (j>0 && time>0.95 && !spare && !stationary && !late) continue;
        if (time>1.13 && !spare && !late && e.d>510 && !stationary) continue;
        if (e.evasive && !late && !stationary && e.sight && time>0.40 && e.d>212
            && s.ammo===1 && r.maxShots>1 && quiet<2.7 && e.threat>0.20) continue;
        if (protect && time>0.50 && !stationary) continue;
        let score=112-weight*1.65-time*42-j*8 + (stationary?10:0)
          + (e.threat<dt && time<0.37 ? 22 : 0) + (late?12:0);
        if (score>best) {
          best=score;
          candidate={e,time,miss,score,bank:j};
        }
      }
    }
    if (!candidate) return null;
    // 若目标躲开，追踪回弹直到越过本次规划时域；近似原路折返时避免向死角盲射。
    let home=INF;
    for (let j=1;j<ray.length;j++) {
      const q=ray[j], x=m.x-q.x, y=m.y-q.y;
      const a=clamp(x*q.u+y*q.v,0,q.d);
      if (sq(x-q.u*a)+sq(y-q.v*a)<sq(hit+4)) home=min(home,q.t+a/q.V);
    }
    if (home<0.27 && candidate.time>home-0.075 && candidate.miss>6) return null;
    if (home<0.46 && candidate.time>0.34 && candidate.score<76 && !urgent) return null;
    candidate.home=home;
    if (candidate.time>0.47 && candidate.e.sight && candidate.e.d<205 &&
        abs(wrap(candidate.e.a-m.gun))/r.turret<r.reload) return null;
    addDanger(ray,2);
    return candidate;
  }

  // 搜索的代价分为硬碰撞、擦弹余量和战术车位。时间窗内求两条运动线段的最近点。
  let nav, battle, aimSide, ideal, charge, cover, width, decay, shot, saved;
  let cornerRisk, prepare, guard;
  // 在弹道真正与某一步相交之前，就给可能来不及横移的分支降权。
  // 此项只用来保留候选，不累加到后续真实碰撞的代价中。
  function foresight(q,k) {
    const t=(k+1)*dt;
    let loss=0;
    for (let i=0;i<warnings.length && i<6;i++) {
      const w=warnings[i];
      if (w.b<t || w.a>t+0.50 || w.near>t+0.64) continue;
      const x=q.x-w.x, y=q.y-w.y;
      const at=clamp((x*w.u+y*w.v)/w.V,w.a,w.b);
      const lead=at-t;
      if (lead<-0.01 || lead>0.50) continue;
      const z=sq(x-w.u*w.V*at)+sq(y-w.v*w.V*at);
      if (z>sq(hit+22)) continue;
      const gap=sqrt(z)-hit-w.margin;
      const lateral=abs(q.c*w.v-q.s*w.u);
      const can=speed*max(0,lead)*min(1,lateral+lead*r.turn*0.42);
      const short=max(0,9-gap-can);
      loss+=w.scale*(0.083*sq(max(0,15-gap))+short*short*3.25)*(1-1.75*max(0,lead));
    }
    return loss*decay[k];
  }
  function risk(q,p,k) {
    const list=threats[k];
    if (!list.length) return;
    const vx=(q.x-p.x)/dt, vy=(q.y-p.y)/dt;
    let cost=0;
    for (let j=0;j<list.length;j++) {
      const b=list[j], x=b.x-p.x, y=b.y-p.y, u=b.vx-vx, v=b.vy-vy;
      const at=clamp(-(x*u+y*v)/(u*u+v*v+1e-8),b.lo,b.hi);
      const d2=sq(x+u*at)+sq(y+v*at);
      if (d2>sq(hit+20+b.margin)) continue;
      const clearance=sqrt(d2)-hit, gap=clearance-b.margin;
      const w=b.kind===1 ? (b.bank?0.37:0.82) : b.kind===3 ? 0.20 : 1;
      let loss=0;
      if (gap<16) loss=(16-gap)*(16-gap)*0.23;
      if (gap<4) loss+=sq(4-gap)*3.3;
      if (clearance<0.55) {
        const danger= (b.kind===3 ? 310 : b.kind===1 ? (b.bank ? 1500 : 13000)
          : b.kind===2 ? 25000 : b.uncertain ? 46000 : 220000);
        loss+=danger*(1+min(0.7,0.035*(0.55-clearance)));
      }
      if (b.kind===2 && gap<1) q.self=min(q.self,k*dt+at);
      cost+=loss*w;
    }
    q.risk+=cost*decay[k];
  }

  function posture(q,k) {
    const e=nav.target, g=nav.goal;
    const x=q.x,y=q.y, X=x-m.x, Y=y-m.y;
    let val=0;
    if (!battle) {
      const dx=g.x-x,dy=g.y-y, d=norm(dx,dy);
      val= -d * (nav.retreat?0.65:1.05);
      if (d>12) val+=6*abs((dx*q.c+dy*q.s)/d);
      if (!e.sight && e.d<245) {
        const ex=e.t.x-x,ey=e.t.y-y;
        const a=abs(ex*q.s-ey*q.c)/max(1,norm(ex,ey));
        val+=10*a;
        if (guard) val+=1.55*min(255,norm(ex,ey)) + a*10;
      }
      if (cornerRisk && k<2 && casts<180) {
        const p=e.points[k+1];
        if (open(x,y,p.x,p.y,shell)) val-=cornerRisk;
      }
    } else {
      const f=e.points[min(e.points.length-1,k+1)];
      const dx=f.x-x,dy=f.y-y,d=max(1,norm(dx,dy));
      const lateral=abs(dx*q.s-dy*q.c)/d;
      const side=(Y*dx-X*dy)/d;
      const far=max(0,d-ideal), near=max(0,ideal-d);
      val-=far*(charge?1.38:0.63)+near*(cover?1.45:0.94);
      // 横置车身，保留瞬间换向的余地。对手冷却尚长时允许快速贴近。
      val+=lateral*(charge ? 10 : (d<300 ? 42 : 22));
      if (prepare && k<3) {
        val+=lateral*44+0.75*abs(side);
        if (k===0) val+=0.9*abs(side);
      }
      val+=side*aimSide*(charge?0.12:0.32);
      if (d<ideal+55 && !charge) val+=min(35,abs(side))*0.14;
      if (d<82) val-=max(0,82-d)*1.8;
      if (d>285 && norm(g.x-e.t.x,g.y-e.t.y)>36) val-=norm(x-g.x,y-g.y)*0.45;
      if (nav.retreat) val-=0.48*norm(x-g.x,y-g.y);
    }
    // 在多车近战里，远离第二条近距离枪线，尤其避免把车开进另一辆车。
    for (let i=0;i<min(3,foes.length);i++) {
      const f=foes[i];
      if (f.d>350 || (!f.sight && f.d>150)) continue;
      const t=f.points[min(k+1,f.points.length-1)];
      const d=norm(t.x-x,t.y-y);
      if (d<2*r.radius+9) val-=(2*r.radius+9-d)*12;
      if (f!==e && f.sight) val-=max(0,245-d)*0.73;
      if (f.sight && f.threat<0.21 && d<150 && !charge)
        val-=max(0,150-d)*0.54;
    }
    return val;
  }
  function roll(p,k,omega,move) {
    const a=p.dir+omega;
    const c=cos(a), z=sin(a);
    const q={x:p.x,y:p.y,dir:a,c,s:z,risk:p.risk,self:p.self,
      total:p.total,root:p.root,score:0,move,omega,from:p};
    if (move) {
      // 车身每物理帧先转向，再移动，取各步方向的平均值。
      const h=abs(omega)/spin, travel=speed*dt*move;
      const f=max(0,h-1/(dt*r.hz))*0.5;
      const dx=(c*(1-f)+p.c*f)*travel, dy=(z*(1-f)+p.s*f)*travel;
      slide(q,p.x+dx,p.y+dy);
      if (sq(q.x-p.x)+sq(q.y-p.y)<sq(travel)*0.17) q.risk+=1.5;
    }
    if (!k) {
      q.root={heading:a,move,x:q.x,y:q.y};
      if (last && last.move*move<0 && !dangerCount) q.risk+=2.8;
      if (!move && stuck>2) q.risk+=4;
    }
    risk(q,p,k);
    const v=posture(q,k);
    q.total+=v*(1-0.044*k);
    q.score=q.total*0.22+v*0.86-q.risk-(warnings.length?foresight(q,k):0);
    return q;
  }
  // 按位置与车身角度去重，防止几乎重合的前进轨迹挤掉整条倒车退路。
  function offer(set,q) {
    let L=set.length;
    if (L===width && q.score<=set[L-1].score) return;
    for (let j=0;j<L;j++) {
      const p=set[j];
      if (abs(q.x-p.x)<7 && abs(q.y-p.y)<7 && abs(q.dir-p.dir)<spin*0.82) {
        if (p.score>=q.score) return;
        for (let i=j;i<L-1;i++) set[i]=set[i+1];
        L--;
        break;
      }
    }
    let i=min(width-1,L);
    while (i>0 && q.score>set[i-1].score) { set[i]=set[i-1]; i--; }
    set[i]=q;
  }
  function steer() {
    const e=nav.target;
    battle=e.sight && (e.d<345 || (e.d<550 && !nav.retreat));
    const gunTime=max(0,abs(wrap(e.a-m.gun))-hit/max(1,e.d))/r.turret;
    const mine=max(shot?r.reload:m.cooldown,noSlot,gunTime);
    const delta=e.threat-mine;
    // 近距离隔墙对峙时，若对方正向路口逼近，不把自己送到贴脸互射的位置。
    const closing=-(e.vx*cos(e.a)+e.vy*sin(e.a))/speed;
    guard=!e.sight && e.d<min(245,59+r.shotSpeed*0.28) && e.threat<0.24 &&
      !urgent && (closing>0.32 || (mine>0.19 && quiet<0.66) || nav.retreat);
    cornerRisk=(!e.sight && e.d<230 && e.threat<0.21 && mine>0.16 && !urgent)
      ? 85*min(1,mine*3) : 0;
    prepare=battle && e.d<185 && e.threat<0.28 && delta<0.12 && !shot;
    cover=delta<-0.17 || nav.retreat || (s.ammo===0 && e.threat<0.34);
    const lethal=clamp(muzzle+hit+r.shotSpeed*(0.10+hit/speed),131,268);
    rushWindow=e.dry && e.threat>0.38 && !protect && foes.length<=2;
    charge=!!(battle && !protect && !nav.retreat &&
      ((delta>0.29 && e.d>118 && !shot) || (urgent && !cover && e.d>140) ||
      (rushWindow && (s.ammo || noSlot<e.threat+0.15))));
    ideal=lethal + (cover ? 58 : -11) + (crowd ? 26 : 0);
    if (battle && e.evasive && !cover && !crowd && exposureTime>1.5) ideal-=19;
    if (protect) ideal+=100;
    if (charge) ideal=max(88,lethal-89);
    if (e.d>340 && e.threat>0.28 && !cover) ideal-=25;
    aimSide=hand;
    if (battle) {
      const u=-sin(e.a),v=cos(e.a);
      const left=cast(m.x,m.y,-u,-v,109,body,true);
      const right=cast(m.x,m.y,u,v,109,body,true);
      if (left+24<right && left<52) hand=1;
      else if (right+24<left && right<52) hand=-1;
      aimSide=hand;
    }
    const tight=dangerCount>0 || hazardCount>0;
    if (warnings.length>6) warnings.sort((a,b)=>a.near-b.near);
    // 越拥挤，单条路径需要核验的弹段越多，限制总展开量。
    width=tight ? (hazardCount>70 ? 5 : hazardCount>35 ? 7 : 10) : (battle?6:4);
    const deep=tight ? layers : battle?6:5;
    decay=[];
    for (let i=0;i<deep;i++) decay.push(Math.exp(-i*dt*2.85));
    let set=[{x:m.x,y:m.y,dir:m.dir,c:cos(m.dir),s:sin(m.dir),risk:0,
      self:INF,total:0,root:null,move:0}];
    let backup=set[0];
    for (let k=0;k<deep;k++) {
      const pool=[];
      if (tight && saved.length) {
        const c=saved[min(k+1,saved.length-1)];
        backup=roll(backup,k,c.omega,c.move);
        offer(pool,backup);
      }
      for (let j=0;j<set.length;j++) {
        const p=set[j];
        for (let dir=-1;dir<=1;dir++) {
          const w=dir*spin;
          offer(pool,roll(p,k,w,1));
          offer(pool,roll(p,k,w,-1));
          if (!k || (tight && (dir || j===0))) offer(pool,roll(p,k,w,0));
        }
        if (!k || (j===0 && !tight)) {
          const want=battle && !charge ? e.a+PI/2 : between(p,nav.goal);
          const w=axis(want-p.dir);
          if (abs(w)>0.02 && abs(w)<spin-0.02) {
            offer(pool,roll(p,k,w,-1)); offer(pool,roll(p,k,w,1));
          }
          if (!k && pressure>0.8) {
            offer(pool,roll(p,k,0,0.5)); offer(pool,roll(p,k,0,-0.5));
          }
        }
      }
      set=pool;
    }
    let best=set[0];
    if (tight && best.risk>75 && hazardCount<55) {
      // 额外核验全速急转、直行、反向等完整机动，避免短期最优挤掉逃生路线。
      let start=best;
      for (let j=0;j<deep && start.from;j++) start=start.from;
      for (let j=0;j<14;j++) {
        let q=start;
        const sign=j%2?1:-1, z=floor(j/2), turn=z===0?0:z%2?spin:-spin;
        for (let k=0;k<deep && q.risk<=best.risk+180;k++) {
          const w=k<Math.ceil(z/2)?turn:0;
          q=roll(q,k,w,sign);
          if (k===deep-1 && q.score>best.score) best=q;
        }
      }
    }
    saved=[];
    for (let q=best;q.from;q=q.from) saved.push({omega:q.omega,move:q.move});
    saved.reverse();
    return best;
  }

  // 反射法只负责产生候选角，必须再用加厚后的真实墙体逐段验证。
  let origin, pick, bankLimit;
  function mirrors(e) {
    const list=[];
    const x=origin.x,y=origin.y, t=e.t;
    for (let i=0;i<faces.length;i++) {
      const w=faces[i],v=w.v;
      const z=v?w.x0:w.y0, lo=v?w.y0:w.x0, hi=v?w.y1:w.x1;
      const a=(v?x:y)-z, b=(v?t.x:t.y)-z, c=v?y:x, d=v?t.y:t.x;
      const gap=abs(a)-shell;
      if (gap<3 || gap>640 || hi-lo<4) continue;
      const mid=(lo+hi)*0.5, rad=(hi-lo)*0.5;
      const h=norm(gap,max(0,abs(c-mid)-rad)) + norm(abs(b)-shell,max(0,abs(d-mid)-rad));
      if (h>bankLimit) continue;
      list.push({v,z:z+(a>0?shell:-shell),lo,hi,h,a,b});
    }
    list.sort((a,b)=>a.h-b.h);
    return list;
  }
  function solution(e,F,G,offset) {
    const O=origin, n=G ? 2 : F ? 1 : 0;
    let p=e.t, dx,dy,L, time;
    // 更新虚像与飞行时间。炮塔本帧瞄准的是下一次决策时的出发点。
    for (let k=0;k<3;k++) {
      let X=p.x, Y=p.y;
      if (G) { if (G.v) X=2*G.z-X; else Y=2*G.z-Y; }
      if (F) { if (F.v) X=2*F.z-X; else Y=2*F.z-Y; }
      dx=X-O.x;dy=Y-O.y; L=norm(dx,dy);
      if (L>r.shotSpeed*r.lifetime+muzzle+hit || (F && L>bankLimit+40)) return;
      time=dt+max(0,L-muzzle)/r.shotSpeed+n*flightLoss/r.hz;
      if (!k && F) {
        const step=F.v?dx:dy;
        if (abs(step)<0.1) return;
        const t=(F.z-(F.v?O.x:O.y))/step;
        if (t<=0 || t>=1.08) return;
        const h=F.v?O.y+dy*t:O.x+dx*t;
        if (h<F.lo-56 || h>F.hi+56) return;
      }
      if (k<2) p=n ? predict(e,time) : impact(e,time,dt);
    }
    if (L<1 || time>s.remaining+0.07) return;
    const angle=atan(dy,dx)+(offset?offset/L:0);
    const slip=abs(wrap(angle-m.gun));
    const lag=max(0,slip/r.turret-dt,m.cooldown-dt);
    const steady=e.h.still>=4;
    const score=159 - time*71 - n*13 - abs(offset||0)*0.85
      - 94*lag - 4*slip + (steady?16:0) + (e.d<190 && e.sight?18:0)
      + (e.threat<0.19 && e.d<290 ? 12 : 0)
      + (last && last.target===e.t.id ? 10 : 0)
      + (e===nav.target?6:0) - min(16,e.h.err*14);
    if (pick && score<=pick.score) return;
    if (casts>=maxCasts && F) return;
    let x=O.x,y=O.y,u=cos(angle),v=sin(angle), left=L;
    for (let k=0;k<n;k++) {
      const w=k?G:F;
      const part=w.v?u:v;
      if (abs(part)<0.04) return;
      const d=(w.z-(w.v?x:y))/part;
      if (d<(k?4:muzzle+3) || d>left-5) return;
      const along=w.v?y+d*v:x+d*u;
      if (along<w.lo+1.5 || along>w.hi-1.5) return;
      const real=cast(x,y,u,v,d+1,shell,rounded);
      if (abs(real-d)>0.45 || clipped || abs(w.v ? hdX : hdY)<0.99) return;
      left-=d;
      x+=d*u; y+=d*v;
      if (w.v) u=-u; else v=-v;
      x+=u*0.02; y+=v*0.02; left-=0.02;
    }
    const reach=left-sqrt(max(0,hit*hit-sq(offset||0)))*0.70;
    if (reach>0 && cast(x,y,u,v,reach,shell,rounded)<reach-0.001) return;
    pick={e,score,angle,n,time};
  }
  function aim(next) {
    origin=next;
    pick=null;
    const count=min(foes.length,4);
    for (let i=0;i<count;i++) {
      const e=foes[i];
      solution(e,null,null,0);
      if ((!pick || pick.e!==e) && e.d<420 && casts<maxCasts) {
        solution(e,null,null,hit*0.61);
        solution(e,null,null,-hit*0.61);
      }
    }
    bankLimit=min(1130,r.shotSpeed*min(1.67,r.lifetime)+muzzle);
    let left=map.walls.length>450 ? 45 : hazardCount>52 ? 64 : 114;
    if (r.bounces>0 && (!pick || pick.time>0.47)) {
      for (let i=0;i<min(3,count) && left>0 && casts<maxCasts;i++) {
        const e=foes[i];
        if (e.d>bankLimit || (pick && pick.e===e && pick.n===0)) continue;
        const list=mirrors(e), L=min(34,list.length);
        for (let j=0;j<L && left>0 && casts<maxCasts;j++) {
          const w=list[j];
          if (w.a*w.b<0 && abs(w.b)>75) continue;
          solution(e,w,null,0); left--;
        }
        if (r.bounces<2 || (pick && pick.score>92) || i>0) continue;
        // 先检查两次反弹中折线路径下界较小的墙对，双向都试。
        let tried=0;
        for (let j=1;j<min(15,L) && tried<50 && left>0 && casts<maxCasts;j++) {
          const g=list[j];
          for (let k=0;k<j && tried<50 && left>0;k++) {
            const w=list[k];
            if (w.v===g.v && abs(w.z-g.z)<18) continue;
            solution(e,w,g,0); solution(e,g,w,0);
            tried+=2; left-=2;
          }
        }
      }
    }
    if (pick) return pick;
    const e=nav.target;
    const future=predict(e,dt+min(0.6,e.d/r.shotSpeed));
    let pre=between(origin,future);
    // 目标在拐角背后时，提前沿下一段通道转炮。
    if (!e.sight && e.d>235 && plan && plan.route.length>1 && dist(m,nav.goal)<90) {
      const q=plan.route, p=center(q[q.length-2]);
      const a=between(origin,p);
      pre+=clamp(wrap(a-pre),-0.5,0.5);
    }
    return {angle:pre,e,n:-1};
  }

  return function(state,api) {
    s=state; m=s.me; map=s.map; r=s.rules;
    if (!s.enemies.length || m.alive===false) return {};
    dt=1/r.decisionHz; ds=dt*r.shotSpeed; speed=r.speed; spin=r.turn*dt;
    hit=r.shell+r.radius; body=r.radius+r.wall*0.5; shell=r.shell+r.wall*0.5;
    if (!prev || s.time<prev.time || cols!==map.cols || rows!==map.rows) reset(api);
    ticks++;
    casts=0; maxCasts=260;
    urgent=s.remaining<min(12,r.limit*0.18);
    ready=s.ammo>0 && m.cooldown<=0.0001;
    observe();
    scout();
    nav=route(api);
    incoming();
    shot=trigger();
    const choice=steer();
    const next=choice.root;
    const lock=aim(next);
    let fire=!!shot;
    if (fire && choice.self<INF && !(shot.time+0.11<choice.self && shot.time<0.18 && shot.miss<10))
      fire=false;
    if (fire && shot.bank===0 && shot.time<0.73) shot.e.h.attempts++;
    const goal=nav.goal;
    return remember({
      heading:wrap(next.heading),move:next.move,aim:wrap(lock.angle),fire,
      target:fire?shot.e.t.id:lock.e.t.id,waypoint:{x:goal.x,y:goal.y}
    });
  };
})();
function decide(state, api) {
  return zhefeng(state, api);
}

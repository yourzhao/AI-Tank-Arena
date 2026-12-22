// Kestrel · 隼  |  AI 坦克竞技场 v1
// 同步、确定性、无外部依赖。所有缓存均为本局私有。
function decide(state, api) {
  return Kestrel.play(state, api);
}

var Kestrel = (function () {
  "use strict";
  const PI = Math.PI, TAU = PI * 2, HALF = PI / 2;
  const { abs, min, max, sin, cos, sqrt, atan2, floor, ceil } = Math;
  const clamp = (x, a, b) => x < a ? a : x > b ? b : x;
  const norm = (x, y) => sqrt(x * x + y * y);
  function wrap(a) {
    if (a > 3*PI || a < -3*PI) a %= TAU;
    if (a > PI) a -= TAU;
    if (a < -PI) a += TAU;
    return a;
  }
  let map, rules, me, state, cols, rows, cell, size, sides, graph;
  let step, dt, turn, gunStep, bulletSpeed, wallR, tankR, hitR, muzzle;
  let lastTime, seed, tick, memory, focusId, lastAim, lastMove, fired;
  let dist, prev, queue, source, hide, hideAt, orbit, stuck, lastX, lastY;
  let tracks, focus, goal, hurry, ready, crowded, hazardCount, wait, opponents, attack;
  let hx, hy, edge, px, py;
  const H = 14, FP = 22;
  const hazards = Array.from({ length: H }, () => []);

  function reset() {
    step = rules.speed / rules.decisionHz;
    dt = 1 / rules.decisionHz;
    turn = dt * rules.turn;
    gunStep = dt * rules.turret;
    bulletSpeed = rules.shotSpeed;
    wallR = rules.shell + rules.wall * 0.5;
    tankR = rules.radius + rules.wall * 0.5;
    hitR = rules.radius + rules.shell;
    muzzle = hitR + 5;
    cell = map.cell;
    cols = map.cols;
    rows = map.rows;
    size = cols * rows;
    seed = map.seed;
    sides = new Uint8Array(size);
    const points = new Uint8Array((rows + 1) * (cols + 1));
    // 同一条墙只在相邻的格子登记。合并过的长墙也逐格展开。
    for (const w of map.walls) {
      let x = Math.round(min(w[0], w[2]) / cell);
      let y = Math.round(min(w[1], w[3]) / cell);
      let x2 = Math.round(max(w[0], w[2]) / cell);
      let y2 = Math.round(max(w[1], w[3]) / cell);
      if (x === x2) {
        for (; y < y2; y++) {
          let i = y * cols + x, p = i + y;
          if (x) sides[i - 1] |= 2;
          if (x < cols) sides[i] |= 1;
          points[p] = points[p + cols + 1] = 1;
        }
      } else {
        for (; x < x2; x++) {
          let i = y * cols + x, p = i + y;
          if (y) sides[i - cols] |= 8;
          if (y < rows) sides[i] |= 4;
          points[p] = points[p + 1] = 1;
        }
      }
    }
    // 低四位为墙面，高四位仅标记向本格突出的圆形墙端。
    for (let i = 0; i < size; i++) {
      let p = i + floor(i / cols), m = sides[i];
      if (!(m & 5) && points[p]) m |= 16;
      if (!(m & 6) && points[p + 1]) m |= 32;
      if (!(m & 9) && points[p + cols + 1]) m |= 64;
      if (!(m & 10) && points[p + cols + 2]) m |= 128;
      sides[i] = m;
    }
    dist = new Int32Array(size);
    queue = new Int32Array(size);
    prev = new Int32Array(size);
    source = hide = focusId = -1;
    hideAt = -100;
    tick = stuck = lastMove = 0;
    lastX = me.x;
    lastY = me.y;
    fired = null;
    lastAim = me.gun;
    memory = Object.create(null);
    orbit = (me.id & 1) ? -1 : 1;
  }
  function index(x, y) {
    return clamp(floor(x / cell), 0, cols - 1) + cols * clamp(floor(y / cell), 0, rows - 1);
  }
  const cx = i => (i % cols + 0.5) * cell;
  const cy = i => (floor(i / cols) + 0.5) * cell;

  // 按格穿越的连续碰撞检测。返回首碰距离，hx,hy 为碰撞法线。
  // 对墙面使用偏移平面，对墙端求射线和圆的交点。
  function cast(x, y, u, v, range, r) {
    let a = floor(x / cell), b = floor(y / cell);
    let sx = u >= 0 ? 1 : -1, sy = v >= 0 ? 1 : -1;
    let fx = sx > 0 ? 2 : 1, fy = sy > 0 ? 8 : 4;
    let ix = abs(u) > 1e-8 ? 1 / u : 0, iy = abs(v) > 1e-8 ? 1 / v : 0;
    edge = 0;
    for (let n = 0; n < 64; n++) {
      if (a < 0 || a >= cols || b < 0 || b >= rows) return range;
      let m = sides[a + b * cols], l = a * cell - x, t = b * cell - y;
      let tx = ix ? (l + (sx > 0 ? cell : 0) - ((m & fx) ? sx * r : 0)) * ix : 1e9;
      let ty = iy ? (t + (sy > 0 ? cell : 0) - ((m & fy) ? sy * r : 0)) * iy : 1e9;
      let d = min(tx, ty, range);
      if (m & 240) {
        for (let j = 16; j <= 128; j *= 2) {
          if (!(m & j)) continue;
          let dx = l + ((j & 160) ? cell : 0), dy = t + (j >= 64 ? cell : 0);
          let q = dx * v - dy * u, z = r * r - q * q;
          if (z <= 0) continue;
          let p = dx * u + dy * v;
          if (p <= 0) continue;
          let g = p - sqrt(z);
          if (g < d) {
            d = g;
            hx = (g * u - dx) / r;
            hy = (g * v - dy) / r;
            edge = 1;
          }
        }
        if (edge) return max(0, d);
      }
      if (d >= range) return range;
      if (tx <= ty) {
        if (m & fx) {
          hx = -sx; hy = 0;
          return max(0, d);
        }
        a += sx;
      } else {
        if (m & fy) {
          hx = 0; hy = -sy;
          return max(0, d);
        }
        b += sy;
      }
    }
    return range;
  }
  function clear(x, y, a, b, r) {
    let dx = a - x, dy = b - y, d = norm(dx, dy);
    return d < 0.01 || cast(x, y, dx / d, dy / d, d, r) >= d - 0.001;
  }
  // 单步位移小于车体半径，投影回合法位置并保留沿墙速度。
  function slide(x, y) {
    let a = floor(x / cell), b = floor(y / cell), m = sides[a + b * cols];
    let l = a * cell, t = b * cell, r = tankR;
    if (m & 1) x = max(x, l + r);
    if (m & 2) x = min(x, l + cell - r);
    if (m & 4) y = max(y, t + r);
    if (m & 8) y = min(y, t + cell - r);
    if (m & 240) {
      let i = x - l > cell * 0.5, j = y - t > cell * 0.5;
      if (m & (j ? (i ? 128 : 64) : (i ? 32 : 16))) {
        let dx = x - l - (i ? cell : 0), dy = y - t - (j ? cell : 0);
        let z = dx * dx + dy * dy;
        if (z < r * r && z > 0.001) {
          let k = r / sqrt(z) - 1;
          x += dx * k;
          y += dy * k;
        }
      }
    }
    px = x; py = y;
  }
  function routes() {
    let start = index(me.x, me.y);
    if (source === start) return;
    source = start;
    dist.fill(100000);
    dist[start] = 0;
    queue[0] = start;
    for (let i = 0, n = 1; i < n; i++) {
      let j = queue[i], near = graph[j];
      for (let k = 0; k < near.length; k++) {
        let h = near[k];
        if (dist[h] !== 100000) continue;
        dist[h] = dist[j] + 1;
        prev[h] = j;
        queue[n++] = h;
      }
    }
  }
  function waypoint(i, x, y) {
    if (dist[i] === 100000) return {x: cx(source), y: cy(source)};
    if (dist[i] <= 4 && clear(me.x, me.y, x, y, tankR + 0.7)) return {x,y};
    for (let n = 0; n < size && dist[i] > 3; n++) i = prev[i];
    for (let n = dist[i]; n > 0; n--) {
      let a = cx(i), b = cy(i);
      if (clear(me.x, me.y, a, b, tankR + 0.5)) return {x:a, y:b};
      i = prev[i];
    }
    return {x:cx(source), y:cy(source)};
  }


  // 实测位移能区分持续直行、倒车、撞墙和突然刹车。
  function observe(e) {
    let x = e.x, y = e.y, dx = x - me.x, dy = y - me.y;
    let d = norm(dx, dy), angle = atan2(dy, dx), id = e.id;
    let old = memory[id], vx = e.vx || 0, vy = e.vy || 0;
    let straight = 0, still = 0, spin = 0, jitter = 0;
    if (old) {
      let k = 1 / max(dt * 0.5, state.time - old.t);
      let mx = (x - old.x) * k, my = (y - old.y) * k;
      vx = mx * 0.73 + 0.27 * vx;
      vy = my * 0.73 + 0.27 * vy;
      let err = norm(vx - old.vx, vy - old.vy);
      straight = err < 16 ? old.straight + 1 : 0;
      still = norm(mx, my) < 6 ? old.still + 1 : 0;
      jitter = old.jitter * 0.7 + 0.3 * min(1, err / rules.speed);
      let da = wrap(e.dir - old.dir);
      if (abs(da) > 0.04 && da * old.da > 0) spin = (da + old.da) * 0.5;
    }
    memory[id] = {x,y,vx,vy,dir:e.dir,t:state.time,straight,still,jitter,
                  da:old ? wrap(e.dir - old.dir) : 0};
    let i = index(x, y), los = clear(me.x, me.y, x, y, wallR);
    let exposed = los || (d < 340 && cast(me.x, me.y, cos(angle), sin(angle), d, wallR) > d - hitR);
    let toward = abs(wrap(e.gun - wrap(angle + PI)));
    let face = max(0, 1 - toward / 1.2), cd = e.cooldown || 0;
    let count = 0, left = rules.lifetime;
    for (let b of state.bullets) {
      if (b.owner !== id) continue;
      count++;
      left = min(left, rules.lifetime - b.age / rules.hz);
    }
    if (count >= rules.maxShots) cd = max(cd,min(left,0.85));
    let approach = max(cd, (toward - 0.12) / rules.turret, 0);
    let priority = (exposed ? 2.2 : 0) + 260 / (d + 60) + 2.8 / (dist[i] + 1)
                 + (exposed ? 0.45 * face : 0) + (id === focusId ? 0.28 : 0);
    let xs = [x], ys = [y], speed = norm(vx, vy);
    let stable = min(1, straight / 5);
    let confidence = clamp(0.76 + 0.22 * stable - jitter * 0.66, 0.3, 1);
    for (let j = 1; j <= FP; j++) {
      let factor = dt * confidence * max(0, 1 - max(0, j - 3 - stable * 6) * 0.13);
      if (spin && j <= 3) {
        let a = spin * (1 - j * 0.19), c = cos(a), s = sin(a);
        let tx = vx * c - vy * s;
        vy = vx * s + vy * c;
        vx = tx;
      }
      slide(xs[j-1] + vx * factor, ys[j-1] + vy * factor);
      xs.push(px); ys.push(py);
    }
    return {e,x,y,d,i,angle,los,exposed,toward,cd,face,approach,priority,
            xs,ys,still,straight,speed,confidence};
  }
  function chooseCover() {
    if (hide >= 0 && tick - hideAt < 11 && !stuck) return hide;
    let best = -1e9;
    // 只枚举身边的格子，优先留有退路且远离交火的拐角。
    for (let n = 0; n < min(size, 65); n++) {
      let i = queue[n];
      if (dist[i] > 5) break;
      let x = cx(i), y = cy(i), exits = graph[i].length;
      let value = -dist[i] * 17 + (i === hide ? 26 : 0)
                - (exits === 1 ? 46 : exits > 2 ? 21 : 0);
      let near = 1e5;
      for (let j = 0; j < tracks.length; j++) {
        let t = tracks[j], d = norm(t.x - x, t.y - y);
        near = min(near, d);
        value -= max(0, 390 - d) * 0.22;
        if (d < 490 && clear(x, y, t.x, t.y, wallR)) value -= 85;
      }
      value += min(480, near) * 0.43;
      if (value > best) { best = value; hide = i; }
    }
    hideAt = tick;
    return hide;
  }
  let danger, seek, goalAngle, goalDist, avoid, cross, hold, flank;
  function strategy() {
    tracks = state.enemies.map(observe);
    tracks.sort((a,b) => b.priority - a.priority);
    let t = focus = tracks[0];
    focusId = t.e.id;
    let free = state.ammo > 0;
    ready = free && me.cooldown <= 0.00001;
    wait = free ? me.cooldown : max(me.cooldown, 0.9);
    hurry = state.remaining < max(10, min(26, (dist[t.i] + 4) * 1.45));
    crowded = tracks.length >= 3 && !hurry;
    opponents = [];
    for (let u of tracks) {
      if (u.d <= 355 && opponents.length < 4) {
        u.myTurn = max(wait,(abs(wrap(u.angle-me.gun)) - 0.1) / rules.turret);
        opponents.push(u);
      }
    }
    attack = false;
    danger = null;
    let threat = -1, seen = 0;
    for (let u of tracks) {
      if (!u.exposed || u.d > 610) continue;
      seen++;
      let w = (1.45 - min(1, u.approach)) * 260 / (u.d + 60);
      if (w > threat) { danger = u; threat = w; }
    }
    hold = !hurry && (crowded || (tracks.length === 2 && dist[t.i] > 3));
    avoid = !!danger && (seen >= 2 || crowded || wait > 0.25 && danger.approach < wait || !free);
    cross = false;
    flank = false;
    let point;
    if (danger && danger.d < 430) {
      let u = danger, dx = cos(u.angle), dy = sin(u.angle);
      let canRush = !avoid && u.d < 355 && u.myTurn < 0.36 && u.approach > u.myTurn + 0.23;
      attack = canRush;
      let want = avoid ? 325 : canRush ? 54 : (hurry ? 125 : 188);
      let press = clamp((u.d - want) / (canRush ? 46 : 103), avoid ? -1.25 : -0.85, canRush ? 3 : 0.9);
      if (avoid) press = min(-0.44, press);
      let ax = dx * press - dy * orbit, ay = dy * press + dx * orbit;
      let left = cast(me.x, me.y, -dy * orbit, dx * orbit, 110, tankR);
      let right = cast(me.x, me.y, dy * orbit, -dx * orbit, 110, tankR);
      if (left < 13 && right > left + 15) {
        orbit = -orbit;
        ax = dx * press - dy * orbit;
        ay = dy * press + dx * orbit;
      }
      cross = !canRush && u.approach < 0.48;
      flank = canRush;
      point = {x:me.x + ax * 100, y:me.y + ay * 100};
    } else if (hold || (!hurry && !free && t.d < 315)) {
      let i = chooseCover();
      point = waypoint(i, cx(i), cy(i));
    } else {
      point = waypoint(t.i, t.x, t.y);
    }
    goal = point;
    goalAngle = atan2(goal.y - me.y, goal.x - me.x);
    goalDist = norm(goal.x - me.x, goal.y - me.y);
    seek = goalDist > 9;
  }


  // 把每段飞行裁到决策时间片。保留分数时间，避免高速弹在两帧之间漏检。
  function addLine(x, y, u, v, speed, begin, end, pad, kind) {
    let a = begin / dt, b = min(H, end / dt), dx = u * speed * dt, dy = v * speed * dt;
    for (let i = max(0, floor(a)); i < b; i++) {
      let xx = x + (i - a) * dx, yy = y + (i - a) * dy;
      let rad = (i + 1) * step + 52 + dt * speed;
      if (abs(xx - me.x) > rad || abs(yy - me.y) > rad) continue;
      hazards[i].push({x:xx,y:yy,dx,dy,lo:max(0,a-i),hi:min(1,b-i),pad,kind});
      if (kind !== 1) hazardCount++;
    }
  }
  // kind=0 在场弹，1 可能的敌方新弹，2 我方待发弹，3 墙端偏转的备用轨迹。
  function flight(x, y, u, v, speed, time, until, count, kind) {
    let pad = kind === 2 ? 2 : 0;
    for (let j = 0; j < 12 && time < until - 0.00001; j++) {
      let len = (until - time) * speed;
      let d = cast(x, y, u, v, len, wallR);
      let end = time + d / speed;
      if (kind !== 2 || j > 0) addLine(x,y,u,v,speed,time,end,pad,kind);
      if (count >= rules.bounces || d >= len - 0.001) return;
      count++;
      if (edge && kind === 0 && end < 0.82 && hazardCount < 85) {
        // 若引擎先走完一个物理帧才做推出，圆端的反作用法线会改变。
        let a = hx, b = hy, ex = x+d*u, ey = y+d*v;
        let overshoot = (ceil(end*rules.hz)/rules.hz-end)*speed;
        let nx = a*wallR + overshoot*u, ny = b*wallR + overshoot*v;
        let r = max(0.01,norm(nx,ny));
        nx /= r; ny /= r;
        let dot = min(0,2*(nx*u+ny*v));
        if (abs(a*ny-b*nx) > 0.035) {
          flight(ex+nx*0.04,ey+ny*0.04,u-dot*nx,v-dot*ny,speed,end,min(0.99,until),count,3);
          hx = a; hy = b; edge = 1;
        }
      }
      pad = min(10, pad + (edge ? 7 : 2.3));
      x += d * u + hx * 0.02;
      y += d * v + hy * 0.02;
      let f = 2 * (hx * u + hy * v);
      u -= f * hx; v -= f * hy;
      time = end;
    }
  }
  function incoming() {
    hazardCount = 0;
    for (let i = 0; i < H; i++) hazards[i].length = 0;
    for (let b of state.bullets) {
      let life = min(dt * H, rules.lifetime - b.age / rules.hz);
      let speed = norm(b.vx,b.vy);
      if (speed < 0.1 || life <= 0) continue;
      if (norm(b.x-me.x, b.y-me.y) > 48 + life * (rules.speed + speed)) continue;
      flight(b.x,b.y,b.vx/speed,b.vy/speed,speed,0,life,b.bounces,0);
    }
    // 即使炮弹尚未出现，也为已对准的炮管预留横移空间。
    for (let t of tracks) {
      if (t.cd > dt * 1.5 || t.d > 365) continue;
      let u = cos(t.e.gun), v = sin(t.e.gun);
      if (cast(t.x,t.y,u,v,muzzle+2,wallR) < muzzle + 2) continue;
      let delay = t.cd > 0.001 ? dt : 0;
      flight(t.x+muzzle*u,t.y+muzzle*v,u,v,bulletSpeed,delay,0.91,rules.bounces-1,1);
    }
  }
  let impact;
  function risk(k,x,y,dx,dy) {
    let row = hazards[k], cost = 0;
    for (let i = 0; i < row.length; i++) {
      let h = row[i], a = h.x - x, b = h.y - y;
      if (abs(a) > 98 || abs(b) > 98) continue;
      let u = h.dx - dx, v = h.dy - dy;
      let t = clamp(-(a*u+b*v)/(u*u+v*v+1e-8), h.lo, h.hi);
      a += u*t; b += v*t;
      let r2 = a*a + b*b;
      if (r2 > 2601) continue;
      let gap = sqrt(r2) - hitR - h.pad;
      if (h.kind === 1) {
        cost += max(0, 9-gap) * (k < 4 ? 2.5 : 1.1);
      } else if (h.kind === 3) {
        if (gap < 6) cost += (6-gap) * 37;
      } else {
        if (gap < 1.35) {
          if (gap+h.pad < 0.85) impact = min(impact,k+t);
          cost += gap < -h.pad + 0.85 ? 18000 + 60 * (1-gap) : 1800 + 80 * (1.35-gap);
        } else if (gap < 13) {
          cost += (13-gap)*(13-gap)*0.54;
        }
        if (gap < 18) cost += (18-gap)*0.32;
      }
    }
    return cost;
  }


  // 评估尚未发射的近距离威胁，防止躲一发炮弹时冲进另一辆车的射界。
  // 等待时间已计入炮塔转角和敌方在场弹量，墙后不计直接射击威胁。
  function exposure(x,y,dir,k) {
    let sum = 0, time = (k+1)*dt;
    for (let j = 0; j < opponents.length; j++) {
      let t = opponents[j];
      if (t.cd > time+0.14 || t.d > 215 + 2*step*(k+1)) continue;
      let a = t.xs[k+1], b = t.ys[k+1], dx = x-a, dy = y-b;
      let r2 = dx*dx + dy*dy;
      if (r2 > 225*225) continue;
      let d = sqrt(r2);
      if (d < 1) { sum += 160; continue; }
      let turnNeed = abs(wrap(atan2(dy,dx)-t.e.gun));
      if (turnNeed > time*rules.turret + 0.47) continue;
      let free = cast(a,b,dx/d,dy/d,d,wallR);
      if (free < d - hitR*0.76 || free < muzzle) continue;
      let lateral = abs(dx*sin(dir)-dy*cos(dir))/d;
      let unsafe = max(0, 178-d-32*lateral);
      if (unsafe <= 0) continue;
      let first = t.myTurn + 0.16 < t.approach && t.exposed;
      let mult = first ? 0.13 : t.myTurn > time + 0.06 || t !== danger ? 1.12 : 0.54;
      sum += mult * unsafe * (0.51 + max(0,124-d)*0.009);
    }
    return sum;
  }

  // 有限时域控制。前进和倒车同时搜索，按 6 个物理步的平均朝向估算弧线。
  // 遇险时再对靠前的若干方案追加刹车、折返或二次转向。
  const pathX = new Float64Array(H+1), pathY = new Float64Array(H+1);
  let plans, best, horizon, record, emergency;
  function trial(a, m, delay, cut, b, n) {
    let x = me.x, y = me.y, dir = me.dir;
    let score = 0, loss = 0, dGoal = goalDist, slow = 0;
    let first = delay ? 0 : m;
    let u = danger;
    if (first !== lastMove && lastMove) score -= 2;
    score -= min(1.6, abs(wrap(a - me.dir))) * (seek ? 2.5 : 0.4);
    if (seek && !first) score -= 6;
    impact = H + 1;
    if (record) { pathX[0] = x; pathY[0] = y; }
    for (let k = 0; k < horizon; k++) {
      let target = k < cut ? a : b, throttle = k < delay ? 0 : k < cut ? m : n;
      if (k && !u && dGoal < step * 0.72 && !emergency) throttle = 0;
      let da = clamp(wrap(target - dir), -turn, turn);
      let angle = dir + da * (0.5 + rules.decisionHz * 0.5 / rules.hz);
      dir = wrap(dir + da);
      let len = step * throttle * (1 - da * da / 24);
      slide(x + cos(angle)*len, y + sin(angle)*len);
      let dx = px - x, dy = py - y, covered = norm(dx,dy);
      let w = 1 - 0.046*k;
      if (hazards[k].length) {
        loss += risk(k,x,y,dx,dy) * w * w;
        if (!record && loss > 1500 && best && best.loss < 300) return;
      }
      x = px; y = py;
      if (record) { pathX[k+1] = x; pathY[k+1] = y; }
      let d = norm(x-goal.x,y-goal.y);
      score += (dGoal - d) * w * (hold && !u ? 0.48 : 1) * (k < 3 ? 1.4 : 1);
      dGoal = d;
      if (throttle) {
        let scrape = step - covered;
        score -= scrape * (stuck > 2 ? 1.6 : 0.49) * w;
        if (k < 3) slow += scrape;
      }
      if (opponents.length && (k === 0 || k === 2 || k === 4 || k === 7)) {
        score -= exposure(x,y,dir,k) * w;
      }
      if (u) {
        let rx = x - u.xs[k+1], ry = y - u.ys[k+1], range = norm(rx,ry);
        let close = avoid ? 140 : flank ? 57 : 103;
        if (range < close) score -= w * (close-range)*0.29;
        if (range < 2*rules.radius+3) score -= 52;
        if (cross && range > 1) {
          let side = abs(dx * ry - dy * rx) / range;
          score += w * (side * 0.63 + 1.5 * abs(sin(dir-u.angle)));
        }
        if ((k === 3 || k === 7 || k === 11) && !flank &&
            !clear(x,y,u.xs[k+1],u.ys[k+1],wallR)) score += avoid ? 36 : 12;
      }
    }
    if (record) return;
    if (seek && slow > 22) score -= 13;
    if (seek && stuck > 2 && !first) score -= 19;
    let utility = score - loss;
    if (impact <= H) utility -= 50000 + (H - impact) * 5500;
    let p = {a,m,delay,cut,b,n,first,utility,loss,impact};
    if (!best || utility > best.utility) best = p;
    if (cut === H) plans.push(p);
  }

  function drive() {
    plans = [];
    best = null;
    record = false;
    emergency = hazardCount > 0;
    horizon = emergency ? H : 10;
    let busy = hazardCount > 75;
    let count = busy ? 14 : emergency ? 20 : 12;
    let preferred = seek ? goalAngle : wrap(focus.angle + HALF);
    function tryWay(angle, delay) {
      angle = wrap(angle);
      let m = abs(wrap(angle - me.dir)) > HALF ? -1 : 1;
      let a = m > 0 ? angle : wrap(angle + PI);
      trial(a,m,delay,H,0,0);
    }
    tryWay(preferred,0);
    if (emergency || abs(wrap(preferred-me.dir)) > 0.62 && abs(wrap(preferred-me.dir)) < 2.52) tryWay(preferred,2);
    trial(me.dir,1,0,H,0,0);
    trial(me.dir,-1,0,H,0,0);
    trial(me.dir,0,0,H,0,0);
    let side = wrap(focus.angle + HALF);
    if (abs(wrap(side-me.dir)) > HALF) side = wrap(side+PI);
    trial(side,0,0,H,0,0);
    for (let i = 0; i < count; i++) tryWay(me.dir + i*TAU/count,0);
    if (emergency || stuck || danger || goalDist < step * 11) {
      plans.sort((a,b) => b.utility-a.utility);
      let count2 = busy ? 2 : emergency ? 4 : 2;
      for (let i = 0; i < min(plans.length,count2); i++) {
        let p = plans[i];
        let change = !emergency && !danger ? clamp(Math.round(goalDist / step),1,9)
                     : clamp(floor(p.impact)-3, 2, i % 2 ? 6 : 4);
        trial(p.a,p.m,p.delay,change,p.a,-p.m);
        trial(p.a,p.m,p.delay,change,p.a,0);
        trial(p.a,p.m,p.delay,change,wrap(p.a+1.23),p.m || 1);
        trial(p.a,p.m,p.delay,change,wrap(p.a-1.23),p.m || -1);
      }
    }
    if (emergency && best.loss > 85 && !busy) {
      // 第一轮没有找到足够宽的空隙。尝试原地转向后起步，以及先横移再倒车。
      for (let s = -1; s <= 1; s += 2) {
        let a = wrap(me.dir + s*1.52);
        for (let m = -1; m <= 1; m += 2) {
          trial(a,m,1,H,0,0);
          trial(a,m,3,H,0,0);
          trial(a,m,0,2,wrap(me.dir-s*0.65),-m);
          trial(a,m,0,3,a,-m);
          trial(a,m,0,4,wrap(me.dir-s*0.65),m);
        }
      }
    }
    let p = best;
    record = true;
    horizon = H;
    trial(p.a,p.m,p.delay,p.cut,p.b,p.n);
    record = false;
    return p;
  }


  // 炮控。每次试射均从预计开火位置出发，逐段反射，比较弹、车
  // 同时到达的距离。镜面反射会改变瞄准角微调的符号。
  let aimBest, shotNow, refine, searchRange, workLeft, rayTargets, waitFrames;
  function lag(a) {
    return min(4, max(waitFrames, ceil(abs(wrap(a-me.gun))/gunStep - 0.00001)));
  }
  function probe(a, now, improve) {
    a = wrap(a);
    let skip = now ? 0 : max(1,lag(a));
    let x = pathX[skip], y = pathY[skip], u = cos(a), v = sin(a);
    let total = 0, parity = 1, stop = false;
    let maxLen = min(searchRange, rules.lifetime*bulletSpeed+muzzle);
    let top = null;
    for (let n = 0; n <= min(4,rules.bounces) && total < maxLen && !stop; n++) {
      if (--workLeft < 0) break;
      let d = cast(x,y,u,v,maxLen-total,wallR);
      let nx = hx, ny = hy;
      if (!n && d < muzzle + 4) break;
      let lower = !n ? muzzle : 0;
      for (let j = 0; j < rayTargets; j++) {
        let t = tracks[j];
        let rx = t.x-x, ry = t.y-y;
        let along = u*rx + v*ry;
        let reach = min(160, 36 + (skip*dt+(total+d)/bulletSpeed) * rules.speed);
        if (along < -reach || along > d + reach || abs(u*ry - v*rx) > reach) continue;
        let s = clamp(along, lower,d);
        for (let h = 0; h < 3; h++) {
          let frame = min(FP-0.001, skip + (total+s-muzzle)/(bulletSpeed*dt));
          let k = floor(frame), f = frame-k;
          rx = t.xs[k] + (t.xs[k+1]-t.xs[k])*f - x;
          ry = t.ys[k] + (t.ys[k+1]-t.ys[k])*f - y;
          let r = clamp(rx*u + ry*v, lower,d);
          if (abs(r-s) < 0.8) { s = r; break; }
          s = r;
        }
        let len = total + s, ex = rx-u*s, ey = ry-v*s, miss = norm(ex,ey);
        if (miss > hitR + 10) continue;
        let time = (len-muzzle) / bulletSpeed;
        let fixed = t.still > 4;
        let cost = time*(fixed ? 31 : 52) + n*7 + skip*5.1;
        cost += miss * (now ? 0.44 : 0.77) + max(0,miss-12)*1.3;
        cost += min(2,abs(wrap(a-lastAim)))*2.5;
        cost -= min(8,t.priority) * 1.6 + (fixed ? min(13,t.still*0.52) : 0);
        let q = 108 - cost;
        let margin = hitR - miss - n*1.9;
        if (improve && margin > -10 && (!refine || q > refine.q)) {
          let delta = parity * atan2(u*ry-v*rx, max(15,len));
          refine = {q,a:wrap(a + clamp(delta,-0.23,0.23))};
        }
        if (margin < 1.3) continue;
        if (now && margin < (time < 0.25 ? 2.4 : 4.3)) continue;
        if (!top || q > top.q) top = {q,a,n,time,miss,margin,t,len};
        if (miss < hitR-2) stop = true;
      }
      if (edge || d < 0.05) break;  // 不依赖擦过墙端产生的高敏感反射
      let dot = 2*(nx*u+ny*v);
      x += u*d + nx*0.01; y += v*d + ny*0.01;
      u -= dot*nx; v -= dot*ny;
      parity = -parity;
      total += d;
    }
    if (top) {
      if (now) shotNow = top;
      else if (!aimBest || top.q > aimBest.q) aimBest = top;
    }
    return top;
  }

  // 固定点迭代直接解拦截角。炮塔转动期间，射手也会移动。
  function lead(t) {
    let angle = t.angle;
    for (let i = 0; i < 3; i++) {
      let k = max(1,lag(angle)), x = pathX[k], y = pathY[k];
      let f = k + max(0,t.d-muzzle)/(bulletSpeed*dt);
      for (let h = 0; h < 3; h++) {
        let z = min(FP-0.001,f), j = floor(z);
        let dx = t.xs[j]+(z-j)*(t.xs[j+1]-t.xs[j])-x;
        let dy = t.ys[j]+(z-j)*(t.ys[j+1]-t.ys[j])-y;
        angle = atan2(dy,dx);
        f = k + max(0,norm(dx,dy)-muzzle)/(bulletSpeed*dt);
      }
    }
    return wrap(angle);
  }
  function sight() {
    waitFrames = ceil(max(0,me.cooldown)/dt-0.0001);
    let busy = hazardCount > 70 || state.bullets.length > 16;
    searchRange = busy ? 495 : 635;
    rayTargets = 0;
    for (let i = 0; i < tracks.length; i++) {
      if (tracks[i].d <= searchRange + 96) rayTargets = i+1;
    }
    rayTargets = min(rayTargets, busy ? 2 : 4);
    workLeft = busy ? 154 : rayTargets >= 3 ? 274 : 365;
    aimBest = shotNow = refine = null;
    if (ready) probe(me.gun, true, false);
    let initial = lead(focus);
    if (rayTargets) {
      for (let j = 0; j < rayTargets; j++) {
        let t = tracks[j], a = j ? lead(t) : initial;
        let p = probe(a,false,true);
        if (!p || p.n || p.miss > 9) {
          let spread = min(0.18, 14 / max(55,t.d));
          probe(a-spread,false,true);
          probe(a+spread,false,true);
        }
      }
      probe(lastAim,false,true);
      probe(me.gun,false,true);
      // 等角采样覆盖任意平墙组合，每帧交错。对几乎命中的射线再解析修正。
      let samples = busy ? 34 : rayTargets > 2 ? 66 : 88;
      if (waitFrames > 4 || !state.ammo) samples = ceil(samples*0.53);
      if (aimBest && aimBest.q > 96 && aimBest.n === 0) samples = 12;
      let phase = (tick * 0.38196601125) % 1;
      for (let j = 0; j < samples && workLeft > 14; j++) {
        let i = j % 2 ? -(j+1)/2 : j/2;
        probe(initial+(i+phase)*TAU/samples,false,true);
      }
      if (refine && workLeft > 0) {
        let a = refine.a;
        refine = null;
        probe(a,false,true);
        if (refine) probe(refine.a,false,false);
      }
    }
    let a = aimBest ? aimBest.a : initial;
    if (!aimBest && !focus.los && dist[focus.i] >= 2 && seek && !hold && !danger) {
      let i = focus.i;
      for (let j = 0; j < size && dist[i] > 2; j++) i = prev[i];
      if (dist[i] === 2) a = atan2(cy(i)-me.y,cx(i)-me.x);
    }
    return wrap(a);
  }

  function worthShot(p) {
    if (!p || !ready) return false;
    let urgent = p.time < 0.36 || (p.t.approach < 0.2 && p.t.d < 180);
    let reserve = state.ammo === 1 && !hurry;
    if (!urgent && !hurry) {
      // 对手装填时尽量逼近到难以横移闪避的距离。
      if (attack && p.t === danger && p.t.approach > 0.39 && p.t.d < 245 && p.time > 0.33) return false;
      if (!p.t.exposed && p.n > 0 && p.time > 0.41 && p.t.d < 202 && p.t.still < 4) return false;
      if (p.n && danger && danger.d < 166 && p.time > 0.5) return false;
    }
    let maxTime = p.t.still > 5 ? 1.88 : reserve ? 0.85 : crowded ? 1.23 : 1.46;
    if (p.time > maxTime || p.q < (reserve ? 53 : 27)) return false;
    if (aimBest && aimBest.q > p.q + (urgent ? 14 : 5.5) && p.margin < 12) return false;
    if (p.margin < 7 && p.time > 0.34 && aimBest && aimBest.miss < 8) return false;
    return true;
  }
  // 先按目标完全躲开的情况检查回弹。若会威胁当前路线，带上新弹重新规划。
  function safeShot(p, plan) {
    let u = cos(me.gun), v = sin(me.gun);
    let n = hazardCount;
    flight(me.x+muzzle*u,me.y+muzzle*v,u,v,bulletSpeed,0,min(rules.lifetime,dt*H),0,2);
    if (hazardCount === n) return plan;
    let extra = 0;
    impact = H + 1;
    for (let k = 0; k < H; k++) {
      let row = hazards[k], h = row.length-1;
      if (h < 0 || row[h].kind !== 2) continue;
      let x = pathX[k], y = pathY[k];
      extra += risk(k,x,y,pathX[k+1]-x,pathY[k+1]-y);
    }
    if (extra < 35) return plan;
    if (n > 58 || plan.impact <= H) return null;
    let other = drive();
    if (other.impact <= H || other.loss > plan.loss+92) return null;
    return other;
  }
  function play(s, api) {
    state = s; me = s.me; map = s.map; rules = s.rules; graph = map.graph;
    if (!s.enemies.length) return {};
    if (!sides || s.time < lastTime || seed !== map.seed ||
        map.cols !== cols || map.rows !== rows || (s.time === 0 && tick)) reset();
    // 用未曾反弹的新弹校对炮口位置，避免依赖引擎未公布的枪管长度。
    if (fired) {
      for (let b of s.bullets) {
        if (b.owner !== me.id || b.bounces || b.age > rules.hz*dt+1) continue;
        let dx = b.x - fired.x - b.vx*b.age/rules.hz;
        let dy = b.y - fired.y - b.vy*b.age/rules.hz;
        let measured = norm(dx,dy);
        if (measured > hitR - 2 && measured < hitR + 16) muzzle = 0.55*muzzle + 0.45*measured;
      }
      fired = null;
    }
    lastTime = s.time;
    tick++;
    stuck = lastMove && norm(me.x-lastX,me.y-lastY) < 2.6 ? min(10,stuck+1) : 0;
    lastX = me.x; lastY = me.y;
    routes();
    strategy();
    incoming();
    let plan = drive();
    let aim = sight(), fire = false, victim = aimBest ? aimBest.t : focus;
    if (worthShot(shotNow)) {
      let ok = safeShot(shotNow,plan);
      if (ok) {
        plan = ok;
        fire = true;
        aim = me.gun;
        victim = shotNow.t;
      }
    }
    lastAim = wrap(aim);
    lastMove = plan.first;
    if (fire) fired = {x:me.x,y:me.y};
    return {
      heading:wrap(plan.a), move:lastMove, aim:lastAim, fire,
      target:victim.e.id,
      waypoint:{x:clamp(goal.x,tankR,map.width-tankR),y:clamp(goal.y,tankR,map.height-tankR)}
    };
  }
  return {play};
})();

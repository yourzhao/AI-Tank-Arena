// 玄甲：全图弹道缓存 + 时空束搜索走位 + 预判炮术与贴身安全校验
const XA_PI = Math.PI;
const XA_TWO_PI = Math.PI * 2;
const XA_HMAX = 72;
const XA_MAXSEG = 72;
let XA = null;

function xa_wrap(a) {
  if (a > XA_PI) {
    a -= XA_TWO_PI;
    if (a > XA_PI) a -= XA_TWO_PI;
  } else if (a < -XA_PI) {
    a += XA_TWO_PI;
    if (a < -XA_PI) a += XA_TWO_PI;
  }
  return a;
}
function xa_clamp(v, lo, hi) {
  return v < lo ? lo : v > hi ? hi : v;
}
function xa_rayCircle(x, y, dx, dy, cx, cy, r) {
  const ax = cx - x, ay = cy - y;
  const proj = ax * dx + ay * dy;
  const c = ax * ax + ay * ay - r * r;
  if (c < -1e-7) return 0;
  if (proj <= 0 || proj * proj < c) return Infinity;
  return Math.max(0, proj - Math.sqrt(proj * proj - c));
}
// 与竞技场物理一致的“圆头线段墙”射线检测（墙厚已并入半径）。
function xa_wallHit(walls, x, y, dx, dy, range, r) {
  let distance = range + 1, nx = 0, ny = 0;
  const ex = x + dx * range, ey = y + dy * range;
  const x0 = Math.min(x, ex) - r - 1e-6, x1 = Math.max(x, ex) + r + 1e-6;
  const y0 = Math.min(y, ey) - r - 1e-6, y1 = Math.max(y, ey) + r + 1e-6;
  function hit(d, u, v) {
    if (d < -1e-6 || d > range + 1e-7 || d > distance + 1e-6) return;
    if (dx * u + dy * v >= -1e-9) return;
    if (Math.abs(d - distance) < 1e-6 && Math.abs(u * nx + v * ny) < 1e-6) {
      nx = -dx; ny = -dy;
    } else if (d < distance) {
      distance = Math.max(0, d); nx = u; ny = v;
    }
  }
  for (let wi = 0; wi < walls.length; wi++) {
    const w = walls[wi];
    const a = w[0], b = w[1], c = w[2], d = w[3];
    if (a > x1 || c < x0 || b > y1 || d < y0) continue;
    if (a === c && dx) {
      const u = dx < 0 ? 1 : -1;
      const t = (a + r * u - x) / dx;
      const yh = y + t * dy;
      if (yh >= b && yh <= d) hit(t, u, 0);
    } else if (b === d && dy) {
      const v = dy < 0 ? 1 : -1;
      const t = (b + r * v - y) / dy;
      const xh = x + t * dx;
      if (xh >= a && xh <= c) hit(t, 0, v);
    }
    for (let k = 0; k < 2; k++) {
      const cx = k ? c : a, cy = k ? d : b;
      if (cx < x0 || cx > x1 || cy < y0 || cy > y1) continue;
      const t = xa_rayCircle(x, y, dx, dy, cx, cy, r);
      if (t <= range) hit(t, (x + dx * t - cx) / r, (y + dy * t - cy) / r);
    }
  }
  return distance <= range ? {distance: distance, nx: nx, ny: ny} : null;
}

function xa_init(state) {
  const ru = state.rules, mp = state.map;
  const cols = mp.cols, rows = mp.rows, cell = mp.cell || 100;
  const fpd = Math.max(1, Math.round(ru.hz / ru.decisionHz));
  const depth = 2, maxDepth = 3, ghost = 24;
  const hplan = maxDepth * fpd + ghost;
  const hmax = Math.max(XA_HMAX, hplan);
  const near = new Array(cols * rows);
  const wallLimit = ru.radius + ru.wall / 2;
  const pad = wallLimit + 3;
  for (let i = 0; i < cols * rows; i++) near[i] = [];
  for (let wi = 0; wi < mp.walls.length; wi++) {
    const w = mp.walls[wi];
    const c0 = Math.max(0, Math.floor((w[0] - pad) / cell));
    const c1 = Math.min(cols - 1, Math.floor((w[2] + pad) / cell));
    const r0 = Math.max(0, Math.floor((w[1] - pad) / cell));
    const r1 = Math.min(rows - 1, Math.floor((w[3] + pad) / cell));
    for (let rr = r0; rr <= r1; rr++) {
      for (let cc = c0; cc <= c1; cc++) near[rr * cols + cc].push(w);
    }
  }
  XA = {
    map: mp, rules: ru, walls: mp.walls, graph: mp.graph, cols: cols, rows: rows, cell: cell,
    fpd: fpd, depth: depth, maxDepth: maxDepth, ghost: ghost, hplan: hplan, hmax: hmax,
    dt: 1 / ru.hz, speed: ru.speed, speedStep: ru.speed / ru.hz,
    turnStep: ru.turn / ru.hz, turretStep: ru.turret / ru.hz,
    maxturn: ru.turn * fpd / ru.hz,
    shotSpeed: ru.shotSpeed, wallR: ru.shell + ru.wall / 2,
    wallLimit: wallLimit, tankHit: ru.radius + ru.shell,
    lifeF: ru.lifetime * ru.hz, lifeTicks: Math.ceil(ru.lifetime * ru.hz),
    bouncesLimit: ru.bounces, maxHops: cols * rows > 260 ? 3 : 5,
    near: near, cache: Object.create(null), stamp: 0,
    hCount: new Uint16Array(hmax), hData: new Float64Array(hmax * XA_MAXSEG * 4),
    hazAny: false, hazLoad: 0,
    leadDamp: 0.85,
    sx: 0, sy: 0, meId: -1, termPool: 14, beamK: 10, goalWeight: 1.0, hopCost: 6.5,
    orbitWeight: 2.5
  };
}

// ---------- 炮弹轨迹缓存与时空危险数据 ----------
function xa_growEntry(e, need) {
  let cap = e.cap;
  if (need <= cap) return;
  while (cap < need) cap = Math.min(XA.lifeTicks, Math.max(need, cap * 2 + 8));
  const nc = new Uint8Array(cap), nd = new Float64Array(cap * 8);
  if (e.counts) { nc.set(e.counts); nd.set(e.data); }
  e.counts = nc; e.data = nd; e.cap = cap;
}
function xa_extendEntry(e, want) {
  if (want <= e.len) return;
  const maxLen = Math.max(0, Math.floor(XA.lifeF) - e.age0);
  if (want > maxLen) want = maxLen;
  xa_growEntry(e, want);
  const walls = XA.walls, r = XA.wallR, speed = XA.shotSpeed, dt = XA.dt;
  const lifeF = XA.lifeF, lim = XA.bouncesLimit, eps = 1e-5;
  while (e.len < want && e.alive) {
    if (e.age + 1 > lifeF) { e.alive = false; break; }
    const idx = e.len;
    let x = e.bx, y = e.by, dx = e.bdx, dy = e.bdy;
    let bounces = e.bb, harmful = e.harmful, range = speed * dt;
    let seg = 0, aliveTick = true;
    for (let sub = 0; sub < 4 && range > 1e-5; sub++) {
      const hit = xa_wallHit(walls, x, y, dx, dy, range, r);
      const dist = hit ? hit.distance : range;
      const nx = x + dx * dist, ny = y + dy * dist;
      if (harmful && dist > 1e-12 && seg < 2) {
        const off = (idx * 2 + seg) * 4;
        e.data[off] = x; e.data[off + 1] = y; e.data[off + 2] = nx; e.data[off + 3] = ny;
        seg++;
      }
      x = nx; y = ny; range -= dist;
      if (!hit) break;
      if (bounces >= lim) { aliveTick = false; break; }
      bounces++;
      if (e.owner === XA.meId) harmful = true; // 己方炮弹第一次反弹后才会伤到自己
      const dot = 2 * (dx * hit.nx + dy * hit.ny);
      dx -= dot * hit.nx; dy -= dot * hit.ny;
      const len = Math.hypot(dx, dy);
      if (len < 1e-9) { aliveTick = false; break; }
      dx /= len; dy /= len;
      x += dx * eps; y += dy * eps;
    }
    e.counts[idx] = seg;
    e.len = idx + 1; e.age++; e.bx = x; e.by = y; e.bdx = dx; e.bdy = dy;
    e.bb = bounces; e.harmful = harmful;
    if (!aliveTick) e.alive = false;
  }
}
function xa_newEntry(b) {
  const speed = XA.shotSpeed;
  const e = {
    age0: b.age, len: 0, cap: 0, counts: null, data: null,
    bx: b.x, by: b.y, bdx: b.vx / speed, bdy: b.vy / speed,
    bb: b.bounces, age: b.age, alive: true,
    owner: b.owner, harmful: !(b.owner === XA.meId && b.bounces === 0)
  };
  xa_growEntry(e, Math.min(XA.lifeTicks, XA.hmax + 8));
  xa_extendEntry(e, Math.min(XA.lifeTicks, XA.hmax + 8));
  return e;
}
function xa_prepareHazards(state) {
  const hc = XA.hCount, hd = XA.hData, maxs = XA_MAXSEG, hplan = XA.hplan;
  hc.fill(0, 0, hplan);
  XA.hazAny = false;
  XA.hazLoad = 0;
  XA.stamp++;
  const cache = XA.cache, bullets = state.bullets;
  for (let bi = 0; bi < bullets.length; bi++) {
    const b = bullets[bi];
    let e = cache[b.id];
    if (!e || b.age < e.age0) { e = xa_newEntry(b); cache[b.id] = e; }
    e._seen = XA.stamp;
    const off = b.age - e.age0;
    const want = Math.min(XA.lifeTicks, off + XA.hmax);
    if (e.alive && want > e.len) xa_extendEntry(e, want);
    const upto = Math.min(e.len - off, hplan);
    for (let k = 0; k < upto; k++) {
      const idx = off + k;
      const c = e.counts[idx];
      if (!c) continue;
      let dst = hc[k];
      if (dst + c > maxs) c = maxs - dst;
      if (c <= 0) continue;
      const srcBase = idx * 8, dstBase = (k * maxs + dst) * 4;
      XA.hazAny = true;
      XA.hazLoad += c;
      if (c >= 2) {
        hd[dstBase] = e.data[srcBase]; hd[dstBase + 1] = e.data[srcBase + 1];
        hd[dstBase + 2] = e.data[srcBase + 2]; hd[dstBase + 3] = e.data[srcBase + 3];
        hd[dstBase + 4] = e.data[srcBase + 4]; hd[dstBase + 5] = e.data[srcBase + 5];
        hd[dstBase + 6] = e.data[srcBase + 6]; hd[dstBase + 7] = e.data[srcBase + 7];
      } else {
        hd[dstBase] = e.data[srcBase]; hd[dstBase + 1] = e.data[srcBase + 1];
        hd[dstBase + 2] = e.data[srcBase + 2]; hd[dstBase + 3] = e.data[srcBase + 3];
      }
      hc[k] = dst + c;
    }
  }
  for (const id in cache) if (cache[id]._seen !== XA.stamp) delete cache[id];
}
// 返回 -1 表示按当前轨迹会命中；否则返回一个小的“擦弹”风险代价。
function xa_hazRisk(x, y, k) {
  const n = XA.hCount[k];
  if (!n) return 0;
  const hd = XA.hData, base = k * XA_MAXSEG * 4;
  const hitR = XA.tankHit + 0.25, hit2 = hitR * hitR;
  const nearR = hitR + 11, near2 = nearR * nearR;
  let min2 = near2;
  for (let i = 0; i < n; i++) {
    const o = base + i * 4;
    const ax = hd[o], ay = hd[o + 1], bx = hd[o + 2], by = hd[o + 3];
    const vx = bx - ax, vy = by - ay, wx = x - ax, wy = y - ay;
    const vv = vx * vx + vy * vy;
    let t = vv > 1e-12 ? (wx * vx + wy * vy) / vv : 0;
    if (t < 0) t = 0; else if (t > 1) t = 1;
    const dx = wx - t * vx, dy = wy - t * vy;
    const d2 = dx * dx + dy * dy;
    if (d2 < min2) {
      min2 = d2;
      if (d2 < hit2) return -1;
    }
  }
  if (min2 >= near2) return 0;
  const margin = Math.sqrt(min2) - hitR;
  const z = 11 - margin;
  return z * z * 0.018;
}
function xa_separateXY(x, y) {
  const cell = XA.cell, cols = XA.cols, rows = XA.rows, lim = XA.wallLimit;
  let ci = Math.floor(x / cell), cj = Math.floor(y / cell);
  if (ci < 0) ci = 0; else if (ci >= cols) ci = cols - 1;
  if (cj < 0) cj = 0; else if (cj >= rows) cj = rows - 1;
  const list = XA.near[cj * cols + ci];
  for (let i = 0; i < list.length; i++) {
    const w = list[i], a = w[0], b = w[1], c = w[2], d = w[3];
    if (x < a - lim || x > c + lim || y < b - lim || y > d + lim) continue;
    const qx = x < a ? a : x > c ? c : x, qy = y < b ? b : y > d ? d : y;
    const ux = x - qx, uy = y - qy, len = Math.sqrt(ux * ux + uy * uy);
    if (len > 0 && len < lim) {
      const f = lim / len - 1;
      x += ux * f; y += uy * f;
    }
  }
  XA.sx = x; XA.sy = y;
}
function xa_stepDir(dir, target, step) {
  let d = target - dir;
  if (d > XA_PI) d -= XA_TWO_PI;
  else if (d < -XA_PI) d += XA_TWO_PI;
  if (d > step) dir += step;
  else if (d < -step) dir -= step;
  else dir = target;
  if (dir > XA_PI) dir -= XA_TWO_PI;
  else if (dir < -XA_PI) dir += XA_TWO_PI;
  return dir;
}
function xa_clearForTank(x, y, tx, ty) {
  const dx = tx - x, dy = ty - y, d = Math.sqrt(dx * dx + dy * dy);
  if (d < 0.001) return true;
  return !xa_wallHit(XA.walls, x, y, dx / d, dy / d, d, XA.wallLimit + 0.35);
}
function xa_los(x, y, ex, ey) {
  const dx = ex - x, dy = ey - y, d = Math.sqrt(dx * dx + dy * dy);
  if (d <= XA.tankHit) return true;
  return !xa_wallHit(XA.walls, x, y, dx / d, dy / d, d - XA.tankHit - 0.05, XA.wallR);
}
function xa_cellCenter(c) {
  return {x: (c % XA.cols + 0.5) * XA.cell, y: (Math.floor(c / XA.cols) + 0.5) * XA.cell};
}

// ---------- 选点：在五步邻域内寻找“少被瞄准、又有合适开火角度”的位置 ----------
function xa_cellUtility(state, cx, cy, c, hop) {
  const me = state.me;
  let exp = 0, atk = 0, close = 0, minD = 1e9, vis = 0;
  for (let i = 0; i < state.enemies.length; i++) {
    const e = state.enemies[i];
    const dx = e.x - cx, dy = e.y - cy, d = Math.sqrt(dx * dx + dy * dy);
    if (d < minD) minD = d;
    if (d < 135) { const q = (135 - d) / 135; close += q * q; }
    if (d < 980 && xa_los(cx, cy, e.x, e.y)) {
      vis++;
      const a = Math.atan2(cy - e.y, cx - e.x);
      const diff = Math.abs(xa_wrap(a - e.gun));
      const align = Math.max(0, 1 - diff / 0.9);
      const df = Math.max(0.15, 1 - d / 1150);
      const ready = 1.0;
      exp += (0.85 + 0.75 * align) * df * ready;
      let fit = d < 170 ? Math.max(0.05, d / 170) * 0.8 : d > 450 ? Math.max(0.2, 450 / d) : 1;
      let val = fit * (1 + 0.12 * Math.min(6, e.kills));
      if (val > atk) atk = val;
    }
  }
  let util = atk * 36 - exp * 21 - close * 48;
  if (vis >= 2) util -= (vis - 1) * 3.5;
  util -= Math.min(minD, 900) * 0.012;
  util += Math.min(3, XA.graph[c].length) * 0.8;
  let hazard = 0;
  for (let k = 6; k < XA.hplan; k += 6) {
    const r = xa_hazRisk(cx, cy, k);
    if (r < 0) hazard += 32 / (1 + k * 0.04);
    else hazard += r * 1.8;
  }
  util -= hazard;
  return util;
}
function xa_chooseGoal(state) {
  const me = state.me, cols = XA.cols, rows = XA.rows, cell = XA.cell, V = cols * rows;
  const cur = xa_clamp(Math.floor(me.x / cell), 0, cols - 1) + cols * xa_clamp(Math.floor(me.y / cell), 0, rows - 1);
  const hops = new Int16Array(V); hops.fill(-1);
  const prev = new Int16Array(V); prev.fill(-1);
  const q = [cur]; hops[cur] = 0;
  let qh = 0;
  while (qh < q.length) {
    const c = q[qh++], h = hops[c];
    if (h >= XA.maxHops) continue;
    const nb = XA.graph[c];
    for (let j = 0; j < nb.length; j++) {
      const n = nb[j];
      if (hops[n] >= 0) continue;
      hops[n] = h + 1; prev[n] = c; q.push(n);
    }
  }
  const clock = Math.floor(state.time * 10 + 0.1);
  let focus = null, focusScore = -1e100;
  for (let i = 0; i < state.enemies.length; i++) {
    const e = state.enemies[i];
    const ddx = e.x - me.x, ddy = e.y - me.y, dd = Math.sqrt(ddx * ddx + ddy * ddy);
    const sc = (xa_los(me.x, me.y, e.x, e.y) ? 350 : 0) - dd * 0.7 - Math.min(40, e.kills * 12);
    if (sc > focusScore) { focusScore = sc; focus = e; }
  }
  let tanx = 0, tany = 0;
  if (focus) {
    const fx = me.x - focus.x, fy = me.y - focus.y, fd = Math.sqrt(fx * fx + fy * fy) || 1;
    const flank = Math.floor(state.time / 2.1) % 2 === 0 ? 1 : -1;
    tanx = -fy / fd * flank; tany = fx / fd * flank;
  }
  let bestC = -1, bestVal = -1e100;
  for (let qi = 1; qi < q.length; qi++) {
    const c = q[qi], h = hops[c];
    if (h <= 0) continue;
    const p = xa_cellCenter(c);
    const util = xa_cellUtility(state, p.x, p.y, c, h);
    const jitter = (((c * 2654435 + clock * 40503) & 1023) / 1024 - 0.5) * 0.08;
    let val = util - h * XA.hopCost + jitter;
    if (focus && XA.orbitWeight) {
      const ddx = p.x - me.x, ddy = p.y - me.y, dd = Math.sqrt(ddx * ddx + ddy * ddy);
      if (dd > 1) val += (ddx * tanx + ddy * tany) / dd * XA.orbitWeight;
    }
    if (val > bestVal) { bestVal = val; bestC = c; }
  }
  if (bestC < 0) {
    const nb = XA.graph[cur];
    bestC = nb.length ? nb[Math.floor(state.time * 10 + 0.1) % nb.length] : cur;
  }
  let c = bestC, chain = [];
  while (c !== cur && c >= 0) { chain.push(c); c = prev[c]; }
  chain.reverse();
  let goal = xa_cellCenter(chain.length ? chain[0] : bestC);
  for (let i = chain.length - 1; i >= 0; i--) {
    const p = xa_cellCenter(chain[i]);
    if (xa_clearForTank(me.x, me.y, p.x, p.y)) { goal = p; break; }
  }
  return {x: goal.x, y: goal.y, cell: bestC, curCell: cur};
}

// ---------- 束搜索：预测未来数步自己的转向/位移，并用缓存的弹道逐帧排险 ----------
function xa_terminalCost(node, state) {
  let cost = 0;
  for (let i = 0; i < state.enemies.length; i++) {
    const e = state.enemies[i];
    const dx = e.x - node.x, dy = e.y - node.y, d = Math.sqrt(dx * dx + dy * dy);
    if (d < 105) { const q = (105 - d) / 105; cost += q * q * 48; }
    if (d < 900 && xa_los(node.x, node.y, e.x, e.y)) {
      const a = Math.atan2(node.y - e.y, node.x - e.x);
      const diff = Math.abs(xa_wrap(a - e.gun));
      const align = Math.max(0, 1 - diff / 0.9);
      const reach = Math.max(0.12, 1 - d / 1000);
      const armed = 1.0;
      cost += (8.5 + 9.5 * align) * reach * armed;
    }
  }
  return cost;
}
// 对每个搜索节点做“保持当前航向”的延伸体检：防止只看眼前几步的分支把真正能逃生的分支挤掉。
function xa_coastCost(node, nextK, D) {
  if (!XA.hazAny) return 0;
  const end = (D || XA.depth) * XA.fpd + XA.ghost;
  let x = node.x, y = node.y, mv = node.move;
  const dx = Math.cos(node.dir), dy = Math.sin(node.dir), ss = XA.speedStep;
  let cost = 0;
  const stride = 2;
  let advanced = 0;
  for (let k = nextK; k < end; k += stride) {
    const want = k - nextK + 1;
    const adv = want - advanced;
    advanced = want;
    x += dx * ss * mv * adv; y += dy * ss * mv * adv;
    xa_separateXY(x, y); x = XA.sx; y = XA.sy;
    const r = xa_hazRisk(x, y, k);
    if (r < 0) return cost + 44 + (end - k) * 0.75;
    cost += r * (stride === 2 ? 1.8 : 0.9);
  }
  return cost;
}
function xa_planMove(state, goal, fine) {
  const me = state.me, fpd = XA.fpd, dt = XA.dt, sstep = XA.speedStep, stepT = XA.turnStep;
  const D = fine ? 3 : 2, mt = XA.maxturn;
  const DELTAS = fine
    ? [-mt, -mt * 5 / 6, -mt * 4 / 6, -mt * 3 / 6, -mt * 2 / 6, -mt / 6, 0,
       mt / 6, mt * 2 / 6, mt * 3 / 6, mt * 4 / 6, mt * 5 / 6, mt]
    : [-mt, -mt * 0.45, 0, mt * 0.45, mt];
  const MOVES = [-1, 0, 1];
  const gx = goal.x, gy = goal.y;
  const gdx0 = gx - me.x, gdy0 = gy - me.y;
  const root = {x: me.x, y: me.y, dir: me.dir, score: 0, dist: Math.sqrt(gdx0 * gdx0 + gdy0 * gdy0),
                parent: null, delta: 0, move: 0, head: me.dir, firstDelta: 0, firstMove: 0};
  let beam = [root], bestDead = null, termPool = XA.termPool;
  const HD = D * fpd;
  for (let dep = 0; dep < D; dep++) {
    const next = [], last = dep === D - 1;
    for (let bi = 0; bi < beam.length; bi++) {
      const p = beam[bi];
      for (let di = 0; di < DELTAS.length; di++) {
        const delta = DELTAS[di], target = p.dir + delta;
        for (let mi = 0; mi < MOVES.length; mi++) {
          const mv = MOVES[mi];
          let x = p.x, y = p.y, dir = p.dir, dead = false, risk = 0, deadTick = 0;
          for (let f = 0; f < fpd; f++) {
            dir = xa_stepDir(dir, target, stepT);
            x += Math.cos(dir) * sstep * mv; y += Math.sin(dir) * sstep * mv;
            xa_separateXY(x, y); x = XA.sx; y = XA.sy;
            const k = dep * fpd + f;
            const rr = xa_hazRisk(x, y, k);
            if (rr < 0) { dead = true; deadTick = k + 1; break; }
            risk += rr;
          }
          if (dead) {
            if (!bestDead || deadTick > bestDead.tick) {
              bestDead = {tick: deadTick, delta: dep === 0 ? delta : p.firstDelta,
                          move: dep === 0 ? mv : p.firstMove};
            }
            continue;
          }
          const gdx = gx - x, gdy = gy - y;
          const nd = Math.sqrt(gdx * gdx + gdy * gdy);
          const score = p.score + (p.dist - nd) * XA.goalWeight - risk;
          const node = {x: x, y: y, dir: dir, score: score, dist: nd, parent: p,
                        delta: delta, move: mv, head: target,
                        firstDelta: dep === 0 ? delta : p.firstDelta,
                        firstMove: dep === 0 ? mv : p.firstMove};
          node.score -= xa_coastCost(node, (dep + 1) * fpd, D);
          next.push(node);
        }
      }
    }
    if (last) {
      if (!next.length) break;
      next.sort(function (a, b) { return b.score - a.score; });
      let best = null, bestTotal = -1e100;
      const pool = Math.min(next.length, termPool);
      for (let i = 0; i < pool; i++) {
        const n = next[i];
        const total = n.score - xa_terminalCost(n, state);
        if (total > bestTotal) { bestTotal = total; best = n; }
      }
      if (best) {
        const actions = [];
        let n = best;
        while (n.parent) { actions.push({delta: n.delta, move: n.move}); n = n.parent; }
        actions.reverse();
        return {actions: actions, delta: actions[0].delta, move: actions[0].move, fallback: false};
      }
      break;
    }
    if (!next.length) break;
    next.sort(function (a, b) { return b.score - a.score; });
    let keep = XA.beamK;
    const load = XA.hazLoad;
    if (fine) {
      keep = load > 420 ? 1 : 2;
      termPool = Math.max(6, keep + 4);
    } else {
      if (load > 700) keep = 1;
      else if (load > 480) keep = 2;
      else if (load > 300) keep = 3;
      else if (load > 160) keep = 5;
      else if (load > 70) keep = 7;
      termPool = Math.max(6, Math.min(14, keep + 5));
    }
    beam = next.slice(0, keep);
  }
  if (bestDead) return {actions: null, delta: bestDead.delta, move: bestDead.move, fallback: true, deadTick: bestDead.tick};
  return {actions: null, delta: 0, move: 1, fallback: true, deadTick: 0};
}
function xa_replayPlan(state, plan) {
  const me = state.me, fpd = XA.fpd, n = plan.actions ? plan.actions.length * fpd : fpd;
  const xs = new Float64Array(n + 1), ys = new Float64Array(n + 1);
  xs[0] = me.x; ys[0] = me.y;
  let x = me.x, y = me.y, dir = me.dir, k = 0;
  if (plan.actions) {
    for (let ai = 0; ai < plan.actions.length; ai++) {
      const a = plan.actions[ai], target = dir + a.delta;
      for (let f = 0; f < fpd; f++) {
        dir = xa_stepDir(dir, target, XA.turnStep);
        x += Math.cos(dir) * XA.speedStep * a.move; y += Math.sin(dir) * XA.speedStep * a.move;
        xa_separateXY(x, y); x = XA.sx; y = XA.sy;
        xs[++k] = x; ys[k] = y;
      }
    }
  } else {
    const target = dir + plan.delta;
    for (let f = 0; f < fpd; f++) {
      dir = xa_stepDir(dir, target, XA.turnStep);
      x += Math.cos(dir) * XA.speedStep * plan.move; y += Math.sin(dir) * XA.speedStep * plan.move;
      xa_separateXY(x, y); x = XA.sx; y = XA.sy;
      xs[++k] = x; ys[k] = y;
    }
  }
  return {xs: xs, ys: ys};
}

// ---------- 炮术：直线预判、炮塔可达性、逐帧命中验证和反弹自伤检查 ----------
function xa_targetPriority(e, me) {
  let p = 1 + 0.12 * Math.min(8, e.kills);
  const d = Math.hypot(me.x - e.x, me.y - e.y);
  if (d < 700) {
    const diff = Math.abs(xa_wrap(Math.atan2(me.y - e.y, me.x - e.x) - e.gun));
    if (diff < 0.38 && e.cooldown < 0.25) p += 0.25;
  }
  return p;
}
// 预判位置：对快速变向的对手略收一点提前量，减少“瞄过头”。
function xa_predEnemy(e, t) {
  XA.px = e.x + e.vx * XA.leadDamp * t; XA.py = e.y + e.vy * XA.leadDamp * t;
}
function xa_traceShot(sx, sy, ang, startTick, enemies, maxTicks) {
  const dt = XA.dt, speed = XA.shotSpeed, wallR = XA.wallR, hitR = XA.tankHit;
  const walls = XA.walls, lifeF = XA.lifeF, lim = XA.bouncesLimit;
  let x = sx, y = sy, dx = Math.cos(ang), dy = Math.sin(ang), bounces = 0;
  const lastTick = maxTicks === undefined ? lifeF : Math.min(lifeF, maxTicks);
  for (let n = 1; n <= lastTick; n++) {
    let range = speed * dt;
    const tm = (startTick + n - 1) * dt;
    for (let sub = 0; sub < 4 && range > 1e-5; sub++) {
      const hit = xa_wallHit(walls, x, y, dx, dy, range, wallR);
      let d = hit ? hit.distance : range, ti = -1;
      for (let i = 0; i < enemies.length; i++) {
        const e = enemies[i];
        xa_predEnemy(e, tm);
        const tx = XA.px, ty = XA.py;
        const contact = xa_rayCircle(x, y, dx, dy, tx, ty, hitR);
        if (contact <= d) { d = contact; ti = i; }
      }
      x += dx * d; y += dy * d; range -= d;
      if (ti >= 0) return {idx: ti, id: enemies[ti].id, ticks: n};
      if (!hit) break;
      if (bounces >= lim) return null;
      bounces++;
      const dot = 2 * (dx * hit.nx + dy * hit.ny);
      dx -= dot * hit.nx; dy -= dot * hit.ny;
      const len = Math.hypot(dx, dy);
      if (len < 1e-9) return null;
      dx /= len; dy /= len; x += dx * 1e-5; y += dy * 1e-5;
    }
  }
  return null;
}
function xa_selfRisk(sx, sy, ang, startTick, ownPath, stopTicks) {
  const dt = XA.dt, speed = XA.shotSpeed, walls = XA.walls, wallR = XA.wallR;
  const hitR = XA.tankHit + 2.0, hit2 = hitR * hitR;
  let x = sx, y = sy, dx = Math.cos(ang), dy = Math.sin(ang), bounces = 0, harmful = false;
  const maxN = ownPath.xs.length - 1 - startTick + 1;
  let nMax = Math.min(XA.lifeTicks, maxN);
  if (stopTicks && stopTicks - 1 < nMax) nMax = stopTicks - 1;
  for (let n = 1; n <= nMax; n++) {
    let range = speed * dt;
    const pi = startTick + n - 1;
    for (let sub = 0; sub < 4 && range > 1e-5; sub++) {
      const hit = xa_wallHit(walls, x, y, dx, dy, range, wallR);
      const d = hit ? hit.distance : range;
      const nx = x + dx * d, ny = y + dy * d;
      if (harmful) {
        const px = ownPath.xs[pi], py = ownPath.ys[pi];
        const vx = nx - x, vy = ny - y, wx = px - x, wy = py - y;
        const vv = vx * vx + vy * vy;
        let t = vv > 1e-12 ? (wx * vx + wy * vy) / vv : 0;
        if (t < 0) t = 0; else if (t > 1) t = 1;
        const ux = wx - t * vx, uy = wy - t * vy;
        if (ux * ux + uy * uy < hit2) return true;
      }
      x = nx; y = ny; range -= d;
      if (!hit) break;
      if (bounces >= XA.bouncesLimit) return false;
      bounces++; harmful = true;
      const dot = 2 * (dx * hit.nx + dy * hit.ny);
      dx -= dot * hit.nx; dy -= dot * hit.ny;
      const len = Math.hypot(dx, dy);
      if (len < 1e-9) return false;
      dx /= len; dy /= len; x += dx * 1e-5; y += dy * 1e-5;
    }
  }
  return false;
}
function xa_addBankCandidates(state, sx, sy, startTick, out) {
  if (XA.bouncesLimit < 1) return;
  if (XA.walls.length > 70) return;
  const enemies = state.enemies, me = state.me, walls = XA.walls, r = XA.wallR;
  const c = XA.shotSpeed, t0 = startTick * XA.dt, hz = XA.rules.hz;
  const maxTau = XA.lifeF / hz - 0.18;
  for (let i = 0; i < enemies.length; i++) {
    const e = enemies[i];
    xa_predEnemy(e, t0);
    const tx0 = XA.px, ty0 = XA.py;
    const pri = xa_targetPriority(e, me) * 0.72;
    for (let wi = 0; wi < walls.length; wi++) {
      const w = walls[wi], a = w[0], b = w[1], X = w[2], Y = w[3];
      if (a === X) {
        for (let side = -1; side <= 1; side += 2) {
          const plane = a + side * r;
          if ((sx - plane) * side <= 0 || (tx0 - plane) * side <= 0) continue;
          let tau = Math.sqrt((2 * plane - tx0 - sx) * (2 * plane - tx0 - sx) + (ty0 - sy) * (ty0 - sy)) / c;
          for (let it = 0; it < 4; it++) {
            xa_predEnemy(e, t0 + tau);
            const qx = 2 * plane - XA.px - sx, qy = XA.py - sy;
            tau = Math.sqrt(qx * qx + qy * qy) / c;
          }
          if (!(tau > 0) || tau > maxTau) continue;
          xa_predEnemy(e, t0 + tau);
          const tx = XA.px, ty = XA.py;
          const px = 2 * plane - tx, py = ty;
          const ang = Math.atan2(py - sy, px - sx);
          const ux = Math.cos(ang), uy = Math.sin(ang);
          const s = (plane - sx) / ux;
          if (!(s > 0)) continue;
          const iy = sy + uy * s;
          if (iy < b + 0.08 || iy > Y - 0.08) continue;
          const bx = sx + ux * s, by = iy;
          if (xa_wallHit(walls, sx, sy, ux, uy, s - 0.12, r)) continue;
          const ox = tx - bx, oy = ty - by, od = Math.sqrt(ox * ox + oy * oy);
          const outRange = od - XA.tankHit - 0.4;
          if (outRange <= 0) continue;
          if (xa_wallHit(walls, bx, by, ox / od, oy / od, outRange, r)) continue;
          out.push({ang: ang, score: pri * 100 / (0.28 + tau), ticks: Math.ceil(tau * hz),
                    id: e.id, idx: i});
        }
      } else {
        for (let side = -1; side <= 1; side += 2) {
          const plane = b + side * r;
          if ((sy - plane) * side <= 0 || (ty0 - plane) * side <= 0) continue;
          let tau = Math.sqrt((tx0 - sx) * (tx0 - sx) + (2 * plane - ty0 - sy) * (2 * plane - ty0 - sy)) / c;
          for (let it = 0; it < 4; it++) {
            xa_predEnemy(e, t0 + tau);
            const qx = XA.px - sx, qy = 2 * plane - XA.py - sy;
            tau = Math.sqrt(qx * qx + qy * qy) / c;
          }
          if (!(tau > 0) || tau > maxTau) continue;
          xa_predEnemy(e, t0 + tau);
          const tx = XA.px, ty = XA.py;
          const px = tx, py = 2 * plane - ty;
          const ang = Math.atan2(py - sy, px - sx);
          const ux = Math.cos(ang), uy = Math.sin(ang);
          const s = (plane - sy) / uy;
          if (!(s > 0)) continue;
          const ix = sx + ux * s;
          if (ix < a + 0.08 || ix > X - 0.08) continue;
          const bx = ix, by = sy + uy * s;
          if (xa_wallHit(walls, sx, sy, ux, uy, s - 0.12, r)) continue;
          const ox = tx - bx, oy = ty - by, od = Math.sqrt(ox * ox + oy * oy);
          const outRange = od - XA.tankHit - 0.4;
          if (outRange <= 0) continue;
          if (xa_wallHit(walls, bx, by, ox / od, oy / od, outRange, r)) continue;
          out.push({ang: ang, score: pri * 100 / (0.28 + tau), ticks: Math.ceil(tau * hz),
                    id: e.id, idx: i});
        }
      }
    }
  }
}
function xa_shotCandidates(state, sx, sy, startTick) {
  const out = [], enemies = state.enemies, me = state.me;
  const c = XA.shotSpeed, t0 = startTick * XA.dt;
  for (let i = 0; i < enemies.length; i++) {
    const e = enemies[i];
    let tau = Math.sqrt((e.x - sx) * (e.x - sx) + (e.y - sy) * (e.y - sy)) / c;
    for (let it = 0; it < 4; it++) {
      xa_predEnemy(e, t0 + tau);
      const qx = XA.px - sx, qy = XA.py - sy;
      tau = Math.sqrt(qx * qx + qy * qy) / c;
    }
    xa_predEnemy(e, t0 + tau);
    const px = XA.px, py = XA.py;
    if (!isFinite(px) || !isFinite(py)) continue;
    const ang = Math.atan2(py - sy, px - sx);
    const dx = Math.cos(ang), dy = Math.sin(ang);
    const directRange = c * tau - XA.tankHit - 0.5;
    if (directRange <= 0) continue;
    if (xa_wallHit(XA.walls, sx, sy, dx, dy, directRange, XA.wallR)) continue;
    const maxTicks = Math.ceil(tau * XA.rules.hz) + 10;
    const hit = xa_traceShot(sx, sy, ang, startTick, enemies, maxTicks);
    if (!hit) continue;
    const tgt = enemies[hit.idx];
    const score = xa_targetPriority(tgt, me) * 100 / (0.28 + hit.ticks * XA.dt);
    out.push({ang: ang, score: score, ticks: hit.ticks, id: tgt.id, idx: hit.idx});
  }
  xa_addBankCandidates(state, sx, sy, startTick, out);
  out.sort(function (a, b) { return b.score - a.score; });
  return out;
}
function xa_ammoAt(state, j) {
  let a = state.ammo;
  if (a > 0) return a;
  const me = state.me;
  for (let i = 0; i < state.bullets.length; i++) {
    const b = state.bullets[i];
    if (b.owner === me.id && b.age + j - 1 > XA.lifeF) a++;
  }
  return a;
}
function xa_fallbackAim(state, sx, sy, startTick) {
  const enemies = state.enemies, me = state.me;
  if (!enemies.length) return me.gun;
  let best = null, bd = 1e99;
  const t0 = startTick * XA.dt;
  for (let i = 0; i < enemies.length; i++) {
    const e = enemies[i];
    const ex = e.x + e.vx * t0, ey = e.y + e.vy * t0;
    const d = Math.hypot(ex - sx, ey - sy);
    if (d < bd) {
      bd = d;
      best = Math.atan2(ey - e.vy * Math.min(0.45, d / XA.shotSpeed) - sy,
                        ex - e.vx * Math.min(0.45, d / XA.shotSpeed) - sx);
    }
  }
  return best === null ? me.gun : best;
}
function xa_chooseShot(state, plan, ownPath) {
  const me = state.me, fpd = XA.fpd;
  let cd = me.cooldown, jfire = 0;
  for (let t = 1; t <= fpd; t++) {
    cd = Math.max(0, cd - XA.dt);
    if (cd <= 1e-9) { jfire = t; break; }
  }
  if (jfire > 0 && xa_ammoAt(state, jfire) > 0) {
    const sx = ownPath.xs[jfire], sy = ownPath.ys[jfire];
    const cand = xa_shotCandidates(state, sx, sy, jfire);
    cand.sort(function (a, b) { return b.score - a.score; });
    if (cand.length) {
      const reach = jfire * XA.turretStep + 1e-5;
      for (let i = 0; i < cand.length; i++) {
        const c = cand[i];
        const fireHorizon = state.enemies.length <= 2 || XA.rules.reload < 0.4 ? 0.52 : 1.1;
        if (c.ticks * XA.dt > fireHorizon) continue;
        if (Math.abs(xa_wrap(c.ang - me.gun)) > reach) continue;
        if (xa_selfRisk(sx, sy, c.ang, jfire, ownPath, c.ticks)) continue;
        return {aim: c.ang, fire: true, target: c.id};
      }
      return {aim: cand[0].ang, fire: false, target: cand[0].id};
    }
  }
  const px = ownPath.xs[fpd], py = ownPath.ys[fpd];
  const prep = xa_shotCandidates(state, px, py, fpd);
  prep.sort(function (a, b) { return b.score - a.score; });
  if (prep.length) return {aim: prep[0].ang, fire: false, target: prep[0].id};
  return {aim: xa_fallbackAim(state, px, py, fpd), fire: false, target: state.enemies[0].id};
}

function decide(state, api) {
  if (!XA || XA.map !== state.map || XA.rules !== state.rules) xa_init(state);
  const me = state.me;
  if (!me || !me.alive) return {};
  if (!state.enemies || !state.enemies.length) return {move: 0, fire: false, aim: me.gun};
  XA.meId = me.id;
  xa_prepareHazards(state);
  const goal = xa_chooseGoal(state);
  let plan = xa_planMove(state, goal, false);
  if (plan.fallback && XA.hazLoad <= 430) {
    const finePlan = xa_planMove(state, goal, true);
    if (!finePlan.fallback || finePlan.deadTick > (plan.deadTick || 0)) plan = finePlan;
  }
  const ownPath = xa_replayPlan(state, plan);
  let aim = me.gun, fire = false, target = state.enemies[0].id;
  if (!plan.fallback) {
    const shot = xa_chooseShot(state, plan, ownPath);
    aim = shot.aim; fire = shot.fire === true; target = shot.target;
  } else {
    const sx = ownPath.xs[XA.fpd], sy = ownPath.ys[XA.fpd];
    aim = xa_fallbackAim(state, sx, sy, XA.fpd);
  }
  if (!isFinite(aim)) aim = me.gun;
  if (!isFinite(plan.delta)) plan.delta = 0;
  target = Number.isInteger(target) ? target : state.enemies[0].id;
  return {
    heading: xa_wrap(me.dir + plan.delta),
    move: xa_clamp(plan.move, -1, 1),
    aim: xa_wrap(aim),
    fire: fire === true,
    target: target,
    waypoint: {x: goal.x, y: goal.y}
  };
}

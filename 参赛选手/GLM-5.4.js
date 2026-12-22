// 夜枭.js —— AI 坦克竞技场参赛脚本
// 策略: 弹道模拟(含反弹)闪避评估 + 闪避感知预判射击 + 反弹狙击 + 距离控制/寻路 + 混战生存策略
var PI = Math.PI, TAU = PI * 2;
var G = null;
var TMP = { nx: 0, ny: 0 };
var TMP2 = { vx: 0, vy: 0, h: 0 };

// 角度归一化到 [-π, π]; 异常大的输入先取模(避免 while 循环次数过多), NaN 返回 0
function wrapA(a) {
  if (!(a > -1e6 && a < 1e6)) { if (a !== a) return 0; a = a % TAU; }
  while (a > PI) a -= TAU; while (a < -PI) a += TAU;
  return a;
}
function num(v, d) { return (typeof v === 'number' && isFinite(v)) ? v : d; }
function d2(ax, ay, bx, by) { var dx = ax - bx, dy = ay - by; return dx * dx + dy * dy; }
function pool(i, n) { var p = G.pool[i]; if (!p) { p = new Array(n); G.pool[i] = p; } return p; }

// ---------- 初始化(每局一次) ----------
function buildHash(map) {
  var cols = G.cols, rows = G.rows, walls = G.walls, hash = new Array(cols * rows);
  var W = new Float64Array(walls.length * 5), n = 0;
  for (var i = 0; i < walls.length; i++) {
    var w = walls[i];
    if (!w || w.length < 4) continue;
    var dx = w[2] - w[0], dy = w[3] - w[1];
    W[n * 5] = w[0]; W[n * 5 + 1] = w[1]; W[n * 5 + 2] = dx; W[n * 5 + 3] = dy; W[n * 5 + 4] = dx * dx + dy * dy;
    var c0 = ((Math.min(w[0], w[2]) / 100) | 0) - 1, c1 = ((Math.max(w[0], w[2]) / 100) | 0) + 1;
    var r0 = ((Math.min(w[1], w[3]) / 100) | 0) - 1, r1 = ((Math.max(w[1], w[3]) / 100) | 0) + 1;
    if (c0 < 0) c0 = 0; if (r0 < 0) r0 = 0;
    for (var r = r0; r <= r1; r++) {
      if (r >= rows) break;
      for (var c = c0; c <= c1; c++) {
        if (c >= cols) break;
        var k = r * cols + c, l = hash[k];
        if (!l) { l = []; hash[k] = l; }
        l.push(n);
      }
    }
    n++;
  }
  G.W = W; G.nW = n;
  return hash;
}

// 10 单位精度的墙体邻近网格: 未标记的格子内任意点到任意墙中心线距离 > 40
function buildNear(map) {
  var width = num(map.width, G.cols * 100), height = num(map.height, G.rows * 100);
  if (!(width > 0) || !(height > 0) || width > 6000 || height > 6000) { G.near = null; return; }
  var gw = Math.ceil(width / 10) + 2, gh = Math.ceil(height / 10) + 2, near = new Uint8Array(gw * gh);
  var W = G.W;
  for (var i = 0; i < G.nW; i++) {
    var o = i * 5, x1 = W[o], y1 = W[o + 1], x2 = x1 + W[o + 2], y2 = y1 + W[o + 3];
    var gx0 = Math.max(0, ((Math.min(x1, x2) - 40) / 10) | 0), gx1 = Math.min(gw - 1, ((Math.max(x1, x2) + 40) / 10) | 0);
    var gy0 = Math.max(0, ((Math.min(y1, y2) - 40) / 10) | 0), gy1 = Math.min(gh - 1, ((Math.max(y1, y2) + 40) / 10) | 0);
    for (var gy = gy0; gy <= gy1; gy++) for (var gx = gx0; gx <= gx1; gx++) near[gy * gw + gx] = 1;
  }
  G.gw = gw; G.gh = gh; G.near = near;
}

function ensureInit(state) {
  var map = state.map || {}, rules = state.rules || {}, me = state.me;
  if (!map || typeof map !== 'object') map = {};
  var walls = Array.isArray(map.walls) ? map.walls : [];
  var cols = num(map.cols, 0), rows = num(map.rows, 0);
  if (!(cols > 0) || !(rows > 0)) { cols = Math.max(1, Math.round(num(map.width, 100) / 100)); rows = Math.max(1, Math.round(num(map.height, 100) / 100)); }
  var key = num(map.seed, 0) + '|' + cols + '|' + rows + '|' + walls.length + '|' + num(me && me.id, 0);
  if (!G || G.key !== key || state.time + 0.05 < G.lastTime) {
    G = {
      key: key, map: map, walls: walls, cols: cols, rows: rows,
      halfWall: num(rules.wall, 6) / 2, shellR: num(rules.shell, 5), radius: num(rules.radius, 18),
      speed: num(rules.speed, 112), turn: num(rules.turn, 3.8), turret: num(rules.turret, 6.5),
      shotSpeed: num(rules.shotSpeed, 525), reload: num(rules.reload, 0.6), maxShots: num(rules.maxShots, 4),
      bounces: num(rules.bounces, 2), life: num(rules.lifetime, 6), hz: num(rules.hz, 60),
      lastTime: -1, lastCmd: null, target: -1, goalT: -1e9, mode: 'hold', anchor: null, goal: null,
      bankT: -1e9, bankA: null, pool: [], lastPos: null, jukeT: 0, jukeSign: 1, shootT: -1e9, cachedAim: null, cachedTarget: -1,
      tau: 0.09, prevV: null, prevT: -1, prevDir: 0, tauN: 0, eg: {}, t0: -1
    };
    G.hash = buildHash(map);
    buildNear(map);
    G.fpf = Math.max(1, Math.round(G.hz * 0.05));
  }
  G.lastTime = state.time;
}

// ---------- 几何: 墙体(胶囊)距离, 直线通行, 弹道模拟, 坦克运动模拟 ----------
function wallClear(x, y, r) {
  var gx = (x * 0.1) | 0, gy = (y * 0.1) | 0;
  if (G.near && gx >= 0 && gy >= 0 && gx < G.gw && gy < G.gh && !G.near[gy * G.gw + gx]) return 20;
  var c = (x * 0.01) | 0, rr = (y * 0.01) | 0;
  var list = (c >= 0 && rr >= 0 && c < G.cols && rr < G.rows) ? G.hash[rr * G.cols + c] : null;
  if (!list) return 1e9;
  var W = G.W, R = r + G.halfWall, best = 1e9;
  for (var i = 0; i < list.length; i++) {
    var o = list[i] * 5, dx = W[o + 2], dy = W[o + 3], L2 = W[o + 4];
    var t = L2 > 0 ? ((x - W[o]) * dx + (y - W[o + 1]) * dy) / L2 : 0;
    if (t < 0) t = 0; else if (t > 1) t = 1;
    var ex = x - W[o] - dx * t, ey = y - W[o + 1] - dy * t, dd = ex * ex + ey * ey;
    var lim = best + R; if (dd > lim * lim) continue;
    var d = Math.sqrt(dd), cl = d - R;
    if (cl < best) { best = cl; if (d > 1e-6) { TMP.nx = ex / d; TMP.ny = ey / d; } }
  }
  return best;
}

function lineClear(x1, y1, x2, y2, r) {
  var dx = x2 - x1, dy = y2 - y1, L = Math.sqrt(dx * dx + dy * dy);
  if (!(L < 1e6)) return false;
  var step = r < 10 ? 10 : 16, n = Math.ceil(L / step); if (n < 1) n = 1; if (n > 160) n = 160;
  for (var i = 1; i < n; i++) {
    var t = i / n;
    if (wallClear(x1 + dx * t, y1 + dy * t, r) < 0) return false;
  }
  return true;
}

// 模拟炮弹 frames 帧; 位置写入 out; 返回实际帧数(撞墙耗尽反弹则提前终止); 首次反弹帧写入 TMP.bf(无反弹为 -1)
function simBullet(x, y, vx, vy, b0, maxB, frames, out) {
  var dt = 1 / G.hz, n = 0, b = b0;
  TMP.bf = -1;
  for (var s = 0; s < frames; s++) {
    x += vx * dt; y += vy * dt;
    for (var it = 0; it < 2; it++) {
      var cl = wallClear(x, y, G.shellR);
      if (cl < 0) {
        if (b >= maxB) return n;
        x += TMP.nx * (-cl + 0.01); y += TMP.ny * (-cl + 0.01);
        var dot = vx * TMP.nx + vy * TMP.ny;
        if (dot < 0) { vx -= 2 * dot * TMP.nx; vy -= 2 * dot * TMP.ny; b++; if (TMP.bf < 0) TMP.bf = s; }
      } else break;
    }
    out[2 * n] = x; out[2 * n + 1] = y; n++;
  }
  return n;
}

// 模拟坦克按 (heading, move) 运动 steps 步(每步0.05秒, 每 wstep 步查一次墙); 返回撞墙量; 终速写入 TMP2
function simTank(x, y, dir, vx, vy, heading, move, steps, out, wstep) {
  var h = dir, dt = 0.05, mx = G.turn * dt, k = Math.min(1, dt / G.tau), viol = 0, sp = move * G.speed, rad = G.radius;
  for (var s = 0; s < steps; s++) {
    var d = wrapA(heading - h);
    h += Math.abs(d) < mx ? d : (d > 0 ? mx : -mx);
    vx += (Math.cos(h) * sp - vx) * k; vy += (Math.sin(h) * sp - vy) * k;
    x += vx * dt; y += vy * dt;
    if (s % wstep === 0) {
      var cl = wallClear(x, y, rad);
      if (cl < 0) {
        x += TMP.nx * (-cl); y += TMP.ny * (-cl); viol -= cl;
        var dot = vx * TMP.nx + vy * TMP.ny;
        if (dot < 0) { vx -= dot * TMP.nx; vy -= dot * TMP.ny; }
      }
    }
    out[2 * s] = x; out[2 * s + 1] = y;
  }
  TMP2.vx = vx; TMP2.vy = vy; TMP2.h = h;
  return viol;
}

// ---------- 威胁弹道: 真实炮弹 + 对手即将开火的虚拟炮弹 ----------
function buildThreats(state, losArr) {
  var me = state.me, bullets = state.bullets || [], enemies = state.enemies;
  var frames = Math.min(60, Math.round(1.0 * G.hz)), list = [], pi = 0;
  var reach = G.shotSpeed * 1.0 + 100, r2 = reach * reach, v = G.shotSpeed;
  for (var i = 0; i < bullets.length && pi < 12; i++) {
    var b = bullets[i];
    if (d2(me.x, me.y, b.x, b.y) > r2) continue;
    var own = (b.owner === me.id), p = pool(pi, 200); pi++;
    var remain = G.life * G.hz - num(b.age, 0);
    var st = Math.min(frames, Math.max(0, remain | 0));
    var n = st > 0 ? simBullet(b.x, b.y, b.vx, b.vy, num(b.bounces, 0), G.bounces + 1, st, p) : 0;
    if (n <= 0) continue;
    var rel = false, s0 = 0;
    // 自己射出且尚未反弹的炮弹只会远离自己(弹速远高于车速), 不构成威胁; 弹道出现反弹之后才需要规避
    if (own && !(num(b.bounces, 0) > 0)) { s0 = TMP.bf + 1; if (s0 <= 0) continue; }
    for (var s = s0; s < n; s++) {
      var dd = Math.sqrt(d2(p[2 * s], p[2 * s + 1], me.x, me.y)) - 23;
      if (dd < G.speed * s / G.hz + 40) { rel = true; break; }
    }
    if (!rel) continue;
    list.push({ p: p, n: n, virt: 0 });
  }
  var cnt = {};
  for (var q = 0; q < bullets.length; q++) { var o = bullets[q].owner; cnt[o] = (cnt[o] || 0) + 1; }
  for (var j = 0; j < enemies.length && pi < 16; j++) {
    var e = enemies[j];
    var de2 = d2(me.x, me.y, e.x, e.y);
    if (de2 > 750 * 750 || de2 < 1 || (cnt[e.id] || 0) >= G.maxShots || !losArr[j]) continue;
    var d = Math.sqrt(de2), tf = d / v, eg = num(e.gun, 0);
    // 规则: fire 为"按当前炮管方向立即开炮". 对手的瞄准习惯未知, 分别检验 预判(提前量) 与 直瞄(当前位置) 两种弹道,
    // 以及炮管此刻实际指向; 只有炮管已大致对准的才视为迫近威胁.
    // 注意不要提前太早规避: 预判射击按开火瞬间的速度计算提前量, 过早变向反而让对手读到新速度; 变向应发生在开火前后
    var la = Math.atan2(me.y + num(me.vy, 0) * tf - e.y, me.x + num(me.vx, 0) * tf - e.x);
    var da = Math.atan2(me.y - e.y, me.x - e.x);
    var nearL = Math.abs(wrapA(eg - la)) < 0.3, nearD = Math.abs(wrapA(eg - da)) < 0.3;
    if (!nearL && !nearD) continue;
    var seq = [];
    if (nearL) seq.push(la);
    if (nearD && (!nearL || Math.abs(wrapA(la - da)) > 0.05)) seq.push(da);
    var distinct = true;
    for (var q2 = 0; q2 < seq.length; q2++) if (Math.abs(wrapA(eg - seq[q2])) <= 0.06) { distinct = false; break; }
    if (distinct) seq.push(eg);
    for (var q3 = 0; q3 < seq.length && pi < 16; q3++) {
      var aa = seq[q3];
      var p2 = pool(pi, 200); pi++;
      var n2 = simBullet(e.x, e.y, Math.cos(aa) * v, Math.sin(aa) * v, 0, G.bounces + 1, frames, p2);
      if (n2 > 0) list.push({ p: p2, n: n2, virt: 1 });
    }
  }
  return list;
}

// ---------- 目标选择 ----------
function pickTarget(state, enemies, me, losArr) {
  var best = null, bs = -1e9, cnt = {};
  var bullets = state.bullets || [], gph = G.map.graph;
  for (var q = 0; q < bullets.length; q++) { var o = bullets[q].owner; cnt[o] = (cnt[o] || 0) + 1; }
  for (var i = 0; i < enemies.length; i++) {
    var e = enemies[i], d = Math.sqrt(d2(me.x, me.y, e.x, e.y)), los = losArr[i];
    var sp = Math.sqrt(num(e.vx, 0) * num(e.vx, 0) + num(e.vy, 0) * num(e.vy, 0));
    var sc = -d * 0.06 - sp * 0.15;
    if (los) sc += 40;
    if ((cnt[e.id] || 0) >= G.maxShots) sc += 12;
    if (los) {
      if (d < 300) {
        // 近处: 优先打击即将向我开火的对手(炮管已对准, 或正转向对准且 0.35 秒内到位) —— 近距离对决中先命中者胜
        var eg = num(e.gun, 0), gm = Math.abs(wrapA(eg - Math.atan2(me.y - e.y, me.x - e.x))), pg = G.eg[e.id], om = 0;
        if (pg && G.lastTime - pg.t > 0.03 && G.lastTime - pg.t < 0.25) om = wrapA(eg - pg.a) / (G.lastTime - pg.t);
        var tA = (om !== 0 && om * wrapA(Math.atan2(me.y - e.y, me.x - e.x) - eg) > 0) ? gm / Math.abs(om) : (gm < 0.3 ? 0 : 99);
        sc += tA < 0.35 ? 6 + 14 * (1 - tA / 0.35) : 4;
      } else sc += (Math.abs(wrapA(num(e.gun, 0) - Math.atan2(me.y - e.y, me.x - e.x))) < 0.35 ? 0 : 6);
    }
    if (gph) { var ge = gph[((e.y / 100) | 0) * G.cols + ((e.x / 100) | 0)]; if (ge && ge.length <= 1) sc += 15; }
    if (e.id === G.target) sc += 8;
    // 开局阶段: 近距离对决中先命中者胜, 兼顾"炮管能最快对准的对手"
    if (G.t0 >= 0 && G.lastTime - G.t0 < 1.5 && d < 250) sc += Math.max(0, 1 - Math.abs(wrapA(num(me.gun, 0) - Math.atan2(e.y - me.y, e.x - me.x)))) * 15;
    if (sc > bs) { bs = sc; best = e; }
  }
  return best;
}

function pathWaypoint(api, me, dst) {
  var pts = null;
  try { pts = api.path(me, dst); } catch (x) { pts = null; }
  if (!pts || !pts.length) return null;
  var wp = pts[0];
  for (var i = 1; i < pts.length && i < 8; i++) {
    if (lineClear(me.x, me.y, pts[i].x, pts[i].y, G.radius + 10)) wp = pts[i]; else break;
  }
  return wp;
}

// ---------- 位置目标: 保持理想距离 / 后撤 / 接近 ----------
function holdAnchor(state, api, e, ideal, others) {
  var me = state.me, gph = G.map.graph, cc = (me.x / 100) | 0, cr = (me.y / 100) | 0;
  G.mode = 'hold'; G.goal = null;
  var cands = [], best = -1e9;
  var nearWall = wallClear(me.x, me.y, G.radius) < 18;
  for (var dr = -2; dr <= 2; dr++) for (var dc = -2; dc <= 2; dc++) {
    var r = cr + dr, c = cc + dc;
    if (r < 0 || c < 0 || r >= G.rows || c >= G.cols) continue;
    var g = gph ? gph[r * G.cols + c] : null, open = g ? g.length : 4;
    if (open === 0) continue;
    var cx = c * 100 + 50, cy = r * 100 + 50;
    var sc = open * 4 - Math.abs(Math.sqrt(d2(cx, cy, e.x, e.y)) - ideal) * 0.04 - Math.sqrt(d2(cx, cy, me.x, me.y)) * 0.08;
    if (!lineClear(cx, cy, e.x, e.y, G.shellR)) sc -= 25;
    if (r === cr && c === cc) sc += 6;
    cands.push({ x: cx, y: cy, s: sc, open: open, cur: (r === cr && c === cc) });
  }
  cands.sort(function (a, b) { return b.s - a.s; });
  for (var i = 0; i < cands.length && i < 6; i++) {
    var cd = cands[i];
    for (var k = 0; k < others.length; k++) {
      var o = others[k], od = Math.sqrt(d2(cd.x, cd.y, o.x, o.y));
      // 被其他对手看到的位置要避开: 混战中同时暴露给多人, 承受的火力成倍增加
      if (od < 650 && lineClear(cd.x, cd.y, o.x, o.y, G.shellR)) cd.s -= 18 * (1 - od / 650);
    }
    if (cd.s > best) { best = cd.s; G.anchor = cd; }
  }
  if (!G.anchor) G.anchor = { x: me.x, y: me.y, open: 4, cur: true };
  if (G.anchor.cur && !nearWall && G.anchor.open >= 3) { G.anchor = { x: me.x, y: me.y }; }
  else { G.anchor = { x: G.anchor.x, y: G.anchor.y }; }
}

function computeGoal(state, api, e, los, d, ideal, now) {
  var me = state.me, enemies = state.enemies;
  if (now - G.goalT < 0.4 && G.target === e.id && (G.goal || G.anchor)) return;
  G.goalT = now; G.target = e.id;
  var gph = G.map.graph, cc = (me.x / 100) | 0, cr = (me.y / 100) | 0;
  var others = [];
  for (var i = 0; i < enemies.length; i++) if (enemies[i].id !== e.id) others.push(enemies[i]);
  if (los && Math.abs(d - ideal) > 60) {
    // 接近或后撤到理想距离点
    var k = ideal / d, gx = e.x + (me.x - e.x) * k, gy = e.y + (me.y - e.y) * k;
    var goal = null;
    if (d > ideal) {
      if (wallClear(gx, gy, G.radius) > 5 && lineClear(me.x, me.y, gx, gy, G.radius)) goal = { x: gx, y: gy };
    } else {
      // 距离过近: 不要沿连线直线后退(那会一直停在对手的弹道上), 改为斜向拉开 —— 目标点在对手周围理想距离的圆上,
      // 偏离视线约 46°, 侧向选更贴近当前车身朝向的一侧(少转向). 车身因此与视线保持斜交, 油门进退仍是有效的横向闪避
      var pa = Math.atan2(me.y - e.y, me.x - e.x), side = Math.sin(num(me.dir, 0) - pa) >= 0 ? 1 : -1;
      for (var s0 = 0; s0 < 2 && !goal; s0++, side = -side) {
        gx = e.x + Math.cos(pa + 0.8 * side) * ideal; gy = e.y + Math.sin(pa + 0.8 * side) * ideal;
        if (wallClear(gx, gy, G.radius) > 5 && lineClear(me.x, me.y, gx, gy, G.radius)) goal = { x: gx, y: gy };
      }
      if (!goal) {
        var pa2 = pa + PI / 2;
        for (var sgn = -1; sgn <= 1 && !goal; sgn += 2) {
          var sx = me.x + Math.cos(pa2) * 160 * sgn, sy = me.y + Math.sin(pa2) * 160 * sgn;
          if (wallClear(sx, sy, G.radius) > 5 && lineClear(me.x, me.y, sx, sy, G.radius)) goal = { x: sx, y: sy };
        }
      }
    }
    if (goal) { G.mode = 'approach'; G.goal = goal; G.anchor = null; return; }
    holdAnchor(state, api, e, ideal, others);
    return;
  }
  if (los) { holdAnchor(state, api, e, ideal, others); return; }
  // 无射界: 找附近有射界的格子, 否则沿路径接近
  G.mode = 'approach'; G.anchor = null; G.goal = null;
  var b2 = -1e9, gx2 = null, gy2 = 0;
  for (var dr2 = -3; dr2 <= 3; dr2++) for (var dc2 = -3; dc2 <= 3; dc2++) {
    var r2 = cr + dr2, c2 = cc + dc2;
    if (r2 < 0 || c2 < 0 || r2 >= G.rows || c2 >= G.cols) continue;
    var g2 = gph ? gph[r2 * G.cols + c2] : null;
    if (g2 && g2.length === 0) continue;
    var px = c2 * 100 + 50, py = r2 * 100 + 50;
    var de = Math.sqrt(d2(px, py, e.x, e.y)) - ideal;
    if (de < -80 || de > 150) continue;
    if (!lineClear(px, py, e.x, e.y, G.shellR)) continue;
    var s2 = -Math.abs(de) * 0.04 - Math.sqrt(d2(px, py, me.x, me.y)) * 0.1;
    if (s2 > b2) { b2 = s2; gx2 = px; gy2 = py; }
  }
  if (gx2 !== null) G.goal = { x: gx2, y: gy2 };
}

// ---------- 移动决策 ----------
function chooseMove(state, api, threats, e, now, strafeAng) {
  var me = state.me, rnd = api.random || Math.random;
  var P = pool(16, 80), cands = [];
  var angT = Math.atan2(e.y - me.y, e.x - me.x);
  for (var i = 0; i < 8; i++) { var a = i * TAU / 8; cands.push(a, 1); cands.push(a, -1); }
  var pp = angT + PI / 2;
  cands.push(pp, 1, pp, -1, pp + PI, 1, pp + PI, -1);
  var goal = G.mode === 'approach' ? G.goal : null;
  if (G.mode === 'approach' && !goal) goal = pathWaypoint(api, me, e);
  if (goal) { var ag = Math.atan2(goal.y - me.y, goal.x - me.x); cands.push(ag, 1, ag, -1); }
  var md = num(me.dir, 0), mvx = num(me.vx, 0), mvy = num(me.vy, 0);
  cands.push(md, 1, md, -1, md, 0);
  if (now > G.jukeT) { G.jukeT = now + (0.3 + rnd() * 0.5) * Math.max(1, Math.min(2, G.tau / 0.09)); G.jukeSign = -G.jukeSign; }
  var js = G.jukeSign, steps = 20, fpf = G.fpf, best = -1e9, bh = md, bm = 0, nT = threats.length;
  var dNow = goal ? Math.sqrt(d2(me.x, me.y, goal.x, goal.y)) : 0;
  var anchor = G.anchor, hold = (G.mode === 'hold' && anchor);
  for (var c = 0; c < cands.length; c += 2) {
    var h = cands[c], m = cands[c + 1];
    var viol = simTank(me.x, me.y, md, mvx, mvy, h, m, steps, P, 2);
    var minR2 = 1e18, minV2 = 1e18, t, th, f, q, dd;
    for (t = 0; t < nT; t++) {
      th = threats[t]; var tp = th.p, tn = th.n, mc = 1e18;
      for (var s = 0; s < steps; s++) {
        var px = P[2 * s], py = P[2 * s + 1];
        f = (s + 1) * fpf; if (f >= tn) f = tn - 1;
        q = f - fpf; if (q < 0) q = 0;
        dd = d2(px, py, tp[2 * f], tp[2 * f + 1]); if (dd < mc) mc = dd;
        dd = d2(px, py, tp[2 * q], tp[2 * q + 1]); if (dd < mc) mc = dd;
      }
      if (th.virt) { if (mc < minV2) minV2 = mc; } else if (mc < minR2) minR2 = mc;
    }
    var sc = 0, cl;
    if (minR2 < 1e17) { cl = Math.sqrt(minR2) - 23; if (cl < 15) sc -= (15 - cl) * 40; sc += Math.min(cl, 50) * 0.1; }
    if (minV2 < 1e17) { cl = Math.sqrt(minV2) - 16; if (cl < 15) sc -= (15 - cl) * 12; }
    sc -= viol * 3;
    var ex = P[2 * (steps - 1)], ey = P[2 * (steps - 1) + 1];
    var wl = wallClear(ex, ey, G.radius); if (wl < 15) sc -= (15 - wl) * 1.2;
    if (hold) {
      sc -= Math.max(0, Math.sqrt(d2(ex, ey, anchor.x, anchor.y)) - 60) * 0.3;
    } else if (goal) {
      sc += (dNow - Math.sqrt(d2(ex, ey, goal.x, goal.y))) * 0.25;
    }
    // 持续移动: 静止的坦克没有提前量误差, 是最容易被命中的目标
    var spd = Math.min(G.speed, Math.sqrt(TMP2.vx * TMP2.vx + TMP2.vy * TMP2.vy));
    sc += spd * 0.2;
    // 侧移轴: 车身垂直于主要威胁的视线时, 油门进退就是有效的横向闪避(瞬时生效), 不必依赖缓慢的车身转向;
    // 车身与视线平行时(进退都沿着弹道)反而最危险
    if (strafeAng !== null) {
      var sh2 = Math.sin(TMP2.h - strafeAng), ch2 = Math.cos(TMP2.h - strafeAng);
      sc += (Math.abs(sh2) - 0.5 * Math.abs(ch2)) * 14;
    }
    // 随机换向: 不规律的进退让预判射击的对手算不准提前量 (实测: 换向更频繁虽然平均速度略低, 但胜率更高)
    if (m === js) sc += 6;
    // 转向代价: 车身转 90° 约需 0.41 秒, 转向途中既难以闪避也无法预测自己的位置, 没有明确危险时保持当前朝向
    sc -= Math.abs(wrapA(h - md)) * 12;
    var lc = G.lastCmd;
    if (lc && Math.abs(wrapA(h - lc.h)) < 0.35 && m === lc.m) sc += 6;
    sc += (rnd() - 0.5) * 6;
    if (sc > best) { best = sc; bh = h; bm = m; }
  }
  return { h: wrapA(bh), m: bm, P: P };
}

// 本弹是否会回到自己附近(自伤风险). 引擎未规定炮弹出生点, 按"车心"与"炮口"两种假设各模拟一遍;
// 从炮弹首次反弹那一帧起逐帧检查(贴墙开火时炮弹 1~2 帧内就会弹回, 不能按固定帧数跳过), 安全半径 48
function selfRisk(gun, P) {
  var me = G.me, v = G.shotSpeed, cx = Math.cos(gun), cy = Math.sin(gun), lim2 = 48 * 48;
  for (var k = 0; k < 2; k++) {
    var off = k === 0 ? 0 : G.radius + G.shellR + 2;
    var BP = pool(19, 200);
    var n = simBullet(me.x + cx * off, me.y + cy * off, cx * v, cy * v, 0, G.bounces + 1, 60, BP);
    for (var f = TMP.bf; f >= 0 && f < n; f++) {
      var si = (((f + 1) / G.fpf) | 0) - 1; if (si > 19) break; if (si < 0) si = 0;
      if (d2(BP[2 * f], BP[2 * f + 1], P[2 * si], P[2 * si + 1]) < lim2) return true;
    }
  }
  return false;
}

// ---------- 射击决策 ----------
function shoot(state, e, los, aggr, mv) {
  var me = state.me, now = G.lastTime;
  var mx = me.x, my = me.y, ex = num(e.x, 0), ey = num(e.y, 0);
  var d = Math.sqrt(d2(mx, my, ex, ey));
  var gun = num(me.gun, 0), bestA = gun, gunR = 1;
  var evx = num(e.vx, 0), evy = num(e.vy, 0), sp = Math.sqrt(evx * evx + evy * evy);
  var ammo = (typeof state.ammo === 'number') ? state.ammo : G.maxShots;
  var canFire = ammo > 0 && num(me.cooldown, 0) <= 0.05;
  var tf = d / G.shotSpeed, v = G.shotSpeed;
  // 冷却/无弹期间隔帧评估, 复用上次瞄准角
  if (!canFire && now - G.shootT < 0.15 && G.cachedAim !== null && G.cachedTarget === e.id) return { aim: G.cachedAim, fire: false };
  G.shootT = now; G.cachedTarget = e.id;
  if (los) {
    var frames = Math.min(66, Math.round((tf + 0.15) * G.hz) + 4), fpf = G.fpf, steps = Math.ceil(frames / fpf) + 1;
    // 对手闪避样本: 按其当前朝向的可行机动(近距离用 7 种, 远距离用 3 种).
    // "保持当前运动"的权重随其速度增大(惯性: 全速行驶的坦克下一刻大概率继续前进, 改变速度需要时间),
    // 否则对直线冲过来的对手会算出过高的闪避率而迟迟不开火
    var ed = num(e.dir, 0), sgn = (evx * Math.cos(ed) + evy * Math.sin(ed)) >= 0 ? 1 : -1;
    var opts = d > 350 ? [ed, sgn, ed, 0, ed, -sgn] : [ed, sgn, ed, 0, ed, -sgn, ed + PI / 2, 1, ed - PI / 2, 1, ed + PI / 2, -1, ed - PI / 2, -1];
    var WC = 1 + 1.5 * Math.min(1, sp / G.speed), W = d > 350 ? [WC, 1, 1] : [WC, 1, 1, 1, 1, 1, 1];
    var Q = pool(20, 2 * steps + 2), S = [];
    for (var j = 0; j < opts.length; j += 2) {
      var viol = simTank(ex, ey, ed, evx, evy, opts[j], opts[j + 1], steps, Q, 2);
      var arr = new Array(2 * frames);
      for (var f = 0; f < frames; f++) {
        var u = (f + 1) / fpf, i0 = u | 0, fr = u - i0;
        if (i0 >= steps) { i0 = steps - 1; fr = 1; }
        var ax = i0 === 0 ? ex : Q[2 * (i0 - 1)], ay = i0 === 0 ? ey : Q[2 * (i0 - 1) + 1];
        arr[2 * f] = ax + (Q[2 * i0] - ax) * fr; arr[2 * f + 1] = ay + (Q[2 * i0 + 1] - ay) * fr;
      }
      S.push({ p: arr, ok: viol < 6 });
    }
    var cands = [Math.atan2(ey - my, ex - mx), 0, 0, gun], bestR = 1e9;
    cands[1] = Math.atan2(ey + evy * tf * 0.5 - my, ex + evx * tf * 0.5 - mx);
    cands[2] = Math.atan2(ey + evy * tf - my, ex + evx * tf - mx);
    var BP = pool(17, 200);
    for (var c = 0; c < cands.length; c++) {
      var a = cands[c], isGun = (c === 3);
      var n = simBullet(mx, my, Math.cos(a) * v, Math.sin(a) * v, 0, G.bounces, frames, BP);
      if (n < frames * 0.7) { if (isGun) gunR = 1; continue; }
      var hits = 0, feas = 0;
      for (var j2 = 0; j2 < S.length; j2++) {
        if (!S[j2].ok) continue;
        feas += W[j2];
        var sp2 = S[j2].p, hit = false;
        for (var f2 = 0; f2 < n; f2++) {
          var bx = BP[2 * f2] - sp2[2 * f2], by = BP[2 * f2 + 1] - sp2[2 * f2 + 1];
          if (bx * bx + by * by < 529) { hit = true; break; }
        }
        if (hit) hits += W[j2];
      }
      if (feas === 0) feas = 1;
      var ratio = 1 - hits / feas;
      if (isGun) gunR = ratio;
      var da = Math.abs(wrapA(a - gun));
      if (ratio < bestR || (ratio === bestR && da < Math.abs(wrapA(bestA - gun)))) { bestR = ratio; bestA = a; }
    }
    // 开火门槛(允许的对手理论闪避率)按距离分级: 250 以内炮弹 0.3~0.5 秒即到, 对手来不及反应, 以尽早命中为主;
    // 对手静止或缓慢时(远距离)放宽; 远距离以压制为主
    var toMe = Math.atan2(my - ey, mx - ex);
    // 对手炮管即将对准我(一个决策周期的转角以内)时视为紧急, 不必等更好的瞄准
    var urgent = Math.abs(wrapA(num(e.gun, 0) - toMe)) < 0.5;
    var allowed = d < 250 ? 0.42 : d < 400 ? 0.35 : 0.22;
    if (sp < 15 && d >= 250) allowed += 0.15;
    if (urgent && d < 250) allowed = Math.max(allowed, 0.5);
    if (aggr) allowed = d < 150 ? 0.3 : 0.6;
    // 当前炮管方向足够好, 或已接近本次最优方案(慢速弹时理论闪避率整体偏高, 不能用绝对阈值卡死)
    if (canFire && (gunR <= allowed || (gunR <= bestR + 0.08 && gunR <= 0.75)) && !selfRisk(gun, mv.P)) { G.cachedAim = gun; return { aim: gun, fire: true }; }
  } else {
    // 反弹狙击: 扫描角度, 弹道需经过目标预测位置
    if (now - G.bankT > 0.4) {
      G.bankT = now;
      var frames2 = Math.min(60, Math.round(0.95 * G.hz)), BP2 = pool(18, 200), best = null;
      for (var i = 0; i < 24; i++) {
        var a2 = i * TAU / 24;
        var n2 = simBullet(mx, my, Math.cos(a2) * v, Math.sin(a2) * v, 0, G.bounces, frames2, BP2);
        for (var f3 = 0; f3 < n2; f3++) {
          var tt = (f3 + 1) / G.hz;
          var dx3 = BP2[2 * f3] - ex - evx * tt, dy3 = BP2[2 * f3 + 1] - ey - evy * tt;
          if (dx3 * dx3 + dy3 * dy3 < 400) { if (!best || f3 < best.f) best = { a: a2, f: f3 }; break; }
        }
      }
      if (best && (sp < 70 || aggr)) {
        var fine = best.a, fineD = 1e9;
        for (var s3 = -8; s3 <= 8; s3 += 2) {
          var a3 = best.a + s3 * PI / 180;
          var n3 = simBullet(mx, my, Math.cos(a3) * v, Math.sin(a3) * v, 0, G.bounces, frames2, BP2);
          var md = 1e9;
          for (var f4 = 0; f4 < n3; f4++) {
            var tt2 = (f4 + 1) / G.hz;
            var dd = d2(BP2[2 * f4], BP2[2 * f4 + 1], ex + evx * tt2, ey + evy * tt2);
            if (dd < md) md = dd;
          }
          if (md < fineD) { fineD = md; fine = a3; }
        }
        G.bankA = fine;
      } else G.bankA = null;
    }
    if (G.bankA !== null) {
      bestA = G.bankA;
      if (canFire && Math.abs(wrapA(gun - G.bankA)) < 0.04 && !selfRisk(gun, mv.P)) { G.cachedAim = gun; return { aim: gun, fire: true }; }
    } else bestA = Math.atan2(ey + evy * tf - my, ex + evx * tf - mx);
  }
  G.cachedAim = wrapA(bestA);
  return { aim: G.cachedAim, fire: false };
}

// ---------- 主决策 ----------
function think(state, api) {
  var me = state.me, enemies = state.enemies || [];
  ensureInit(state);
  G.me = me;
  var now = state.time;
  if (G.t0 < 0) G.t0 = now;
  if (!enemies.length) return {};
  // 自适应估计引擎的速度响应时间常数(用于运动预测): 用上一帧指令、上帧速度与本帧速度反推
  var lc0 = G.lastCmd, pv = G.prevV, tau = -1;
  if (lc0 && pv && now > G.prevT + 0.03 && now < G.prevT + 0.25 && wallClear(me.x, me.y, G.radius) > 10
      && Math.abs(wrapA(lc0.h - num(me.dir, 0))) < 0.1 && Math.abs(wrapA(num(me.dir, 0) - G.prevDir)) < 0.05 && G.tauN < 24) {
    var sp0 = Math.sqrt(pv.x * pv.x + pv.y * pv.y), sp1 = Math.sqrt(num(me.vx, 0) * num(me.vx, 0) + num(me.vy, 0) * num(me.vy, 0)), kk = -1;
    if (lc0.m !== 0 && sp0 < 15) {
      // 从静止起步: v_now = v_target * (1 - exp(-dt/tau))
      kk = (num(me.vx, 0) * Math.cos(lc0.h) + num(me.vy, 0) * Math.sin(lc0.h)) * lc0.m / G.speed;
    } else if (lc0.m === 0 && sp0 > 90) {
      // 全速停车: v_now = v_prev * exp(-dt/tau)
      kk = 1 - sp1 / sp0;
    } else if (lc0.m !== 0 && sp0 > 90) {
      // 全速反向: 沿车身方向分量 v1 = v0 + (vt - v0) * (1 - exp(-dt/tau))
      var ch = Math.cos(lc0.h), sh = Math.sin(lc0.h), v0 = pv.x * ch + pv.y * sh, v1 = num(me.vx, 0) * ch + num(me.vy, 0) * sh, vt = lc0.m * G.speed;
      if (Math.abs(Math.abs(v0) - sp0) < 10 && (vt > 0) !== (v0 > 0)) kk = (v1 - v0) / (vt - v0);
    }
    if (kk > 0.05 && kk < 0.995) tau = -(now - G.prevT) / Math.log(1 - kk);
    if (tau > 0) { if (tau < 0.02) tau = 0.02; if (tau > 0.4) tau = 0.4; G.tau = G.tau * 0.6 + tau * 0.4; G.tauN++; }
  }
  G.prevV = { x: num(me.vx, 0), y: num(me.vy, 0) }; G.prevT = now; G.prevDir = num(me.dir, 0);
  // 激进度: 仅剩一个对手, 或时间将尽且仍有多个对手存活(时间耗尽时多人存活只是并列, 必须主动求战)
  var rem = (typeof state.remaining === 'number' && isFinite(state.remaining)) ? state.remaining : 60;
  var aggr = enemies.length === 1 ? 1 : (rem < 25 ? 1 : enemies.length === 2 ? 0.5 : 0);
  var losArr = new Array(enemies.length);
  for (var i = 0; i < enemies.length; i++) losArr[i] = lineClear(me.x, me.y, num(enemies[i].x, 0), num(enemies[i].y, 0), G.shellR);
  var e = pickTarget(state, enemies, me, losArr);
  if (!e) return {};
  var ei = 0; for (i = 0; i < enemies.length; i++) if (enemies[i].id === e.id) ei = i;
  var d = Math.sqrt(d2(me.x, me.y, e.x, e.y));
  if (d < 1) return { move: 0, aim: num(me.gun, 0) };
  // 理想交战距离随弹速调整: 弹越快越难闪避, 需要保持更远距离
  var ideal = (aggr >= 1 ? 230 : aggr > 0 ? 270 : 310) * Math.max(0.75, Math.min(1.5, Math.pow(G.shotSpeed / 525, 0.8)));
  if (G.tauN > 4) ideal *= Math.min(1.3, Math.pow(G.tau / 0.09, 0.25));
  computeGoal(state, api, e, losArr[ei], d, ideal, now);
  // 卡死检测
  if (!G.lastPos) G.lastPos = { x: me.x, y: me.y, t: now };
  if (now - G.lastPos.t > 1.2) {
    if (G.mode === 'approach' && d2(me.x, me.y, G.lastPos.x, G.lastPos.y) < 400) {
      var gph = G.map.graph, cc = (me.x / 100) | 0, cr = (me.y / 100) | 0, alt = null;
      if (gph) {
        var nb = gph[cr * G.cols + cc];
        if (nb && nb.length) { var c3 = nb[((api.random ? api.random() : Math.random()) * nb.length) | 0]; alt = { x: (c3 % G.cols) * 100 + 50, y: ((c3 / G.cols) | 0) * 100 + 50 }; }
      }
      G.goal = alt || G.goal; G.goalT = now - 1; G.anchor = null;
    }
    G.lastPos = { x: me.x, y: me.y, t: now };
  }
  var threats = buildThreats(state, losArr);
  // 记录各对手此刻的炮管角度, 供下次决策估计其炮塔转向速度
  for (i = 0; i < enemies.length; i++) G.eg[enemies[i].id] = { a: num(enemies[i].gun, 0), t: now };
  // 侧移轴参考方向: 距离最近且有视线的对手(它最可能向我开火); 优先选炮管已大致指向我的.
  // 距离很近、炮管已对着我、只是暂时被墙挡住的对手同样计入(它一旦绕出墙角就能立刻开火, 必须提前做好准备); 都没有时不启用
  var strafeAng = null, sd = 1e18;
  for (i = 0; i < enemies.length; i++) {
    var en = enemies[i], edd = d2(me.x, me.y, num(en.x, 0), num(en.y, 0));
    var eg2 = num(en.gun, 0), toMe = Math.atan2(me.y - num(en.y, 0), me.x - num(en.x, 0));
    var onMe = Math.abs(wrapA(eg2 - toMe)) < 0.6;
    if (!losArr[i] && !(edd < 250 * 250 && onMe)) continue;
    if (onMe) edd *= 0.5;
    if (edd < sd) { sd = edd; strafeAng = toMe; }
  }
  var mv = chooseMove(state, api, threats, e, now, strafeAng);
  var sh = shoot(state, e, losArr[ei], aggr, mv);
  G.lastCmd = { h: mv.h, m: mv.m };
  var act = { heading: mv.h, move: mv.m, aim: sh.aim, fire: !!sh.fire, target: e.id };
  var wp = G.mode === 'approach' ? G.goal : (G.anchor ? { x: G.anchor.x, y: G.anchor.y } : null);
  if (wp) act.waypoint = { x: wp.x, y: wp.y };
  return act;
}

function decide(state, api) {
  try {
    var act = think(state, api);
    if (act && typeof act.heading === 'number' && !isFinite(act.heading)) delete act.heading;
    if (act && typeof act.aim === 'number' && !isFinite(act.aim)) delete act.aim;
    if (act && typeof act.move === 'number' && !isFinite(act.move)) delete act.move;
    return act;
  } catch (err) {
    try {
      var me = state.me, es = state.enemies || [], b = null, bd = 1e18;
      for (var i = 0; i < es.length; i++) { var dd = d2(me.x, me.y, es[i].x, es[i].y); if (dd < bd) { bd = dd; b = es[i]; } }
      if (!b) return {};
      return { aim: wrapA(Math.atan2(b.y - me.y, b.x - me.x)), move: 0, heading: wrapA(num(me.dir, 0)), fire: false };
    } catch (e2) { return {}; }
  }
}

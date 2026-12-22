// 折光.js — 全图混战坦克：连续弹道避弹、预判直射、镜像反弹与自弹防护。
// 入口：function decide(state, api)。只读 state，不依赖外部模块或系统时间。
var ZG = null;
var ZG_PI = Math.PI;
var ZG_TAU = Math.PI * 2;
var ZG_EPS = 1e-8;

function zgNum(v, d) {
  return typeof v === "number" && isFinite(v) ? v : d;
}
function zgClamp(v, a, b) {
  return v < a ? a : (v > b ? b : v);
}
function zgWrap(a, api) {
  var r = api && api.wrap ? api.wrap(a) : a;
  if (!isFinite(r)) {
    r = (a + ZG_PI) % ZG_TAU;
    if (r < 0) r += ZG_TAU;
    r -= ZG_PI;
  }
  return r;
}
function zgAngle(a, b) {
  return Math.atan2(b.y - a.y, b.x - a.x);
}
function zgDist(a, b) {
  var x = b.x - a.x, y = b.y - a.y;
  return Math.sqrt(x * x + y * y);
}
function zgPoint(x, y) {
  return {x: x, y: y};
}
function zgClear(api, a, b, r) {
  return api.clear(a, b, r);
}
function zgInside(map, p, margin) {
  return p.x >= margin && p.y >= margin &&
    p.x <= map.width - margin && p.y <= map.height - margin;
}
function zgClampPoint(map, p, margin) {
  return zgPoint(
    zgClamp(p.x, margin, Math.max(margin, map.width - margin)),
    zgClamp(p.y, margin, Math.max(margin, map.height - margin))
  );
}

function zgReset(state, api) {
  var map = state.map;
  var walls = [];
  var src = map.walls || [];
  var i, w;
  for (i = 0; i < src.length; i++) {
    w = src[i];
    if (!w || w.length < 4) continue;
    walls.push({
      x1: zgNum(w[0], 0), y1: zgNum(w[1], 0),
      x2: zgNum(w[2], 0), y2: zgNum(w[3], 0)
    });
  }
  ZG = {
    key: String(map.seed) + ":" + state.me.id + ":" + map.cols + ":" + map.rows,
    time: zgNum(state.time, 0),
    walls: walls,
    hist: {},
    vel: {},
    orbit: api.random() < 0.5 ? -1 : 1,
    nextFlip: 3 + api.random() * 3,
    target: -1,
    lastHeading: zgNum(state.me.dir, 0)
  };
}

// 射线对膨胀墙盒求最早交点。墙面按弹半径和半墙厚膨胀。
function zgRayWall(px, py, vx, vy, wall, pad, maxT) {
  var minX = Math.min(wall.x1, wall.x2) - pad;
  var maxX = Math.max(wall.x1, wall.x2) + pad;
  var minY = Math.min(wall.y1, wall.y2) - pad;
  var maxY = Math.max(wall.y1, wall.y2) + pad;
  var enter = -1e30, exit = maxT;
  var a, b, q, nx = 0, ny = 0, ns;

  if (Math.abs(vx) < ZG_EPS) {
    if (px < minX || px > maxX) return null;
  } else {
    a = (minX - px) / vx;
    b = (maxX - px) / vx;
    ns = vx > 0 ? -1 : 1;
    if (a > b) { q = a; a = b; b = q; }
    if (a > enter) { enter = a; nx = ns; ny = 0; }
    if (b < exit) exit = b;
    if (enter > exit) return null;
  }
  if (Math.abs(vy) < ZG_EPS) {
    if (py < minY || py > maxY) return null;
  } else {
    a = (minY - py) / vy;
    b = (maxY - py) / vy;
    ns = vy > 0 ? -1 : 1;
    if (a > b) { q = a; a = b; b = q; }
    if (a > enter) { enter = a; nx = 0; ny = ns; }
    if (b < exit) exit = b;
    if (enter > exit) return null;
  }
  if (enter < 0.00002 || enter > maxT) return null;
  return {t: enter, nx: nx, ny: ny};
}

// 把一枚炮弹展开成若干匀速线段，避弹时无需反复碰墙搜索。
function zgTrack(b, state, horizon) {
  var rules = state.rules;
  var speed = Math.sqrt(b.vx * b.vx + b.vy * b.vy);
  var hz = Math.max(1, zgNum(rules.hz, 60));
  var lifeLeft = zgNum(rules.lifetime, 6) - zgNum(b.age, 0) / hz;
  var h = Math.min(horizon, Math.max(0, lifeLeft));
  var out = {owner: b.owner, segs: []};
  if (h <= 0.005 || speed < 1) return out;

  var pad = zgNum(rules.shell, 5) + zgNum(rules.wall, 6) * 0.5;
  var px = b.x, py = b.y, vx = b.vx, vy = b.vy;
  var t = 0, left = h, bn = Math.max(0, zgNum(b.bounces, 0) | 0);
  var maxB = Math.max(0, zgNum(rules.bounces, 0) | 0);
  var walls = ZG.walls;
  var k, i, best, hit, dt;

  for (k = 0; k < 9 && left > 0.004; k++) {
    best = null;
    for (i = 0; i < walls.length; i++) {
      hit = zgRayWall(px, py, vx, vy, walls[i], pad, left);
      if (hit && (!best || hit.t < best.t)) best = hit;
    }
    if (!best) {
      out.segs.push({t0: t, t1: t + left, x: px, y: py, vx: vx, vy: vy, bn: bn});
      break;
    }
    dt = best.t;
    out.segs.push({t0: t, t1: t + dt, x: px, y: py, vx: vx, vy: vy, bn: bn});
    px += vx * dt;
    py += vy * dt;
    t += dt;
    left -= dt;
    if (bn >= maxB) break;
    if (best.nx) vx = -vx;
    if (best.ny) vy = -vy;
    bn++;
    // 微小离墙偏移仅用于数值稳定，不改变可感知弹道。
    px += vx * 0.00003;
    py += vy * 0.00003;
    t += 0.00003;
    left -= 0.00003;
  }
  return out;
}

function zgTrackSeg(track, t) {
  var s = track.segs;
  var i;
  if (!s.length || t < 0 || t > s[s.length - 1].t1 + 0.0001) return null;
  for (i = 0; i < s.length; i++) {
    if (t <= s[i].t1 + 0.000001) return s[i];
  }
  return s[s.length - 1];
}

// 两个匀速物体在 dt 内的最小距离；返回最近时刻和距离平方。
function zgRelativeClose(ax, ay, avx, avy, bx, by, bvx, bvy, dt) {
  var rx = ax - bx, ry = ay - by;
  var vx = avx - bvx, vy = avy - bvy;
  var vv = vx * vx + vy * vy;
  var u = vv > ZG_EPS ? zgClamp(-(rx * vx + ry * vy) / vv, 0, dt) : 0;
  var x = rx + vx * u, y = ry + vy * u;
  return {t: u, d2: x * x + y * y};
}

// 在一个决策步内按反弹点分段，避免把 V 形弹道错误插值成穿墙直线。
function zgTrackClose(track, t0, t1, ox, oy, nx, ny) {
  var dt = Math.max(0.000001, t1 - t0);
  var svx = (nx - ox) / dt, svy = (ny - oy) / dt;
  var first = zgTrackSeg(track, t0), last = zgTrackSeg(track, t1);
  var c, bx, by;
  if (first && first === last) {
    bx = first.x + first.vx * (t0 - first.t0);
    by = first.y + first.vy * (t0 - first.t0);
    c = zgRelativeClose(ox, oy, svx, svy, bx, by, first.vx, first.vy, t1 - t0);
    return {t: t0 + c.t, d2: c.d2, bn: first.bn};
  }
  var cursor = t0, guard = 0, seg, end, u, sx, sy;
  var best = {t: t0, d2: 1e30, bn: 0};
  while (cursor < t1 - 0.000001 && guard++ < 10) {
    seg = zgTrackSeg(track, Math.min(t1 - 0.000001, cursor + 0.000002));
    if (!seg) break;
    end = Math.min(t1, seg.t1);
    if (end <= cursor + 0.000001) { cursor += 0.000002; continue; }
    u = (cursor - t0) / dt;
    sx = ox + (nx - ox) * u;
    sy = oy + (ny - oy) * u;
    bx = seg.x + seg.vx * (cursor - seg.t0);
    by = seg.y + seg.vy * (cursor - seg.t0);
    c = zgRelativeClose(sx, sy, svx, svy, bx, by, seg.vx, seg.vy, end - cursor);
    if (c.d2 < best.d2) {
      best.t = cursor + c.t;
      best.d2 = c.d2;
      best.bn = seg.bn;
    }
    cursor = end;
  }
  return best;
}

// 若整段弹道与本车的距离大于命中半径加本车最大可达位移，则该弹本步可安全剪枝。
function zgTrackRelevant(track, me, reach) {
  var s = track.segs, i, seg, dur, rx, ry, vv, u, dx, dy;
  for (i = 0; i < s.length; i++) {
    seg = s[i];
    dur = Math.max(0, seg.t1 - seg.t0);
    rx = me.x - seg.x; ry = me.y - seg.y;
    vv = seg.vx * seg.vx + seg.vy * seg.vy;
    u = vv > ZG_EPS ? zgClamp((rx * seg.vx + ry * seg.vy) / vv, 0, dur) : 0;
    dx = rx - seg.vx * u; dy = ry - seg.vy * u;
    if (dx * dx + dy * dy < reach * reach) return true;
  }
  return false;
}

function zgObserve(state, api) {
  var es = state.enemies || [];
  var now = zgNum(state.time, 0);
  var dt = now - ZG.time;
  var i, e, old, vx, vy, ovx, ovy, sp;
  var maxV = zgNum(state.rules.speed, 112) * 1.35;
  ZG.vel = {};
  for (i = 0; i < es.length; i++) {
    e = es[i];
    vx = zgNum(e.vx, 0);
    vy = zgNum(e.vy, 0);
    old = ZG.hist[e.id];
    if (old && dt > 0.025 && dt < 0.5) {
      ovx = (e.x - old.x) / dt;
      ovy = (e.y - old.y) / dt;
      if (isFinite(ovx) && isFinite(ovy)) {
        vx = vx * 0.65 + ovx * 0.35;
        vy = vy * 0.65 + ovy * 0.35;
      }
    }
    sp = Math.sqrt(vx * vx + vy * vy);
    if (sp > maxV) { vx *= maxV / sp; vy *= maxV / sp; }
    // 对手随时会转向，远距射击不盲目相信满速直线运动。
    ZG.vel[e.id] = {x: vx * 0.90, y: vy * 0.90};
  }
}

function zgSaveObservation(state) {
  var es = state.enemies || [];
  var i, e;
  ZG.hist = {};
  for (i = 0; i < es.length; i++) {
    e = es[i];
    ZG.hist[e.id] = {x: e.x, y: e.y};
  }
  ZG.time = zgNum(state.time, ZG.time);
}

function zgIntercept(me, e, v, shotSpeed) {
  var px = e.x - me.x, py = e.y - me.y;
  var vx = v.x, vy = v.y;
  var a = shotSpeed * shotSpeed - vx * vx - vy * vy;
  var b = 2 * (px * vx + py * vy);
  var c = px * px + py * py;
  var t = -1, disc, root, t0, t1;
  if (Math.abs(a) < ZG_EPS) {
    if (Math.abs(b) > ZG_EPS) t = -c / b;
  } else {
    disc = b * b + 4 * a * c;
    if (disc >= 0) {
      root = Math.sqrt(disc);
      t0 = (b - root) / (2 * a);
      t1 = (b + root) / (2 * a);
      if (t0 > 0 && t1 > 0) t = Math.min(t0, t1);
      else if (t0 > 0) t = t0;
      else if (t1 > 0) t = t1;
    }
  }
  if (!(t > 0.001) || !isFinite(t)) return null;
  return {t: t, x: e.x + vx * t, y: e.y + vy * t};
}

function zgDirect(me, e, state, api) {
  var rules = state.rules;
  var s = Math.max(1, zgNum(rules.shotSpeed, 525));
  var v = ZG.vel[e.id] || {x: zgNum(e.vx, 0), y: zgNum(e.vy, 0)};
  var hit = zgIntercept(me, e, v, s);
  if (!hit || hit.t > Math.min(2.4, zgNum(rules.lifetime, 6) * 0.90)) return null;
  var p = zgPoint(hit.x, hit.y);
  var shell = zgNum(rules.shell, 5);
  if (!zgClear(api, me, p, shell)) return null;
  var d = Math.sqrt((p.x - me.x) * (p.x - me.x) + (p.y - me.y) * (p.y - me.y));
  var angle = Math.atan2(p.y - me.y, p.x - me.x);
  var radius = zgNum(rules.radius, 18);
  var arg = zgClamp((radius + shell * 0.35) / Math.max(35, d), 0, 0.8);
  var tol = zgClamp(Math.asin(arg) * 0.74, 0.010, 0.105);
  var err = Math.abs(zgWrap(angle - me.gun, api));
  return {
    enemy: e, angle: angle, time: hit.t, distance: d,
    tol: tol, err: err, bank: false,
    score: d * 0.075 + err / tol * 95 + (ZG.target === e.id ? -12 : 0)
  };
}

function zgBankOnWall(me, e, vel, wall, state, api) {
  var rules = state.rules;
  var shell = zgNum(rules.shell, 5);
  var pad = shell + zgNum(rules.wall, 6) * 0.5 + 0.8;
  var s = Math.max(1, zgNum(rules.shotSpeed, 525));
  var vertical = Math.abs(wall.x1 - wall.x2) < 0.01;
  var horizontal = Math.abs(wall.y1 - wall.y2) < 0.01;
  if (!vertical && !horizontal) return null;

  var plane, tx, ty, mx, my, dx, dy, u, hx, hy;
  var total = 0, iter, hit, before, after, len1, len2;
  var ex = e.x, ey = e.y;
  var best = null;

  for (iter = 0; iter < 2; iter++) {
    tx = ex + vel.x * total / s;
    ty = ey + vel.y * total / s;
    if (vertical) {
      plane = wall.x1 + (me.x < wall.x1 ? -pad : pad);
      mx = 2 * plane - tx;
      my = ty;
    } else {
      plane = wall.y1 + (me.y < wall.y1 ? -pad : pad);
      mx = tx;
      my = 2 * plane - ty;
    }
    dx = mx - me.x;
    dy = my - me.y;
    if (Math.abs(dx) + Math.abs(dy) < 1) return null;
    u = vertical ? (plane - me.x) / dx : (plane - me.y) / dy;
    if (!(u > 0.025 && u < 0.985) || !isFinite(u)) return null;
    hx = me.x + dx * u;
    hy = me.y + dy * u;
    if (vertical) {
      if (hy < Math.min(wall.y1, wall.y2) + pad ||
          hy > Math.max(wall.y1, wall.y2) - pad) return null;
    } else {
      if (hx < Math.min(wall.x1, wall.x2) + pad ||
          hx > Math.max(wall.x1, wall.x2) - pad) return null;
    }
    hit = zgPoint(hx, hy);
    len1 = zgDist(me, hit);
    len2 = zgDist(hit, {x: tx, y: ty});
    total = len1 + len2;
    if (total / s > Math.min(2.1, zgNum(rules.lifetime, 6) * 0.82)) return null;

    // 检查点离墙面略退/略进，避免 clear 把有效反弹面误判成穿墙。
    var il = Math.max(1, len1), ol = Math.max(1, len2);
    before = zgPoint(hx - (hx - me.x) / il * 1.2, hy - (hy - me.y) / il * 1.2);
    after = zgPoint(hx + (tx - hx) / ol * 1.2, hy + (ty - hy) / ol * 1.2);
    if (!zgClear(api, me, before, shell) || !zgClear(api, after, {x: tx, y: ty}, shell)) return null;
    best = {hx: hx, hy: hy, mx: mx, my: my, total: total, tx: tx, ty: ty};
  }
  if (!best) return null;
  var angle = Math.atan2(best.my - me.y, best.mx - me.x);
  var err = Math.abs(zgWrap(angle - me.gun, api));
  var arg = zgClamp((zgNum(rules.radius, 18) + shell * 0.2) / Math.max(45, best.total), 0, 0.5);
  var tol = zgClamp(Math.asin(arg) * 0.52, 0.007, 0.050);
  return {
    enemy: e, angle: angle, time: best.total / s, distance: best.total,
    tol: tol, err: err, bank: true,
    score: best.total * 0.09 + err / tol * 125 + 28
  };
}

function zgBank(me, e, state, api) {
  if ((zgNum(state.rules.bounces, 0) | 0) < 1) return null;
  var vel = ZG.vel[e.id] || {x: 0, y: 0};
  var candidates = [], i, w, sol;
  var mx = (me.x + e.x) * 0.5, my = (me.y + e.y) * 0.5;
  for (i = 0; i < ZG.walls.length; i++) {
    w = ZG.walls[i];
    candidates.push({w: w, d: Math.min(
      zgDist(me, {x: (w.x1 + w.x2) * 0.5, y: (w.y1 + w.y2) * 0.5}),
      zgDist({x: mx, y: my}, {x: (w.x1 + w.x2) * 0.5, y: (w.y1 + w.y2) * 0.5})
    )});
  }
  candidates.sort(function(a, b) { return a.d - b.d; });
  var best = null;
  var limit = Math.min(18, candidates.length);
  for (i = 0; i < limit; i++) {
    sol = zgBankOnWall(me, e, vel, candidates[i].w, state, api);
    if (sol && (!best || sol.score < best.score)) best = sol;
  }
  return best;
}

function zgSelectTarget(state, api) {
  var me = state.me, es = state.enemies || [];
  var best = null, bestScore = 1e30;
  var i, e, d, score, visible, aimErr;
  for (i = 0; i < es.length; i++) {
    e = es[i];
    d = zgDist(me, e);
    visible = zgClear(api, me, e, zgNum(state.rules.shell, 5));
    aimErr = Math.abs(zgWrap(zgAngle(e, me) - e.gun, api));
    score = d + (visible ? -175 : 55) + (aimErr < 0.18 ? 85 : 0);
    score -= zgClamp(zgNum(e.cooldown, 0), 0, 0.6) * 55;
    if (e.id === ZG.target) score -= 24;
    if (score < bestScore) { bestScore = score; best = e; }
  }
  if (best) ZG.target = best.id;
  return best;
}

function zgPath(api, me, goal) {
  var p = api.path(me, goal);
  if (!p || !p.length) return null;
  if (p.length > 1 && zgDist(me, p[0]) < 14) return p[1];
  return p[0];
}

function zgWaypoint(state, api, target) {
  var me = state.me, map = state.map, rules = state.rules;
  var margin = zgNum(rules.radius, 18) + zgNum(rules.wall, 6) + 9;
  if (!target) {
    var center = zgClampPoint(map, {x: map.width * 0.5, y: map.height * 0.5}, margin);
    return zgPath(api, me, center) || me;
  }
  var d = zgDist(me, target);
  var shell = zgNum(rules.shell, 5);
  var visible = zgClear(api, me, target, shell);
  var crowded = (state.enemies || []).length >= 3;
  var desired = crowded ? 390 : 305;
  var goal, ux, uy, radial, side, p;

  if (visible && d < 175) {
    ux = (me.x - target.x) / Math.max(1, d);
    uy = (me.y - target.y) / Math.max(1, d);
    goal = zgClampPoint(map, {x: me.x + ux * 210, y: me.y + uy * 210}, margin);
    if (zgClear(api, me, goal, zgNum(rules.radius, 18))) return goal;
  } else if (visible && d <= (crowded ? 500 : 450)) {
    ux = (me.x - target.x) / Math.max(1, d);
    uy = (me.y - target.y) / Math.max(1, d);
    radial = zgClamp((desired - d) * 0.65, -105, 105);
    side = ZG.orbit;
    goal = zgClampPoint(map, {
      x: me.x + ux * radial - uy * side * 135,
      y: me.y + uy * radial + ux * side * 135
    }, margin);
    if (zgClear(api, me, goal, zgNum(rules.radius, 18))) return goal;
    ZG.orbit = -ZG.orbit;
    side = ZG.orbit;
    goal = zgClampPoint(map, {
      x: me.x + ux * radial - uy * side * 135,
      y: me.y + uy * radial + ux * side * 135
    }, margin);
    if (zgClear(api, me, goal, zgNum(rules.radius, 18))) return goal;
  }
  p = zgPath(api, me, target);
  if (p) return p;
  return target;
}

function zgAddHeading(list, angle, api) {
  var i;
  angle = zgWrap(angle, api);
  for (i = 0; i < list.length; i++) {
    if (Math.abs(zgWrap(angle - list[i], api)) < 0.075) return;
  }
  list.push(angle);
}

function zgEnemyCost(state, api, x, y, t, step) {
  var es = state.enemies || [], me = state.me;
  var cost = 0, i, e, dx, dy, d, err, window;
  for (i = 0; i < es.length; i++) {
    e = es[i];
    dx = x - e.x; dy = y - e.y;
    d = Math.sqrt(dx * dx + dy * dy);
    if (d < 72) cost += (72 - d) * 34 / (t + 0.25);
    if (es.length >= 3 && d < 230) cost += (230 - d) * 2.4 / (t + 0.35);
    if (d < 650 && step % 4 === 0) {
      err = Math.abs(zgWrap(Math.atan2(y - e.y, x - e.x) - e.gun, api));
      window = 0.075 + Math.min(0.32, t * 0.24);
      if (err < window &&
          zgClear(api, e, {x: x, y: y}, zgNum(state.rules.shell, 5))) {
        cost += (window - err) * 1450 * (650 - d) / 650 / (t + 0.22);
        if (zgNum(e.cooldown, 1) < 0.16) cost += 80 / (t + 0.2);
        if (e.id !== ZG.target && d < zgDist(me, e) * 0.72) cost += 18;
      }
    }
  }
  return cost;
}

function zgMakeCandidates(state, api, waypoint, tracks) {
  var me = state.me, rules = state.rules, map = state.map;
  var headings = [], candidates = [], i, j, b, a;
  var dense = (state.bullets || []).length > 20;
  var pathAngle = zgAngle(me, waypoint);
  zgAddHeading(headings, pathAngle, api);
  zgAddHeading(headings, me.dir, api);
  zgAddHeading(headings, me.dir + ZG_PI * 0.5, api);
  zgAddHeading(headings, me.dir - ZG_PI * 0.5, api);

  // 对最相关炮弹补充精确横切与远离方向，圆周采样负责一般情况。
  var related = [];
  for (i = 0; i < (state.bullets || []).length; i++) {
    b = state.bullets[i];
    var bd = zgDist(me, b);
    var closing = bd > 1 ? ((me.x - b.x) * b.vx + (me.y - b.y) * b.vy) / bd : 0;
    related.push({b: b, d: bd - Math.max(0, closing) * 0.65});
  }
  related.sort(function(x, y) { return x.d - y.d; });
  for (i = 0; i < Math.min(dense ? 2 : 3, related.length); i++) {
    b = related[i].b;
    if (related[i].d > 700) break;
    a = Math.atan2(b.vy, b.vx);
    zgAddHeading(headings, a + ZG_PI * 0.5, api);
    zgAddHeading(headings, a - ZG_PI * 0.5, api);
    zgAddHeading(headings, Math.atan2(me.y - b.y, me.x - b.x), api);
  }
  var circle = dense ? 8 : 12;
  for (j = 0; j < circle; j++) zgAddHeading(headings, j * ZG_TAU / circle, api);
  for (i = 0; i < headings.length; i++) candidates.push({h: headings[i], m: 1});
  candidates.push({h: me.dir, m: -1});
  candidates.push({h: pathAngle + ZG_PI, m: -1});
  candidates.push({h: me.dir + ZG_PI, m: -1});
  candidates.push({h: me.dir, m: 0});
  return candidates;
}

function zgEvaluate(state, api, candidate, waypoint, tracks) {
  var me = state.me, rules = state.rules, map = state.map;
  var speed = Math.max(1, zgNum(rules.speed, 112));
  var turn = Math.max(0.1, zgNum(rules.turn, 3.8));
  var radius = zgNum(rules.radius, 18);
  var shell = zgNum(rules.shell, 5);
  var hitR = radius + shell + 1.5;
  var safeR = hitR + 34;
  var dt = 0.1, steps = tracks.length > 16 ? 11 : 13;
  var x = me.x, y = me.y, dir = me.dir;
  var cost = candidate.m < 0 ? 7 : (candidate.m === 0 ? 24 : 0);
  var points = [{x: x, y: y, t: 0}];
  var i, k, ox, oy, nx, ny, delta, tr, close;
  var absT, d2;
  var blocked = false, lethal = false;
  var goalX = waypoint.x, goalY = waypoint.y;
  var wallMargin = radius + zgNum(rules.wall, 6) * 0.5 + 5;

  for (k = 0; k < steps; k++) {
    delta = zgClamp(zgWrap(candidate.h - dir, api), -turn * dt, turn * dt);
    dir += delta;
    ox = x; oy = y;
    nx = x + Math.cos(dir) * speed * candidate.m * dt;
    ny = y + Math.sin(dir) * speed * candidate.m * dt;
    if (!zgInside(map, {x: nx, y: ny}, wallMargin) ||
        !zgClear(api, {x: ox, y: oy}, {x: nx, y: ny}, radius + 1)) {
      cost += 4500000 + k * 1000;
      blocked = true;
      break;
    }
    x = nx; y = ny;
    absT = (k + 1) * dt;
    points.push({x: x, y: y, t: absT});

    if (x < wallMargin + 18 || y < wallMargin + 18 ||
        x > map.width - wallMargin - 18 || y > map.height - wallMargin - 18) cost += 22;

    for (i = 0; i < tracks.length; i++) {
      tr = tracks[i];
      close = zgTrackClose(tr, k * dt, absT, ox, oy, x, y);
      if (close.d2 >= 1e29) continue;
      d2 = close.d2;
      if (d2 < hitR * hitR) {
        cost += 90000000 / (close.t + 0.075);
        if (tr.owner === me.id) cost += 12000000 / (close.t + 0.1);
        lethal = true;
        break;
      }
      if (d2 < safeR * safeR) {
        cost += (safeR - Math.sqrt(d2)) * 165 / (close.t + 0.20);
        if (tr.owner === me.id) cost += 28;
      }
    }
    if (lethal) break;
    cost += zgEnemyCost(state, api, x, y, absT, k);
  }

  var gx = x - goalX, gy = y - goalY;
  var gd = Math.sqrt(gx * gx + gy * gy);
  cost += gd * (tracks.length ? 1.15 : 0.82);
  cost += Math.abs(zgWrap(candidate.h - ZG.lastHeading, api)) * 2.4;
  if (!blocked && !lethal && candidate.m !== 0) cost -= 8;
  candidate.cost = cost;
  candidate.points = points;
  candidate.x = x;
  candidate.y = y;
  candidate.lethal = lethal;
  return candidate;
}

function zgShotSelfRisk(state, shot, points, expectedHit) {
  var rules = state.rules;
  var hitR = zgNum(rules.radius, 18) + zgNum(rules.shell, 5) + 3;
  var i, t0, t1, a, b, c;
  if (!shot || points.length < 2) return false;
  for (i = 1; i < points.length; i++) {
    a = points[i - 1]; b = points[i];
    t0 = a.t; t1 = b.t;
    c = zgTrackClose(shot, t0, t1, a.x, a.y, b.x, b.y);
    // 预计命中敌人之前不将虚拟后续弹道当作自毁依据。
    if (c.t > expectedHit + 0.08 && c.bn > 0 && c.d2 < hitR * hitR) return true;
  }
  return false;
}

function decide(state, api) {
  if (!state || !state.me || !state.map || !state.rules) return {};
  var me = state.me, map = state.map, rules = state.rules;
  var now = zgNum(state.time, 0);
  var key = String(map.seed) + ":" + me.id + ":" + map.cols + ":" + map.rows;
  if (!ZG || ZG.key !== key || now < ZG.time - 0.05) zgReset(state, api);
  if (now >= ZG.nextFlip) {
    ZG.orbit = -ZG.orbit;
    ZG.nextFlip = now + 3.2 + api.random() * 2.8;
  }

  var enemies = state.enemies || [];
  var bullets = state.bullets || [];
  var i, target, waypoint, tracks = [], sol, solutions = [];
  zgObserve(state, api);

  var horizon = 1.35;
  var reach = zgNum(rules.radius, 18) + zgNum(rules.shell, 5) +
    zgNum(rules.speed, 112) * horizon + 38;
  for (i = 0; i < bullets.length; i++) {
    if (!bullets[i]) continue;
    var tr = zgTrack(bullets[i], state, horizon);
    if (tr.segs.length && zgTrackRelevant(tr, me, reach)) tracks.push(tr);
  }

  target = zgSelectTarget(state, api);
  waypoint = zgWaypoint(state, api, target);

  for (i = 0; i < enemies.length; i++) {
    sol = zgDirect(me, enemies[i], state, api);
    if (sol) solutions.push(sol);
  }
  solutions.sort(function(a, b) { return a.score - b.score; });
  var chosen = solutions.length ? solutions[0] : null;
  if (!chosen && target) chosen = zgBank(me, target, state, api);

  var aim = chosen ? chosen.angle : (target ? zgAngle(me, target) : me.gun);
  var fireSol = null;
  if (chosen && chosen.err <= chosen.tol) fireSol = chosen;
  // 若最佳瞄准目标尚未转好，仍允许已经对准的另一条直射立即开火。
  if (solutions.length) {
    for (i = 0; i < solutions.length; i++) {
      if (solutions[i].err <= solutions[i].tol) {
        fireSol = solutions[i];
        aim = solutions[i].angle;
        break;
      }
    }
  }

  var candidates = zgMakeCandidates(state, api, waypoint, tracks);
  var best = null;
  for (i = 0; i < candidates.length; i++) {
    zgEvaluate(state, api, candidates[i], waypoint, tracks);
    if (!best || candidates[i].cost < best.cost) best = candidates[i];
  }
  if (!best) best = {h: me.dir, m: 0, points: [{x: me.x, y: me.y, t: 0}]};

  var ownActive = 0;
  for (i = 0; i < bullets.length; i++) if (bullets[i].owner === me.id) ownActive++;
  var ammo = typeof state.ammo === "number" ? state.ammo :
    Math.max(0, (zgNum(rules.maxShots, 4) | 0) - ownActive);
  var fire = !!fireSol && ammo > 0 && zgNum(me.cooldown, 0) <= 0.015;

  if (fire) {
    var s = Math.max(1, zgNum(rules.shotSpeed, 525));
    var virtualShot = {
      x: me.x, y: me.y, vx: Math.cos(me.gun) * s, vy: Math.sin(me.gun) * s,
      bounces: 0, age: 0, owner: me.id
    };
    var shotTrack = zgTrack(virtualShot, state, Math.min(2.4, zgNum(rules.lifetime, 6)));
    if (zgShotSelfRisk(state, shotTrack, best.points, fireSol.time)) fire = false;
  }

  ZG.lastHeading = best.h;
  zgSaveObservation(state);
  var heading = zgWrap(best.h, api);
  aim = zgWrap(aim, api);
  if (!isFinite(heading)) heading = zgNum(me.dir, 0);
  if (!isFinite(aim)) aim = zgNum(me.gun, 0);
  var result = {
    heading: heading,
    move: best.m === 0 ? 0 : (best.m < 0 ? -1 : 1),
    aim: aim,
    fire: !!fire
  };
  if (fireSol) result.target = fireSol.enemy.id;
  else if (target) result.target = target.id;
  if (waypoint && isFinite(waypoint.x) && isFinite(waypoint.y)) {
    result.waypoint = {x: waypoint.x, y: waypoint.y};
  }
  return result;
}

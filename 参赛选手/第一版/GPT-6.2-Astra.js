// AI 坦克竞技场 v1，直接导入此文件。所有缓存仅在当前对局内使用。
"use strict";

const TAU = Math.PI * 2;
const clip = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
const len = (x, y) => Math.sqrt(x * x + y * y);
const wrap = a => a - TAU * Math.floor((a + Math.PI) / TAU);
let arena = null;

function cellOf(m, x, y) {
  return clip(Math.floor(x / m.cell), 0, m.cols - 1)
       + clip(Math.floor(y / m.cell), 0, m.rows - 1) * m.cols;
}

function setup(s) {
  const m = s.map, r = s.rules;
  const grid = new Array(m.cols * m.rows);
  let wallCount = 0;
  // 扩大索引边界。车体或炮弹中心所在的格子就能查到跨格影响的墙。
  const pad = Math.max(r.radius, r.shell) + r.wall / 2 + 2;
  for (const line of m.walls) {
    const [x, y, ex, ey] = line;
    const dx = ex - x, dy = ey - y, size = len(dx, dy);
    if (!size) continue;
    const tx = dx / size, ty = dy / size;
    const w = {id: wallCount++, x, y, ex, ey, tx, ty, nx: -ty, ny: tx,
      size, left: Math.min(x, ex), top: Math.min(y, ey),
      right: Math.max(x, ex), bottom: Math.max(y, ey), stamp: 0};
    const first = cellOf(m, w.left - pad, w.top - pad);
    const last = cellOf(m, w.right + pad, w.bottom + pad);
    for (let row = Math.floor(first / m.cols); row <= Math.floor(last / m.cols); row++) {
      for (let col = first % m.cols; col <= last % m.cols; col++) {
        const i = row * m.cols + col;
        (grid[i] || (grid[i] = [])).push(w);
      }
    }
  }
  return {m: {cols: m.cols, rows: m.rows, cell: m.cell, width: m.width, height: m.height},
    grid, seed: m.seed, r: Object.assign({}, r), stamp: 0, tick: 0, tracks: [],
    plans: [], bankCell: -1, lastTime: -1, nextNav: -1, waypoint: null,
    lastMove: 0, lastDir: s.me.dir, focus: -1, shotGap: 0, muzzle: r.radius + r.shell + 1,
    lastDrop: s.time, foeCount: s.enemies.length,
    anchorX: s.me.x, anchorY: s.me.y, stuck: 0, side: (s.me.id % 2) ? 1 : -1};
}

// 射线与有厚度的墙段及圆形端点求首次接触，n 是接触法线。
function testWall(w, x, y, ux, uy, rad, hit) {
  const rx = x - w.x, ry = y - w.y;
  const u = rx * w.tx + ry * w.ty, v = rx * w.nx + ry * w.ny;
  const du = ux * w.tx + uy * w.ty, dv = ux * w.nx + uy * w.ny;
  if (Math.abs(dv) > 0.000001) {
    const sign = dv < 0 ? 1 : -1;
    const t = (sign * rad - v) / dv, at = u + du * t;
    if (t >= -0.001 && t < hit.d && at >= 0 && at <= w.size) {
      hit.d = Math.max(0, t); hit.w = w; hit.nx = sign * w.nx; hit.ny = sign * w.ny;
      hit.end = false;
    }
  }
  // 先用射线投影剔除不可能接触的端点。
  for (let k = 0; k < 2; k++) {
    const a = k ? u - w.size : u;
    const along = -(a * du + v * dv);
    if (along < 0 || along - rad >= hit.d) continue;
    const perp = a * dv - v * du, disc = rad * rad - perp * perp;
    if (disc <= 0) continue;
    const t = along - Math.sqrt(disc);
    if (t < -0.001 || t >= hit.d || (k ? a + t * du < 0 : a + t * du > 0)) continue;
    const nx = (x + t * ux - (k ? w.ex : w.x)) / rad;
    const ny = (y + t * uy - (k ? w.ey : w.y)) / rad;
    hit.d = Math.max(0, t); hit.w = w; hit.nx = nx; hit.ny = ny; hit.end = true;
  }
}

// DDA 只遍历射线跨过的格子；同一墙段每次射线查询只测试一次。
function cast(a, x, y, ux, uy, limit, rad) {
  const m = a.m, tag = ++a.stamp;
  let i = cellOf(m, x, y), col = i % m.cols, row = Math.floor(i / m.cols);
  const sx = ux >= 0 ? 1 : -1, sy = uy >= 0 ? 1 : -1;
  const stepX = ux === 0 ? Infinity : Math.abs(m.cell / ux);
  const stepY = uy === 0 ? Infinity : Math.abs(m.cell / uy);
  let bx = ux === 0 ? Infinity : ((col + (sx > 0 ? 1 : 0)) * m.cell - x) / ux;
  let by = uy === 0 ? Infinity : ((row + (sy > 0 ? 1 : 0)) * m.cell - y) / uy;
  const hit = {d: limit, w: null, nx: 0, ny: 0, end: false};
  while (col >= 0 && col < m.cols && row >= 0 && row < m.rows) {
    const list = a.grid[row * m.cols + col];
    if (list) for (let k = 0; k < list.length; k++) {
      const w = list[k];
      if (w.stamp === tag) continue;
      w.stamp = tag;
      testWall(w, x, y, ux, uy, rad, hit);
    }
    if (Math.min(bx, by) >= hit.d) break;
    if (bx < by) { col += sx; bx += stepX; }
    else { row += sy; by += stepY; }
  }
  return hit;
}

function trace(a, x, y, ux, uy, speed, start, finish, rebounds, maxLegs) {
  const out = [], rad = a.r.shell + a.r.wall / 2;
  let t = start, corners = 0;
  for (let k = 0; k < maxLegs && t < finish; k++) {
    const h = cast(a, x, y, ux, uy, (finish - t) * speed, rad);
    const end = t + h.d / speed;
    out.push({x, y, vx: ux * speed, vy: uy * speed, t, end, h, corners, k});
    if (!h.w || k >= rebounds) break;
    x += ux * h.d; y += uy * h.d;
    const dot = 2 * (ux * h.nx + uy * h.ny);
    ux -= dot * h.nx; uy -= dot * h.ny;
    // 推离接触面，防止同一面被浮点误差反复命中。
    x += 0.015 * h.nx; y += 0.015 * h.ny;
    if (h.end) corners++;
    t = end;
  }
  return out;
}

// 车体沿圆头墙滑动。一步最长约十一单位，小于默认车体半径。
function slide(a, p, dx, dy) {
  let x = p.x + dx, y = p.y + dy;
  const rad = a.r.radius + a.r.wall / 2 + 0.15;
  for (let pass = 0; pass < 2; pass++) {
    const list = a.grid[cellOf(a.m, x, y)];
    let changed = false;
    if (list) for (let i = 0; i < list.length; i++) {
      const w = list[i];
      if (x <= w.left - rad || x >= w.right + rad || y <= w.top - rad || y >= w.bottom + rad) continue;
      const u = clip((x - w.x) * w.tx + (y - w.y) * w.ty, 0, w.size);
      const nx = x - (w.x + u * w.tx), ny = y - (w.y + u * w.ty);
      const ds = nx * nx + ny * ny;
      if (ds >= rad * rad) continue;
      if (ds < 0.000001) { x = p.x; y = p.y; break; }
      const push = rad / Math.sqrt(ds) - 1;
      x += nx * push; y += ny * push; changed = true;
    }
    if (!changed) break;
  }
  p.x = clip(x, rad, a.m.width - rad); p.y = clip(y, rad, a.m.height - rad);
}

const PRED_STEP = 0.2, PRED_N = 13;
function observe(a, s) {
  const list = [];
  for (const e of s.enemies) {
    const last = a.tracks[e.id], dt = Math.max(0.01, s.time - a.lastTime);
    const speed = len(e.vx, e.vy), bearing = Math.atan2(e.vy, e.vx);
    const change = last && dt < 0.4 ? len(e.vx - last.vx, e.vy - last.vy) : 0;
    const jitter = last ? last.jitter * 0.78 + Math.min(2, change / a.r.speed) * 0.22 : 0;
    const reversed = last && speed > a.r.speed * 0.35 && last.speed > a.r.speed * 0.35 &&
      e.vx * last.vx + e.vy * last.vy < -0.45 * speed * last.speed;
    const flips = last ? 0.78 * last.flips + (reversed ? 0.22 : 0) : 0;
    const meanX = last ? 0.72 * last.meanX + 0.28 * e.vx : e.vx;
    const meanY = last ? 0.72 * last.meanY + 0.28 * e.vy : e.vy;
    const rawTurn = !reversed && last && last.speed > a.r.speed * 0.45 && speed > a.r.speed * 0.45
      ? clip(wrap(bearing - last.bearing) / dt, -a.r.turn, a.r.turn) : 0;
    const turn = last ? 0.45 * last.turn + 0.55 * rawTurn : 0;
    a.tracks[e.id] = {vx: e.vx, vy: e.vy, bearing, speed, turn, jitter, flips, meanX, meanY};
    const p = {x: e.x, y: e.y}, xs = [p.x], ys = [p.y];
    // 对频繁换向者缩短提前量，让瞄点靠近其往返区域。
    const mix = clip((flips - 0.08) * 1.8, 0, 0.88);
    const vx = e.vx + (meanX - e.vx) * mix, vy = e.vy + (meanY - e.vy) * mix;
    const forecastSpeed = len(vx, vy);
    let dir = Math.atan2(vy, vx);
    for (let j = 1; j <= PRED_N; j++) {
      if (speed > 0.5) {
        // 历史转向只外推短时间，遇墙时保留切向运动。
        const delta = turn * PRED_STEP / (1 + j * j * 0.22);
        const d = forecastSpeed * PRED_STEP * (1 - Math.min(0.35, jitter * (0.3 + j * 0.12)));
        slide(a, p, d * Math.cos(dir + delta / 2), d * Math.sin(dir + delta / 2));
        dir += delta;
      }
      xs.push(p.x); ys.push(p.y);
    }
    const dx = e.x - s.me.x, dy = e.y - s.me.y, dist = len(dx, dy);
    list.push({e, xs, ys, speed, jitter, dist, angle: Math.atan2(dy, dx)});
  }
  list.sort((u, v) => u.dist - v.dist);
  return list;
}

function interp(values, t) {
  const idx = clip(t / PRED_STEP, 0, PRED_N), k = Math.floor(idx);
  return k === PRED_N ? values[k] : values[k] + (idx - k) * (values[k + 1] - values[k]);
}

function openLine(a, x, y, ex, ey, rad) {
  const dx = ex - x, dy = ey - y, d = len(dx, dy);
  return d < 0.01 || !cast(a, x, y, dx / d, dy / d, d, rad).w;
}

function center(m, i) {
  return {x: (i % m.cols + 0.5) * m.cell, y: (Math.floor(i / m.cols) + 0.5) * m.cell};
}

function navigate(a, s, foes) {
  const me = s.me, m = a.m, graph = s.map.graph;
  const root = cellOf(m, me.x, me.y), close = foes[0];
  const ahead = foes.every(f => me.kills > f.e.kills);
  const quiet = s.time - a.lastDrop > (foes.length > 3 ? 15 : 9) && a.shotGap > 5;
  const retreat = (foes.length >= 2 && !quiet) || (s.remaining < 7 && ahead);
  const press = !retreat && s.time - a.lastDrop > 7 && (me.shots >= 2 || a.shotGap > 5);
  const crowd = foes.length >= 2 && foes[1].dist < 350;
  if (a.tick >= a.nextNav || root !== a.navRoot || retreat !== a.retreat || close.e.id !== a.navFoe) {
    a.navRoot = root; a.retreat = retreat; a.navFoe = close.e.id; a.nextNav = a.tick + 5;
    const ids = [root], parent = [-1], depths = [0], seen = new Set([root]);
    let best = -Infinity, winner = 0;
    const fleeing = retreat && (close.dist < 310 || crowd);
    for (let h = 0; h < ids.length && h < 168; h++) {
      const i = ids[h], depth = depths[h], p = center(m, i), adj = graph[i];
      let near = Infinity, pressure = 0;
      for (const f of foes) {
        const d = len(p.x - f.e.x, p.y - f.e.y);
        near = Math.min(near, d);
        pressure += Math.max(0, 320 - d);
      }
      let value;
      if (retreat) {
        value = Math.min(near, fleeing ? 475 : 370) * 0.55 - pressure * 0.32
          - depth * (fleeing ? 12 : 19) + Math.min(3, adj.length) * 14;
      } else {
        // 隔墙欧氏距离可能误导寻路，交火距离内另检查实际射界。
        const d = len(p.x - close.e.x, p.y - close.e.y);
        value = -Math.abs(d - (press ? 115 : 180)) * 0.33 - depth * 9 + Math.min(3, adj.length) * 6;
        if (d < 420 && d > 65 && openLine(a, p.x, p.y, close.e.x, close.e.y, a.r.shell + a.r.wall / 2)) value += 105;
        if (foes.length > 1) value -= Math.max(0, pressure - Math.max(0, 320 - d)) * 0.36;
      }
      if (a.stuck >= 2 && i === root) value -= 35;
      if (i === a.goal) value += 8;
      if (value > best) { best = value; winner = h; }
      if (depth < (retreat ? 7 : 11)) for (const n of adj) {
        if (seen.has(n) || ids.length >= 168) continue;
        seen.add(n); ids.push(n); parent.push(h); depths.push(depth + 1);
      }
    }
    a.goal = ids[winner];
    if (!retreat && !close.visible && a.shotGap > 5 && (winner === 0 || quiet || a.stuck > 1)) {
      a.waypoint = null; // 当前局部范围找不到射界，走引擎的全图连通路径。
    } else {
      let index = winner;
      const rad = a.r.radius + a.r.wall / 2 + 1;
      while (index > 0) {
        const p = center(m, ids[index]);
        if (openLine(a, me.x, me.y, p.x, p.y, rad)) break;
        index = parent[index];
      }
      a.waypoint = center(m, ids[index]);
    }
  }
  return a.waypoint;
}

const MOVE_N = 15;
function fillDanger(a, me, bins, legs, active, weight, ignoreFirst) {
  const dt = a.dt, size = a.r.radius + a.r.shell;
  for (const g of legs) {
    if (ignoreFirst && g.k === 0) continue;
    const start = Math.max(0, active, g.t), end = Math.min(g.end, MOVE_N * dt);
    if (end <= start) continue;
    const first = Math.floor(start / dt), last = Math.min(MOVE_N - 1, Math.floor(end / dt));
    for (let j = first; j <= last; j++) {
      const t0 = Math.max(start, j * dt), t1 = Math.min(end, (j + 1) * dt);
      if (t0 >= t1) continue;
      const x = g.x + g.vx * (t0 - g.t), y = g.y + g.vy * (t0 - g.t);
      const dx = g.vx * (t1 - t0), dy = g.vy * (t1 - t0);
      const margin = size + 2 + Math.min(8, g.k * 2.3 + g.corners * 2);
      const reach = a.r.speed * t1 + margin + 23;
      if (Math.abs(x + dx / 2 - me.x) > reach + Math.abs(dx / 2) ||
          Math.abs(y + dy / 2 - me.y) > reach + Math.abs(dy / 2)) continue;
      bins[j].push({x, y, dx, dy, begin: t0 / dt - j, fraction: (t1 - t0) / dt,
        margin, weight, midX: x + dx / 2, midY: y + dy / 2,
        boundX: Math.abs(dx / 2) + margin + 23, boundY: Math.abs(dy / 2) + margin + 23});
    }
  }
}

function dangers(a, s, foes) {
  const me = s.me, r = a.r, horizon = MOVE_N * a.dt;
  const bins = Array.from({length: MOVE_N}, () => []);
  for (const b of s.bullets) {
    const speed = len(b.vx, b.vy), end = Math.min(horizon, r.lifetime - b.age / r.hz);
    if (speed < 0.1 || end <= 0 || len(b.x - me.x, b.y - me.y) >
        (speed + r.speed) * end + r.radius + r.shell + 25) continue;
    const legs = trace(a, b.x, b.y, b.vx / speed, b.vy / speed, speed, 0, end,
      Math.max(0, r.bounces - b.bounces), 16);
    fillDanger(a, me, bins, legs, 0, 1, b.owner === me.id && b.bounces === 0);
  }
  for (let i = 0; i < Math.min(3, foes.length); i++) {
    const f = foes[i], e = f.e;
    if (!f.visible || f.dist > 470 || e.cooldown > horizon - 0.12) continue;
    let activeShots = 0;
    for (const b of s.bullets) if (b.owner === e.id) activeShots++;
    if (activeShots >= r.maxShots) continue;
    const lead = Math.min(0.55, Math.max(0, f.dist - a.muzzle) / r.shotSpeed) * 0.78;
    const angle = Math.atan2(me.y + me.vy * lead - e.y, me.x + me.vx * lead - e.x);
    // 已经指向我方可达范围的炮口，即使偏离我方当前位置也可能立刻开火。
    const gunError = Math.abs(wrap(e.gun - f.angle - Math.PI));
    if (e.cooldown < 0.20 && gunError < 0.54) {
      const delay = Math.max(0, e.cooldown), ux = Math.cos(e.gun), uy = Math.sin(e.gun);
      const lane = trace(a, interp(f.xs, delay), interp(f.ys, delay), ux, uy, r.shotSpeed,
        delay - a.muzzle / r.shotSpeed, horizon, Math.min(1, r.bounces), 2);
      fillDanger(a, me, bins, lane, delay, 0.20 / (1 + delay * 3), false);
    }
    const wait = Math.max(0, e.cooldown, Math.abs(wrap(angle - e.gun)) / r.turret - 0.035);
    if (wait + (f.dist - a.muzzle) / r.shotSpeed > horizon + 0.18) continue;
    const x = interp(f.xs, wait), y = interp(f.ys, wait);
    const dir = Math.atan2(me.y + me.vy * lead - y, me.x + me.vx * lead - x);
    const legs = trace(a, x, y, Math.cos(dir), Math.sin(dir), r.shotSpeed,
      wait - a.muzzle / r.shotSpeed, horizon, Math.min(1, r.bounces), 2);
    fillDanger(a, me, bins, legs, wait, 0.13 / (1 + wait * 2), false);
  }
  return bins;
}

function stepRisk(list, x, y, dx, dy) {
  let sum = 0;
  for (let i = 0; i < list.length; i++) {
    const b = list[i];
    if (Math.abs(x + dx / 2 - b.midX) > b.boundX + Math.abs(dx / 2) ||
        Math.abs(y + dy / 2 - b.midY) > b.boundY + Math.abs(dy / 2)) continue;
    const rx = x + dx * b.begin - b.x, ry = y + dy * b.begin - b.y;
    const vx = dx * b.fraction - b.dx, vy = dy * b.fraction - b.dy;
    const t = clip(-(rx * vx + ry * vy) / (vx * vx + vy * vy + 1e-8), 0, 1);
    const clearance = len(rx + t * vx, ry + t * vy) - b.margin;
    if (clearance >= 23) continue;
    let value = 65 * (1 - Math.max(0, clearance) / 23) ** 2;
    if (clearance < 0) value += 180 + Math.min(27, -clearance) * 17;
    sum += value * b.weight;
  }
  return sum;
}

function moveChoices(a, s, foes, wp, bins) {
  const me = s.me, r = a.r, dt = a.dt, f = foes[0], choices = [];
  function add(dir, throttle) {
    dir = wrap(dir);
    for (const c of choices) if (c.throttle === throttle && Math.abs(wrap(c.dir - dir)) < 0.105) return;
    choices.push({dir, throttle});
  }
  function travel(angle) {
    if (Math.cos(angle - me.dir) >= 0) add(angle, 1);
    else add(angle + Math.PI, -1);
  }
  const goalDir = Math.atan2(wp.y - me.y, wp.x - me.x);
  add(me.dir, 0); add(a.lastDir, a.lastMove); add(me.dir, 1); add(me.dir, -1);
  const tangent = f.angle + Math.PI / 2;
  if (f.visible) add(Math.cos(tangent - me.dir) < 0 ? tangent + Math.PI : tangent, 0);
  travel(goalDir); travel(f.angle + Math.PI / 2); travel(f.angle - Math.PI / 2);
  for (let i = 0; i < 12; i++) travel(me.dir + i * TAU / 12);
  // 同一目的方向也可以先倒车再转过去，狭窄拐角处两条弧线并不相同。
  add(goalDir, 1); add(goalDir + Math.PI, -1);
  const startDist = len(wp.x - me.x, wp.y - me.y), goalCell = cellOf(a.m, wp.x, wp.y);
  const pursuit = !a.retreat && !f.visible;
  const ready = f.visible ? clip((340 - f.dist) / 160, 0, 1) * clip(1.25 - f.e.cooldown, 0, 1) : 0;
  const bestPath = {xs: new Float64Array(MOVE_N + 1), ys: new Float64Array(MOVE_N + 1)};
  const xs = new Float64Array(MOVE_N + 1), ys = new Float64Array(MOVE_N + 1);
  xs[0] = me.x; ys[0] = me.y;
  let best = -Infinity, bestEarly = 0, bestChoice = choices[0];
  function score(c, cut, nextAngle, brakeAtGoal) {
    const p = {x: me.x, y: me.y};
    let dir = me.dir, danger = 0, peak = 0, early = 0, moved = 0, midDist = startDist, agility = 0;
    let stopped = false;
    for (let j = 0; j < MOVE_N; j++) {
      const change = clip(wrap((j < cut ? c.dir : nextAngle) - dir), -r.turn * dt, r.turn * dt);
      const oldX = p.x, oldY = p.y;
      if (c.throttle && !stopped) {
        const d = r.speed * dt * c.throttle, mid = dir + change * (0.5 + 0.5 / a.frames);
        slide(a, p, d * Math.cos(mid), d * Math.sin(mid));
      }
      dir += change;
      const dx = p.x - oldX, dy = p.y - oldY;
      const loss = stepRisk(bins[j], oldX, oldY, dx, dy) / (1 + (j * dt) ** 1.6 * 1.6);
      peak = Math.max(peak, loss); danger += loss;
      if (j < 7) early = Math.max(early, loss);
      moved += len(dx, dy); xs[j + 1] = p.x; ys[j + 1] = p.y;
      if (j === 5) midDist = len(wp.x - p.x, wp.y - p.y);
      if (ready && (j === 2 || j === 6)) {
        // 近身对峙时横置车体，下一帧可用前进或倒车立即向任一侧闪避。
        const ex = interp(f.xs, (j + 1) * dt) - p.x, ey = interp(f.ys, (j + 1) * dt) - p.y;
        agility += Math.abs(ex * Math.sin(dir) - ey * Math.cos(dir)) / Math.max(1, len(ex, ey));
      }
      if (brakeAtGoal && (wp.x - p.x) ** 2 + (wp.y - p.y) ** 2 < 16 * 16) stopped = true;
    }
    const endDist = len(wp.x - p.x, wp.y - p.y);
    let value = -peak * 2.3 - danger * 0.37 + ready * agility * 17;
    value += (startDist - midDist) * (pursuit ? 0.53 : 0.33);
    // 到达中途路径点后，不惩罚沿下个走廊行进；由下一帧重新寻路。
    value += (startDist - Math.max(endDist, 18)) * (pursuit ? 0.41 : 0.20);
    if (cellOf(a.m, p.x, p.y) === goalCell && goalCell !== a.navRoot) value += 6;
    if (c.throttle && !stopped) value -= 0.12 * (MOVE_N * dt * r.speed - moved);
    if (a.stuck > 1 && startDist > 45) value += Math.min(55, moved) * 0.15;
    const ex = interp(f.xs, MOVE_N * dt), ey = interp(f.ys, MOVE_N * dt);
    const distance = len(p.x - ex, p.y - ey);
    if (f.visible) {
      const sideDist = (p.y - me.y) * Math.cos(f.angle) - (p.x - me.x) * Math.sin(f.angle);
      value += Math.min(80, Math.abs(sideDist)) * (a.retreat ? 0.14 : 0.23);
      value += a.side * clip(sideDist, -70, 70) * 0.05;
      value -= Math.max(0, 112 - distance) * 0.61;
    }
    if (a.retreat && f.dist < 320) value += clip(distance - f.dist, -110, 110) * 0.20;
    if (c.throttle === a.lastMove && Math.abs(wrap(c.dir - a.lastDir)) < 0.16) value += 2.7;
    if (value > best) {
      best = value; bestEarly = early; bestChoice = c;
      bestPath.xs.set(xs); bestPath.ys.set(ys);
    }
  }
  for (const c of choices) {
    score(c, MOVE_N, c.dir, false);
    if (c.throttle && startDist > 16 && startDist < r.speed * dt * MOVE_N &&
        Math.cos(c.dir - goalDir) * c.throttle > 0.87) score(c, MOVE_N, c.dir, true);
  }
  if (bestEarly > 10) {
    // 直行均受威胁时，再试先闪再拐的路线；只执行第一步。
    for (const c of choices) {
      if (!c.throttle || Math.abs(wrap(c.dir - me.dir)) > 0.9) continue;
      score(c, 4, wrap(c.dir + 1.45)); score(c, 4, wrap(c.dir - 1.45));
    }
  }
  bestPath.dir = bestChoice.dir; bestPath.move = bestChoice.throttle;
  return bestPath;
}

// 每一串已观察到的平面反射确定一个展开变换。射线只是发现墙面；
// 真正的开火角由移动目标的镜像求得，不受扫描角度间隔限制。
function remember(a, legs) {
  let xx = 1, xy = 0, yx = 0, yy = 1, ox = 0, oy = 0, key = "";
  const faces = [];
  for (let i = 0; i < Math.min(3, legs.length, a.r.bounces); i++) {
    const h = legs[i].h, w = h.w;
    if (!w || h.end) break;
    const nx = h.nx, ny = h.ny, side = nx * w.nx + ny * w.ny > 0 ? 1 : 0;
    const c = w.x * nx + w.y * ny + a.r.shell + a.r.wall / 2;
    key += "/" + (2 * w.id + side);
    const ax = xx * nx + xy * ny, ay = yx * nx + yy * ny;
    ox += 2 * c * ax; oy += 2 * c * ay;
    xx -= 2 * ax * nx; xy -= 2 * ax * ny; yx -= 2 * ay * nx; yy -= 2 * ay * ny;
    faces.push({w, nx, ny, c});
    const old = a.plans.find(p => p.key === key);
    if (old) { old.seen = a.tick; continue; }
    const plan = {key, xx, xy, yx, yy, ox, oy, faces: faces.slice(), seen: a.tick};
    let count = 0, oldest = -1;
    for (let j = 0; j < a.plans.length; j++) if (a.plans[j].faces.length === i + 1) {
      count++;
      if (oldest < 0 || a.plans[j].seen < a.plans[oldest].seen) oldest = j;
    }
    if (count >= (i === 2 ? 9 : 13)) a.plans[oldest] = plan;
    else a.plans.push(plan);
  }
}

function scan(a, me) {
  const cell = cellOf(a.m, me.x, me.y), fresh = cell !== a.bankCell;
  if (fresh) { a.plans = []; a.bankCell = cell; }
  if (a.r.bounces <= 0) return;
  const n = fresh ? 10 : 5, offset = a.tick * 2.399963229728653;
  for (let j = 0; j < n; j++) {
    const dir = offset + TAU * j / n;
    remember(a, trace(a, me.x, me.y, Math.cos(dir), Math.sin(dir), a.r.shotSpeed,
      0, Math.min(2.35, a.r.lifetime), a.r.bounces, 3));
  }
}

function fitsFaces(plan, me, ux, uy, distance, muzzle) {
  let x = me.x, y = me.y, left = distance;
  for (let i = 0; i < plan.faces.length; i++) {
    const f = plan.faces[i], dot = ux * f.nx + uy * f.ny;
    if (dot >= -0.018) return false;
    const d = (f.c - x * f.nx - y * f.ny) / dot;
    if (d < (i ? 1 : muzzle + 2) || d >= left - 1) return false;
    x += d * ux; y += d * uy; left -= d;
    const u = (x - f.w.x) * f.w.tx + (y - f.w.y) * f.w.ty;
    if (u < 1 || u > f.w.size - 1) return false;
    ux -= 2 * dot * f.nx; uy -= 2 * dot * f.ny;
  }
  return true;
}

function nominate(a, s, f, plan, lead, list) {
  const me = s.me, r = a.r, n = plan ? plan.faces.length : 0;
  let t = Math.max(0, (f.dist - a.muzzle) / r.shotSpeed), dx = 0, dy = 0, d = 0;
  // 弹道飞行时间与提前量相互依赖。车速低于弹速时迭代很快收敛。
  for (let i = 0; i < 4; i++) {
    const x = interp(f.xs, t * lead), y = interp(f.ys, t * lead);
    dx = (plan ? plan.xx * x + plan.xy * y + plan.ox : x) - me.x;
    dy = (plan ? plan.yx * x + plan.yy * y + plan.oy : y) - me.y;
    d = len(dx, dy);
    const next = Math.max(0, (d - a.muzzle) / r.shotSpeed);
    if (Math.abs(next - t) < 0.012) { t = next; break; }
    t = next;
  }
  if (t > Math.min(r.lifetime, PRED_N * PRED_STEP) || d < 1) return;
  if (plan && !fitsFaces(plan, me, dx / d, dy / d, d, a.muzzle)) return;
  const angle = Math.atan2(dy, dx), turn = Math.abs(wrap(angle - me.gun)) / r.turret;
  const merit = (1 + (f.e.id === a.focus ? 0.045 : 0)) /
    ((1 + t * (0.82 + f.jitter * 0.6)) * (1 + n * 0.18) * (1 + turn * 0.54));
  list.push({angle, d, f, plan, t, merit: merit * (lead < 0.9 ? 0.87 : 1)});
}

// 核验理想反射之间是否还有别的墙遮挡。
function verify(a, me, q) {
  let x = me.x, y = me.y, ux = Math.cos(q.angle), uy = Math.sin(q.angle), left = q.d;
  const faces = q.plan ? q.plan.faces : [], rad = a.r.shell + a.r.wall / 2;
  for (let i = 0; i <= faces.length; i++) {
    const h = cast(a, x, y, ux, uy, left, rad);
    if (!h.w) return i === faces.length;
    if (i === faces.length || h.end || (i === 0 && h.d <= a.muzzle + 2)) return false;
    const f = faces[i];
    if (h.w !== f.w && (h.nx * f.nx + h.ny * f.ny < 0.9999 ||
        Math.abs((h.w.x - f.w.x) * f.nx + (h.w.y - f.w.y) * f.ny) > 0.1)) return false;
    x += h.d * ux + 0.015 * h.nx; y += h.d * uy + 0.015 * h.ny; left -= h.d;
    const dot = 2 * (ux * h.nx + uy * h.ny);
    ux -= dot * h.nx; uy -= dot * h.ny;
  }
  return false;
}

function solutions(a, s, foes) {
  const direct = [], bank = [];
  for (let i = 0; i < foes.length; i++) {
    const f = foes[i];
    nominate(a, s, f, null, 1, direct);
    if (f.jitter > 0.10 && f.speed > 25) nominate(a, s, f, null, 0.55, direct);
    if (i >= 3 || f.dist > a.r.shotSpeed * 2.5) continue;
    for (const p of a.plans) nominate(a, s, f, p, 1, bank);
  }
  direct.sort((u, v) => v.merit - u.merit); bank.sort((u, v) => v.merit - u.merit);
  let best = null;
  for (const list of [direct, bank]) {
    for (let j = 0; j < Math.min(list.length, 12); j++) {
      const q = list[j];
      if (best && q.merit <= best.merit) break;
      if (verify(a, s.me, q)) { best = q; break; }
    }
  }
  return best;
}

function ownRay(a, me, dir) {
  const r = a.r, offset = a.muzzle / r.shotSpeed;
  return trace(a, me.x, me.y, Math.cos(dir), Math.sin(dir), r.shotSpeed, -offset,
    Math.min(r.lifetime, PRED_N * PRED_STEP), r.bounces, 20);
}

// 求一段线性运动中两个圆心的最小距离，同时记录对应时间。
function closest(g, t0, t1, x, y, vx, vy, result) {
  const rx = x - g.x - (t0 - g.t) * g.vx, ry = y - g.y - (t0 - g.t) * g.vy;
  const dx = vx - g.vx, dy = vy - g.vy;
  const t = clip(-(rx * dx + ry * dy) / (dx * dx + dy * dy + 1e-8), 0, t1 - t0);
  const d2 = (rx + dx * t) ** 2 + (ry + dy * t) ** 2;
  if (d2 < result.d2) { result.d2 = d2; result.time = t0 + t; }
}

function impact(a, legs, f) {
  const rad = a.r.radius + a.r.shell;
  let merit = 0, certain = Infinity;
  for (const g of legs) {
    if (g.end < 0 || g.corners) continue;
    const t0 = Math.max(0, g.t), end = Math.min(g.end, PRED_N * PRED_STEP);
    const best = {d2: Infinity, time: 0};
    for (let j = Math.floor(t0 / PRED_STEP); j < PRED_N && j * PRED_STEP < end; j++) {
      const lo = Math.max(t0, j * PRED_STEP), hi = Math.min(end, (j + 1) * PRED_STEP);
      const vx = (f.xs[j + 1] - f.xs[j]) / PRED_STEP, vy = (f.ys[j + 1] - f.ys[j]) / PRED_STEP;
      closest(g, lo, hi, f.xs[j] + (lo - j * PRED_STEP) * vx,
        f.ys[j] + (lo - j * PRED_STEP) * vy, vx, vy, best);
    }
    const miss = Math.sqrt(best.d2);
    if (miss < rad - Math.min(7, 1 + 2 * g.k)) {
      const value = (1 - 0.67 * (miss / rad) ** 2) /
        ((1 + best.time * (0.85 + f.jitter)) * (1 + 0.2 * g.k));
      merit = Math.max(merit, value);
      const stay = {d2: Infinity, time: 0};
      closest(g, t0, end, f.e.x, f.e.y, 0, 0, stay);
      if (Math.sqrt(stay.d2) + a.r.speed * stay.time < rad - 3) certain = Math.min(certain, stay.time);
    }
  }
  return {merit, certain};
}

function safeReturn(a, legs, path, certain) {
  const rad = a.r.radius + a.r.shell, dt = a.dt;
  if (legs[0].h.w && legs[0].h.d < a.muzzle + 4) return false;
  for (let k = 1; k < legs.length; k++) {
    const g = legs[k], lo = Math.max(0, g.t), end = Math.min(g.end, dt * MOVE_N, certain);
    if (end <= lo) continue;
    const best = {d2: Infinity, time: 0};
    for (let j = Math.floor(lo / dt); j < MOVE_N && j * dt < end; j++) {
      const t0 = Math.max(lo, j * dt), t1 = Math.min(end, (j + 1) * dt);
      const vx = (path.xs[j + 1] - path.xs[j]) / dt, vy = (path.ys[j + 1] - path.ys[j]) / dt;
      closest(g, t0, t1, path.xs[j] + (t0 - j * dt) * vx, path.ys[j] + (t0 - j * dt) * vy, vx, vy, best);
    }
    if (best.d2 < (rad + Math.min(11, 3 + k * 2 + g.corners * 3)) ** 2) return false;
  }
  return true;
}

function calibrateMuzzle(a, s) {
  const shot = a.fired;
  if (!shot) return;
  a.fired = null;
  // 用刚发射且尚未反弹的己方炮弹反推炮口位置。不同物理帧顺序可差一帧。
  for (const b of s.bullets) {
    if (b.owner !== s.me.id || b.bounces || b.age > a.frames + 1 || b.age < 1) continue;
    const ux = Math.cos(shot.dir), uy = Math.sin(shot.dir);
    if ((b.vx * ux + b.vy * uy) < 0.99 * a.r.shotSpeed) continue;
    const x = b.x - shot.x, y = b.y - shot.y;
    if (Math.abs(x * uy - y * ux) > a.r.speed / a.r.hz + 2) continue;
    const offset = x * ux + y * uy - b.age * a.r.shotSpeed / a.r.hz;
    if (offset > a.r.radius * 0.70 && offset < a.r.radius + 3 * a.r.shell + 5)
      a.muzzle += 0.24 * (offset - a.muzzle);
    break;
  }
}

function decide(state, api) {
  const s = state, me = s.me;
  if (!me || me.alive === false || !s.enemies.length) return {move: 0, fire: false};
  if (!arena || arena.seed !== s.map.seed || s.time < arena.lastTime) arena = setup(s);
  const a = arena, r = a.r;
  a.dt = 1 / r.decisionHz; a.frames = Math.max(1, r.hz * a.dt);
  calibrateMuzzle(a, s);
  a.tick++; a.shotGap += a.dt;
  if (a.foeCount !== s.enemies.length) { a.foeCount = s.enemies.length; a.lastDrop = s.time; }
  if (a.tick % 10 === 0) {
    const stalled = len(me.x - a.anchorX, me.y - a.anchorY) < 12;
    a.stuck = stalled ? a.stuck + 1 : 0;
    if (a.stuck === 2) a.side *= -1;
    a.anchorX = me.x; a.anchorY = me.y;
  }
  const foes = observe(a, s);
  for (const f of foes) f.visible = openLine(a, me.x, me.y, f.e.x, f.e.y, r.shell + r.wall / 2);
  let wp = navigate(a, s, foes);
  if (!wp) {
    const route = api.path(me, foes[0].e);
    wp = route && route[0] || center(a.m, a.navRoot);
    a.waypoint = wp;
  }
  const bins = dangers(a, s, foes);
  if (a.prepare && a.prepare.until >= s.time && s.ammo > 0 && Math.abs(wrap(a.prepare.angle - me.gun)) < 0.22) {
    fillDanger(a, me, bins, ownRay(a, me, me.gun), 0, 0.55, true);
  }
  const path = moveChoices(a, s, foes, wp, bins);
  scan(a, me);
  const q = solutions(a, s, foes);
  let target = q ? q.f : foes[0], aim, fire = false;
  if (q) aim = q.angle;
  else {
    const lead = Math.min(0.7, target.dist / r.shotSpeed);
    aim = Math.atan2(interp(target.ys, lead) - me.y, interp(target.xs, lead) - me.x);
  }
  // 出掩体前先把炮口对向即将打开的射界，避免每次探头都重新转炮塔。
  if (!target.visible && path.move && (!q || Math.abs(wrap(q.angle - me.gun)) > 0.28)) {
    for (let j = 2; j <= 5; j += 3) {
      const t = j * a.dt, x = path.xs[j], y = path.ys[j];
      const lead = t + Math.max(0, len(target.e.x - x, target.e.y - y) - a.muzzle) / r.shotSpeed;
      const ex = interp(target.xs, lead), ey = interp(target.ys, lead);
      if (openLine(a, x, y, ex, ey, r.shell + r.wall / 2)) { aim = Math.atan2(ey - y, ex - x); break; }
    }
  }
  if (s.ammo > 0 && me.cooldown <= 0.001) {
    const legs = ownRay(a, me, me.gun);
    let quality = 0, certain = Infinity, hitFoe = null;
    for (const f of foes) {
      const hit = impact(a, legs, f);
      if (hit.merit > quality) { quality = hit.merit; hitFoe = f; }
      if (foes.length === 1) certain = hit.certain;
    }
    // 仅剩一发时提高门槛，为近身遭遇留弹。
    const threshold = s.ammo === 1 && r.maxShots > 1 ? 0.44 : 0.27;
    if (quality >= threshold) {
      fire = safeReturn(a, legs, path, certain);
      if (fire) {
        // 本周期保持这个经过检验的炮管方向，兼容先转炮塔再开火的物理帧。
        aim = me.gun; target = hitFoe; a.shotGap = 0; a.prepare = null;
        a.fired = {dir: me.gun, x: me.x, y: me.y};
      } else a.prepare = {angle: me.gun, until: s.time + 0.22};
    }
  }
  a.focus = target.e.id; a.lastMove = path.move; a.lastDir = path.dir; a.lastTime = s.time;
  return {heading: path.dir, move: path.move, aim: wrap(aim), fire, target: target.e.id,
    waypoint: {x: wp.x, y: wp.y}};
}

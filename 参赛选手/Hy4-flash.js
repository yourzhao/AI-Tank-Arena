// 破军 · AI 坦克竞技场参赛脚本
// 战略：以「独胜率」为唯一目标。一击必杀规则下，生存是底线，进攻才是胜利来源。
// 核心思想：
//  1) 全弹道时空预测：把场上每颗炮弹（含自己的反弹弹）追踪成带反弹的分段匀速轨迹，
//     按时间片构建危险场，逐帧评估未来约 1 秒内的被弹风险。
//  2) 时空束搜索走位：枚举车身转向×油门，模拟未来轨迹与所有弹道的最小同步距离，
//     在「躲弹 / 靠近攻击位 / 掩体 / 机动性」间取最优，兼顾避弹与持续施压。
//  3) 弹幕压制炮术：对任何对手（包括完美闪避者）持续开火——大量炮弹挤占对手的安全
//     机动方向使其无处可躲；近距用运动拦截解算提前量，远距求一次反弹镜面解打掩体后
//     的目标；开火前校验自身反弹弹风险。
//  4) 目标与选点：优先压制正在瞄准我、装填中、近距暴露的对手；用 A* 在风险场上寻路，
//     选交叉火力位而非死角，装填期仍保持攻击距离持续施压。
// 兼容 QuickJS：同步 decide(state, api)，无依赖，32ms 预算内（实测约 2~9ms）。
"use strict";

var TS_PI = Math.PI;
var TS_TAU = Math.PI * 2;
var TS = {
  sig: "",
  g: null,
  targetId: -1,
  goalCell: -1,
  pathGoal: -1,
  pathCells: null,
  tacCountdown: 0
};
var tsHT = 0, tsHNx = 0, tsHNy = 0, tsHIdx = -1;
var tsCD2 = 0, tsCU = 0;

function ts_clamp(v, lo, hi) { return v < lo ? lo : (v > hi ? hi : v); }
function ts_num(v, fb) { return typeof v === "number" && isFinite(v) ? v : fb; }
function ts_wrap(a) {
  a = (a + TS_PI) % TS_TAU;
  if (a < 0) a += TS_TAU;
  return a - TS_PI;
}

// ---------- 几何：圆头线段墙（与碰撞规则一致的胶囊体） ----------
function ts_cast(g, ox, oy, dx, dy, maxD, rad, skip) {
  var best = maxD + 1e-7, bnx = 0, bny = 0, bidx = -1;
  var ex = ox + dx * maxD, ey = oy + dy * maxD;
  var rl = ox < ex ? ox : ex, rr = ox > ex ? ox : ex;
  var rt = oy < ey ? oy : ey, rb = oy > ey ? oy : ey;
  var walls = g.walls, n = walls.length;
  for (var i = 0; i < n; i++) {
    if (i === skip) continue;
    var w = walls[i];
    var pad = rad + g.half + 0.05;
    if (w.minx > rr + pad || w.maxx < rl - pad || w.miny > rb + pad || w.maxy < rt - pad) continue;
    var rx = ox - w.x1, ry = oy - w.y1;
    var sd = rx * w.nx + ry * w.ny;
    var st = rx * w.tx + ry * w.ty;
    var dn = dx * w.nx + dy * w.ny;
    var dt = dx * w.tx + dy * w.ty;
    if (sd > rad + 1e-9) {
      if (dn < -1e-10) {
        var t1 = (rad - sd) / dn;
        if (t1 >= -1e-7 && t1 < best) {
          var sc1 = st + t1 * dt;
          if (sc1 >= -1e-7 && sc1 <= w.len + 1e-7) {
            best = t1 < 0 ? 0 : t1; bnx = w.nx; bny = w.ny; bidx = i;
          }
        }
      }
    } else if (sd < -rad - 1e-9) {
      if (dn > 1e-10) {
        var t2 = (-rad - sd) / dn;
        if (t2 >= -1e-7 && t2 < best) {
          var sc2 = st + t2 * dt;
          if (sc2 >= -1e-7 && sc2 <= w.len + 1e-7) {
            best = t2 < 0 ? 0 : t2; bnx = -w.nx; bny = -w.ny; bidx = i;
          }
        }
      }
    }
    for (var k = 0; k < 2; k++) {
      var cx = k === 0 ? w.x1 : w.x2, cy = k === 0 ? w.y1 : w.y2;
      var fx = ox - cx, fy = oy - cy;
      var cq = fx * fx + fy * fy - rad * rad;
      if (cq > 1e-9) {
        var bq = fx * dx + fy * dy;
        if (bq < 0) {
          var disc = bq * bq - cq;
          if (disc >= 0) {
            var tc = -bq - Math.sqrt(disc);
            if (tc >= -1e-7 && tc < best) {
              var hx = ox + dx * tc - cx, hy = oy + dy * tc - cy;
              var hl = Math.hypot(hx, hy);
              if (hl > 1e-9) {
                best = tc < 0 ? 0 : tc; bnx = hx / hl; bny = hy / hl; bidx = i;
              }
            }
          }
        }
      } else if (best > 0) {
        var fl = Math.hypot(fx, fy);
        best = 0; bidx = i;
        bnx = fl > 1e-9 ? -fx / fl : 0; bny = fl > 1e-9 ? -fy / fl : 0;
      }
    }
  }
  if (bidx >= 0 && best <= maxD + 1e-6) {
    tsHT = best; tsHNx = bnx; tsHNy = bny; tsHIdx = bidx;
    return true;
  }
  return false;
}

function ts_wallDist2(g, wi, x, y) {
  var w = g.walls[wi];
  var px = x - w.x1, py = y - w.y1;
  var s = px * w.tx + py * w.ty;
  if (s < 0) s = 0; else if (s > w.len) s = w.len;
  var qx = w.x1 + w.tx * s - x, qy = w.y1 + w.ty * s - y;
  return qx * qx + qy * qy;
}

// 返回坦克中心到墙中心线最近距离减去 (半墙厚 + 车体半径)，即可用余量
function ts_clear(g, x, y) {
  if (!(x > -1e6 && x < 1e6 && y > -1e6 && y < 1e6)) return -1;
  var lim = g.tankClearR;
  var col = Math.floor(x / g.cell), row = Math.floor(y / g.cell);
  if (col < 0 || col >= g.cols || row < 0 || row >= g.rows) return -1;
  var edge = x; var q = g.width - x; if (q < edge) edge = q;
  q = y; if (q < edge) edge = q;
  q = g.height - y; if (q < edge) edge = q;
  var best2 = edge * edge;
  var list = g.near[row * g.cols + col];
  for (var i = 0; i < list.length; i++) {
    var d2 = ts_wallDist2(g, list[i], x, y);
    if (d2 < best2) best2 = d2;
  }
  return Math.sqrt(best2) - lim;
}

function ts_lineClear(g, x0, y0, x1, y1, rad) {
  var dx = x1 - x0, dy = y1 - y0;
  var len = Math.hypot(dx, dy);
  if (len < 1e-9) return true;
  return !ts_cast(g, x0, y0, dx / len, dy / len, len, rad, -1);
}

function ts_pointBoxDist(x, y, w) {
  var dx = x < w.minx ? w.minx - x : (x > w.maxx ? x - w.maxx : 0);
  var dy = y < w.miny ? w.miny - y : (y > w.maxy ? y - w.maxy : 0);
  return Math.hypot(dx, dy);
}

function ts_init(state) {
  var mp = state.map, ru = state.rules || {};
  var wallT = ts_num(ru.wall, 6), radius = ts_num(ru.radius, 18), shell = ts_num(ru.shell, 5);
  var raw = mp.walls || [];
  var w0 = raw[0] || [], wl = raw[raw.length - 1] || [];
  var sig = [mp.seed, mp.width, mp.height, mp.cols, mp.rows, raw.length, wallT, radius, shell,
    ru.speed, ru.turn, ru.turret, ru.shotSpeed, ru.reload, ru.bounces, ru.lifetime, ru.hz, ru.decisionHz,
    ru.maxShots, w0.join(","), wl.join(",")].join("|");
  if (TS.g && TS.sig === sig) return TS.g;

  var cols = mp.cols | 0, rows = mp.rows | 0, cell = ts_num(mp.cell, 100);
  var width = ts_num(mp.width, cols * cell), height = ts_num(mp.height, rows * cell);
  var hz = Math.max(1, ts_num(ru.hz, 60));
  var dhz = Math.max(1, ts_num(ru.decisionHz, 10));
  var fpd = Math.max(1, Math.round(hz / dhz));
  var g = {
    cols: cols, rows: rows, cell: cell, width: width, height: height,
    half: wallT / 2, radius: radius, shell: shell,
    tankClearR: wallT / 2 + radius, bulletClearR: wallT / 2 + shell, hitR: radius + shell,
    speed: Math.max(1, ts_num(ru.speed, 112)),
    turn: Math.max(0.1, ts_num(ru.turn, 3.8)),
    turret: Math.max(0.1, ts_num(ru.turret, 6.5)),
    shotSpeed: Math.max(1, ts_num(ru.shotSpeed, 525)),
    reload: Math.max(0.01, ts_num(ru.reload, 0.6)),
    maxShots: Math.max(1, ts_num(ru.maxShots, 4)),
    lifetime: Math.max(0.1, ts_num(ru.lifetime, 6)),
    bounces: Math.max(0, ts_num(ru.bounces, 1) | 0),
    hz: hz, fpd: fpd, decDt: fpd / hz,
    walls: [], near: [], neigh: [], walk: null, deg: null,
    cx: new Float64Array(cols * rows), cy: new Float64Array(cols * rows),
    fieldRisk: new Float64Array(cols * rows)
  };
  var walls = g.walls;
  for (var i = 0; i < raw.length; i++) {
    var r = raw[i];
    if (!r || r.length < 4) continue;
    var x1 = +r[0], y1 = +r[1], x2 = +r[2], y2 = +r[3];
    if (!isFinite(x1) || !isFinite(y1) || !isFinite(x2) || !isFinite(y2)) continue;
    var ddx = x2 - x1, ddy = y2 - y1, len = Math.hypot(ddx, ddy);
    if (len < 1e-6) continue;
    var tx = ddx / len, ty = ddy / len;
    walls.push({
      x1: x1, y1: y1, x2: x2, y2: y2, len: len, tx: tx, ty: ty, nx: -ty, ny: tx,
      minx: Math.min(x1, x2), maxx: Math.max(x1, x2),
      miny: Math.min(y1, y2), maxy: Math.max(y1, y2)
    });
  }
  var nC = cols * rows;
  g.walk = new Uint8Array(nC);
  g.deg = new Uint8Array(nC);
  var graph = mp.graph || [];
  for (var c = 0; c < nC; c++) {
    var col = c % cols, row = (c / cols) | 0;
    g.cx[c] = (col + 0.5) * cell;
    g.cy[c] = (row + 0.5) * cell;
    var nb = graph[c];
    g.neigh[c] = nb && nb.length !== undefined ? nb : [];
    g.near[c] = [];
  }
  var pad = g.tankClearR + 10;
  for (var wi = 0; wi < walls.length; wi++) {
    var w = walls[wi];
    var c0 = Math.max(0, Math.floor((w.minx - pad) / cell));
    var c1 = Math.min(cols - 1, Math.floor((w.maxx + pad) / cell));
    var r0 = Math.max(0, Math.floor((w.miny - pad) / cell));
    var r1 = Math.min(rows - 1, Math.floor((w.maxy + pad) / cell));
    for (var rr = r0; rr <= r1; rr++) {
      for (var cc = c0; cc <= c1; cc++) g.near[rr * cols + cc].push(wi);
    }
  }
  for (var ci = 0; ci < nC; ci++) {
    g.deg[ci] = g.neigh[ci].length;
    if (g.deg[ci] > 0 && ts_clear(g, g.cx[ci], g.cy[ci]) >= 0.2) g.walk[ci] = 1;
  }
  TS.g = g; TS.sig = sig;
  TS.targetId = -1; TS.goalCell = -1; TS.pathGoal = -1; TS.pathCells = null; TS.tacCountdown = 0;
  return g;
}

// ---------- 危险弹道：把每发会伤到自己的炮弹切成 10 个时间片 ----------
function ts_addHaz(slices, ta, tb, x, y, dx, dy, sp, dt, nS, horizon) {
  var cur = ta, end = tb < horizon ? tb : horizon, guard = 0;
  while (cur < end - 1e-9 && guard++ < 10) {
    var k = Math.floor((cur + 1e-8) / dt);
    if (k < 0) k = 0; else if (k >= nS) k = nS - 1;
    var sliceEnd = (k + 1) * dt;
    if (sliceEnd > end) sliceEnd = end;
    var u0 = cur - ta, u1 = sliceEnd - ta;
    slices[k].push({
      x0: x + dx * sp * u0, y0: y + dy * sp * u0,
      x1: x + dx * sp * u1, y1: y + dy * sp * u1,
      t0: cur, t1: sliceEnd
    });
    cur = sliceEnd;
  }
}

function ts_buildHazards(state, g, me, nS) {
  var slices = [], i;
  for (i = 0; i < nS; i++) slices[i] = [];
  var bullets = state.bullets || [];
  var horizon = nS * g.decDt, dt = g.decDt;
  var meId = me.id;
  for (i = 0; i < bullets.length; i++) {
    var b = bullets[i];
    if (!b) continue;
    var x = +b.x, y = +b.y, vx = +b.vx, vy = +b.vy;
    if (!isFinite(x) || !isFinite(y) || !isFinite(vx) || !isFinite(vy)) continue;
    var sp = Math.hypot(vx, vy);
    if (sp < 1e-6) continue;
    var left = g.lifetime - Math.max(0, ts_num(+b.age, 0)) / g.hz;
    if (left <= 1e-6) continue;
    var bounces = Math.max(0, ts_num(+b.bounces, 0) | 0);
    var harmful = b.owner !== meId || bounces > 0;
    var t = 0, guard = 0;
    while (t < horizon - 1e-7 && left > 1e-6 && guard++ < 18) {
      var rem = left < horizon - t ? left : horizon - t;
      var maxDist = sp * rem;
      if (maxDist < 1e-6) break;
      var dirx = vx / sp, diry = vy / sp;
      var hit = ts_cast(g, x, y, dirx, diry, maxDist, g.bulletClearR, -1);
      var travel = hit ? tsHT : maxDist;
      if (travel < 0) travel = 0;
      var dur = travel / sp;
      if (harmful && dur > 1e-7) ts_addHaz(slices, t, t + dur, x, y, dirx, diry, sp, dt, nS, horizon);
      t += dur; left -= dur;
      if (!hit) break;
      var hnx = tsHNx, hny = tsHNy;
      x += dirx * travel; y += diry * travel;
      if (bounces >= g.bounces) break;
      bounces++;
      var dot = vx * hnx + vy * hny;
      vx -= 2 * dot * hnx; vy -= 2 * dot * hny;
      sp = Math.hypot(vx, vy);
      if (sp < 1e-7) break;
      x += (vx / sp) * 0.012; y += (vy / sp) * 0.012;
      if (b.owner === meId) harmful = true;
    }
  }
  return slices;
}

// 预判来袭弹道：对"已上膛/即将上膛且炮口朝向自己、有射界"的敌人，假设我们沿"直奔当前目标点"的
// 最可预测路线全速前进，敌人会对该路线打提前量。束搜索避开这条虚拟弹道 => 敌人上膛时我们自然
// 斜向/切向逼近（不沿瞄准线硬冲），敌人装填时再直线压上。虚拟弹道锚定在目标点上而非当前速度，
// 因此不会每个决策追着自己跑。
function ts_addAnticipated(state, g, me, slices, nS, goal) {
  var enemies = state.enemies || [], bullets = state.bullets || [];
  var dt = g.decDt, horizon = nS * dt, s = g.shotSpeed;
  var mx = +me.x, my = +me.y;
  if (!isFinite(mx) || !isFinite(my)) return;
  var gx = goal ? +goal.x : NaN, gy = goal ? +goal.y : NaN;
  var gdist = isFinite(gx) && isFinite(gy) ? Math.hypot(gx - mx, gy - my) : 0;
  var ux = 0, uy = 0, assumedV = 0;
  if (gdist > 6) { ux = (gx - mx) / gdist; uy = (gy - my) / gdist; assumedV = g.speed; }
  var cnt = Object.create(null), i;
  for (i = 0; i < bullets.length; i++) { var o = bullets[i] && bullets[i].owner; cnt[o] = (cnt[o] || 0) + 1; }
  for (i = 0; i < enemies.length; i++) {
    var e = enemies[i];
    if (!e || e.id === me.id) continue;
    if ((cnt[e.id] || 0) >= g.maxShots) continue;
    var ex = +e.x, ey = +e.y, evx = ts_num(+e.vx, 0), evy = ts_num(+e.vy, 0);
    if (!isFinite(ex) || !isFinite(ey)) continue;
    var dm = Math.hypot(mx - ex, my - ey);
    if (dm < 30 || dm > s * (horizon - 0.08)) continue;
    if (!ts_lineClear(g, ex, ey, mx, my, g.bulletClearR)) continue;
    var ecd = Math.max(0, ts_num(+e.cooldown, 0));
    if (ecd > (TS.breakT === undefined ? 0.3 : TS.breakT)) continue;
    var eg = ts_num(+e.gun, ts_num(+e.dir, 0));
    var angToMe = Math.atan2(my - ey, mx - ex);
    var err = Math.abs(ts_wrap(angToMe - eg));
    if (err > 1.0) continue;
    var tf = ecd > err / g.turret ? ecd : err / g.turret;
    tf += 0.06;
    if (tf > horizon - 0.1) continue;
    var fx = ex + evx * tf, fy = ey + evy * tf;
    if (!ts_clear(g, fx, fy)) { fx = ex; fy = ey; }
    var px = mx, py = my, dirx = 0, diry = 0, dist = 0, k, ld = 0;
    for (k = 0; k < 3; k++) {
      var tf2 = Math.hypot(px - fx, py - fy) / s;
      ld = assumedV * (tf + tf2);
      if (ld > gdist) ld = gdist;
      px = mx + ux * ld; py = my + uy * ld;
      dirx = px - fx; diry = py - fy;
      dist = Math.hypot(dirx, diry);
      if (dist < 1e-6) break;
      dirx /= dist; diry /= dist;
    }
    if (dist < 1e-6) continue;
    if (!ts_lineClear(g, fx, fy, fx + dirx * (dist + 4), fy + diry * (dist + 4), g.bulletClearR)) continue;
    var dur = (dist + 45) / s;
    if (tf + dur > horizon) dur = horizon - tf;
    if (dur > 0.02) ts_addHaz(slices, tf, tf + dur, fx, fy, dirx, diry, s, dt, nS, horizon);
  }
}

function ts_ptSegD2(px, py, ax, ay, bx, by) {
  var dx = bx - ax, dy = by - ay, l2 = dx * dx + dy * dy;
  var t = l2 > 1e-12 ? ((px - ax) * dx + (py - ay) * dy) / l2 : 0;
  if (t < 0) t = 0; else if (t > 1) t = 1;
  var qx = ax + dx * t - px, qy = ay + dy * t - py;
  return qx * qx + qy * qy;
}

function ts_segSegD2(ax, ay, bx, by, cx, cy, dx, dy) {
  var r1x = bx - ax, r1y = by - ay, r2x = dx - cx, r2y = dy - cy;
  var den = r1x * r2y - r1y * r2x;
  if (den > 1e-10 || den < -1e-10) {
    var acx = cx - ax, acy = cy - ay;
    var t = (acx * r2y - acy * r2x) / den;
    var u = (acx * r1y - acy * r1x) / den;
    if (t >= 0 && t <= 1 && u >= 0 && u <= 1) return 0;
  }
  var m = ts_ptSegD2(ax, ay, cx, cy, dx, dy);
  var q = ts_ptSegD2(bx, by, cx, cy, dx, dy); if (q < m) m = q;
  q = ts_ptSegD2(cx, cy, ax, ay, bx, by); if (q < m) m = q;
  q = ts_ptSegD2(dx, dy, ax, ay, bx, by); if (q < m) m = q;
  return m;
}

// 同步时间最小距离：A 沿 a0->a1 在 [at0,at1] 匀速，B 沿 b0->b1 在 [bt0,bt1] 匀速
function ts_syncDist2(ax, ay, bx, by, at0, at1, cx, cy, dx, dy, ct0, ct1) {
  var a = at0 > ct0 ? at0 : ct0, b = at1 < ct1 ? at1 : ct1;
  if (b <= a) return Infinity;
  var ad = at1 - at0, cd = ct1 - ct0;
  var invA = ad > 1e-9 ? 1 / ad : 0, invC = cd > 1e-9 ? 1 / cd : 0;
  var vax = (bx - ax) * invA, vay = (by - ay) * invA;
  var vcx = (dx - cx) * invC, vcy = (dy - cy) * invC;
  var fa = (a - at0) * invA, fc = (a - ct0) * invC;
  var px = ax + (bx - ax) * fa - cx - (dx - cx) * fc;
  var py = ay + (by - ay) * fa - cy - (dy - cy) * fc;
  var vx = vax - vcx, vy = vay - vcy;
  var vv = vx * vx + vy * vy;
  var t = vv > 1e-12 ? -(px * vx + py * vy) / vv : 0;
  var dur = b - a;
  if (t < 0) t = 0; else if (t > dur) t = dur;
  px += vx * t; py += vy * t;
  return px * px + py * py;
}

function ts_pointHazLevel(hazards, upto, x, y, hitR) {
  var hard2 = (hitR + 7) * (hitR + 7), soft2 = (hitR + 30) * (hitR + 30);
  var lvl = 0, lim = hitR + 34;
  for (var s = 0; s < upto && s < hazards.length; s++) {
    var hs = hazards[s];
    for (var i = 0; i < hs.length; i++) {
      var h = hs[i];
      if (x < (h.x0 < h.x1 ? h.x0 : h.x1) - lim || x > (h.x0 > h.x1 ? h.x0 : h.x1) + lim ||
          y < (h.y0 < h.y1 ? h.y0 : h.y1) - lim || y > (h.y0 > h.y1 ? h.y0 : h.y1) + lim) continue;
      var d2 = ts_ptSegD2(x, y, h.x0, h.y0, h.x1, h.y1);
      if (d2 < hard2) return 2;
      if (d2 < soft2) lvl = 1;
    }
  }
  return lvl;
}

// ---------- 战术层：目标 + 掩体攻击格 ----------
function ts_aimingAt(e, me) {
  var gx = e.gun;
  if (typeof gx !== "number" || !isFinite(gx)) return false;
  var a = Math.atan2(me.y - e.y, me.x - e.x);
  return Math.abs(ts_wrap(a - gx)) < 0.4;
}

function ts_planTactical(state, g, me, enemies, hazards) {
  var nC = g.cols * g.rows, nE = enemies.length, nS = hazards.length;
  var vis = new Uint8Array(nC * nE);
  var risk = new Float64Array(nC);
  var ex = [], ey = [], visMe = new Uint8Array(nE), tp = [], fin = new Uint8Array(nE);
  var i, j, c;
  var shotsBy = Object.create(null);
  var bullets = state.bullets || [];
  for (i = 0; i < bullets.length; i++) {
    var own = bullets[i].owner;
    shotsBy[own] = (shotsBy[own] || 0) + 1;
  }
  var reloading = ts_num(+me.cooldown, 0) > 0.15 || ts_num(state.ammo, 1) <= 0;
  for (i = 0; i < nE; i++) {
    var e = enemies[i];
    ex[i] = +e.x; ey[i] = +e.y;
    visMe[i] = ts_lineClear(g, me.x, me.y, ex[i], ey[i], g.bulletClearR + 0.6) ? 1 : 0;
    var dm = Math.hypot(ex[i] - me.x, ey[i] - me.y);
    var aimAtMe = ts_aimingAt(e, me);
    var gunErr = me.gun != null ? Math.abs(ts_wrap(Math.atan2(ey[i] - me.y, ex[i] - me.x) - me.gun)) : 9;
    var p = 22 - 0.035 * dm;
    if (visMe[i]) p += 15;
    if (aimAtMe) p += 22;
    var cd = ts_num(+e.cooldown, 0);
    if (cd > g.reload * 0.45) p += 8;
    var ammo = g.maxShots - (shotsBy[e.id] || 0);
    if (ammo <= 1) p += 10;
    var esp = Math.hypot(ts_num(+e.vx, 0), ts_num(+e.vy, 0));
    if (esp < 18) p += 8;
    if (e.id === TS.targetId) p += 14;
    if (dm > 560) p -= 20;
    p += Math.min(3, Math.max(0, ts_num(+e.kills, 0))) * 3;
    tp.push(p);
    // 猎杀窗口：仅对会闪避的对手启用（贴近到必中区）；普通对手保持 250px 预判射击环
    if (false) fin[i] = 1;
  }
  var bestTotal = -1e18, bestT = -1, bestC = -1;
  var hazUp = nS < 6 ? nS : 6;
  for (c = 0; c < nC; c++) {
    if (!g.walk[c]) continue;
    var cx = g.cx[c], cy = g.cy[c];
    var dMe = Math.hypot(cx - me.x, cy - me.y);
    var sumVis = 0, prox = 0, base = c * nE;
    for (i = 0; i < nE; i++) {
      var d = Math.hypot(cx - ex[i], cy - ey[i]);
      if (ts_lineClear(g, cx, cy, ex[i], ey[i], g.bulletClearR + 0.6)) {
        vis[base + i] = 1;
        sumVis += 96 + 76 / (1 + d * d / 28900);
      }
      if (d < 155) prox += 22 * (155 - d) / 155;
    }
    var deg = g.deg[c];
    var haz = ts_pointHazLevel(hazards, hazUp, cx, cy, g.hitR);
    risk[c] = sumVis + prox + (deg <= 1 ? 25 : 0) + (haz === 2 ? 80 : (haz === 1 ? 22 : 0));
    var travel = -0.055 * dMe;
    var degBonus = deg <= 1 ? -36 : (deg >= 3 ? 4 : 0);
    var hzCell = haz === 2 ? -130 : (haz === 1 ? -45 : 0);
    var hyst = c === TS.goalCell ? 26 : 0;
    for (var t = 0; t < nE; t++) {
      var dT = Math.hypot(cx - ex[t], cy - ey[t]);
      var vT = vis[base + t];
      var finT = fin[t];
      var off;
      if (vT) {
        if (finT) {
          off = 104 - 0.36 * Math.abs(dT - 80) - 0.07 * Math.max(0, dT - 430);
        } else {
          off = 94 - 0.27 * Math.abs(dT - 250) - 0.07 * Math.max(0, dT - 430);
          if (reloading) off -= 150;
        }
      } else {
        off = -10 - 0.22 * dT;
        if (finT) off += 40;
      }
      var wt = vT ? (96 + 76 / (1 + dT * dT / 28900)) : 0;
      var expo = sumVis - wt;
      if (vT && dT < 170) expo += (finT ? 6 : 24) * (170 - dT) / 170;
      var total = off - expo - prox + travel + degBonus + hzCell + hyst + tp[t];
      if (dT < 150) total -= (150 - dT) * (finT ? 0.12 : 0.7);
      if (dT < 75) total -= finT ? 0 : 80;
      if (finT && dT < 36) total -= (36 - dT) * 1.2;
      if (total > bestTotal) { bestTotal = total; bestT = t; bestC = c; }
    }
  }
  if (bestC < 0) {
    bestT = 0; bestC = ts_cellOf(g, me.x, me.y);
    if (!g.walk[bestC]) {
      var bestD = 1e18;
      for (c = 0; c < nC; c++) {
        if (!g.walk[c]) continue;
        var dd = Math.hypot(g.cx[c] - me.x, g.cy[c] - me.y);
        if (dd < bestD) { bestD = dd; bestC = c; }
      }
    }
  }
  TS.targetId = enemies[bestT].id;
  TS.goalCell = bestC;
  g.fieldRisk = risk;
}

function ts_cellOf(g, x, y) {
  var col = Math.floor(x / g.cell), row = Math.floor(y / g.cell);
  if (col < 0) col = 0; else if (col >= g.cols) col = g.cols - 1;
  if (row < 0) row = 0; else if (row >= g.rows) row = g.rows - 1;
  return row * g.cols + col;
}

function ts_heur(a, b, cols) {
  var ac = a % cols, ar = (a / cols) | 0, bc = b % cols, br = (b / cols) | 0;
  var dc = Math.abs(ac - bc), dr = Math.abs(ar - br);
  return Math.max(dc, dr) + 0.4142 * Math.min(dc, dr);
}

function ts_astar(g, start, goal, risk) {
  var n = g.cols * g.rows;
  if (start === goal) return [goal];
  var maxRep = n * 6 + 40;
  var gs = new Float64Array(n); gs.fill(1e18);
  var fs = new Float64Array(n); fs.fill(1e18);
  var came = new Int32Array(n); came.fill(-1);
  var closed = new Uint8Array(n);
  var open = [start];
  gs[start] = 0; fs[start] = ts_heur(start, goal, g.cols);
  var guard = 0;
  while (open.length && guard++ < maxRep) {
    var bi = 0, bf = fs[open[0]];
    for (var q = 1; q < open.length; q++) {
      var fq = fs[open[q]];
      if (fq < bf) { bf = fq; bi = q; }
    }
    var cur = open[bi];
    open[bi] = open[open.length - 1]; open.pop();
    if (cur === goal) {
      var path = [], k = goal, cnt = 0;
      while (k >= 0 && cnt++ < n + 2) {
        path.push(k);
        if (k === start) break;
        k = came[k];
      }
      path.reverse();
      return path;
    }
    if (closed[cur]) continue;
    closed[cur] = 1;
    var nb = g.neigh[cur];
    for (var i = 0; i < nb.length; i++) {
      var v = nb[i] | 0;
      if (v < 0 || v >= n || closed[v] || !g.walk[v]) continue;
      var step = 1 + 0.003 * risk[v];
      var ng = gs[cur] + step;
      if (ng < gs[v]) {
        gs[v] = ng; came[v] = cur; fs[v] = ng + ts_heur(v, goal, g.cols);
        open.push(v);
      }
    }
  }
  return null;
}

function ts_pickWaypoint(g, api, me) {
  var path = TS.pathCells;
  if (!path || !path.length) return { x: me.x, y: me.y };
  var chosen = path[0];
  for (var k = path.length - 1; k >= 0; k--) {
    var ci = path[k];
    if (ci < 0) continue;
    var x = g.cx[ci], y = g.cy[ci];
    if (Math.hypot(x - me.x, y - me.y) < 2) { chosen = ci; break; }
    if (ts_lineClear(g, me.x, me.y, x, y, g.tankClearR + 2.2)) {
      var ok = true;
      if (api && typeof api.clear === "function") {
        try { ok = api.clear(me, { x: x, y: y }, g.radius + 2.2); } catch (err) { ok = true; }
      }
      if (ok) { chosen = ci; break; }
    }
  }
  return { x: g.cx[chosen], y: g.cy[chosen] };
}

// 威胁锥：已上膛/即将上膛且有射界的敌人，其"预判提前量射击"要求我方速度方向偏离瞄准线。
// 返回 [phiMin, phiMax]（弧度，速度方向与"指向敌人"方向的夹角安全范围），null 表示无约束。
function ts_coneBand(dd) {
  if (dd >= 620) return null;
  if (dd < 114) return null; // 特殊：整段禁止（见 ts_beam）
  if (dd < 135) return [0.785, 2.10];
  if (dd < 155) return [0.785, 2.36];
  if (dd < 175) return [0.52, 2.36];
  if (dd < 215) return [0.34, 2.44];
  if (dd < 245) return [0.26, 2.62];
  if (dd < 300) return [0.20, 2.62];
  if (dd < 380) return [0.14, 2.79];
  if (dd < 500) return [0.10, 2.88];
  return [0.08, 2.97];
}

function ts_buildCones(state, g, me, enemies) {
  var out = [], mx = +me.x, my = +me.y, i;
  if (!isFinite(mx) || !isFinite(my)) return out;
  var bullets = state.bullets || [];
  var cnt = Object.create(null);
  for (i = 0; i < bullets.length; i++) { var o = bullets[i] && bullets[i].owner; cnt[o] = (cnt[o] || 0) + 1; }
  for (i = 0; i < enemies.length; i++) {
    var e = enemies[i];
    if (!e || e.id === me.id) continue;
    if ((cnt[e.id] || 0) >= g.maxShots) continue;
    var ex = +e.x, ey = +e.y;
    if (!isFinite(ex) || !isFinite(ey)) continue;
    var dm = Math.hypot(mx - ex, my - ey);
    if (dm > 620) continue;
    if (!ts_lineClear(g, ex, ey, mx, my, g.bulletClearR)) continue;
    var ecd = Math.max(0, ts_num(+e.cooldown, 0));
    var eg = ts_num(+e.gun, ts_num(+e.dir, 0));
    var err = Math.abs(ts_wrap(Math.atan2(my - ey, mx - ex) - eg));
    var tF = ecd > err / g.turret ? ecd : err / g.turret;
    if (tF > 1.2) continue;
    out.push({ x: ex, y: ey, vx: ts_num(+e.vx, 0), vy: ts_num(+e.vy, 0), tF: tF });
  }
  return out;
}

// ---------- 运动层：时空束搜索 ----------
function ts_beam(g, me, hazards, goal, risk, cones) {
  var nS = hazards.length;
  var decDt = g.decDt, turnMax = g.turn * decDt, stepMove = g.speed * decDt;
  var hitR = g.hitR + 2.5, HARD = 6.0, SOFT = 34.0;
  var goalW = 1.4, K = 9;
  var nCone = cones ? cones.length : 0;
  var turns = [-1, -0.42, 0, 0.42, 1];
  var moves = [-1, 0, 1];
  var beam = [{ x: me.x, y: me.y, dir: me.dir, sc: 0, ft: 0, fm: 0 }];
  var perStepGoal = goalW / nS;
  var i, d, ti, mi, bi, hi;
  for (d = 0; d < nS; d++) {
    var hs = hazards[d], cand = [];
    for (bi = 0; bi < beam.length; bi++) {
      var nd = beam[bi];
      for (ti = 0; ti < turns.length; ti++) {
        var tr = turns[ti];
        var des = nd.dir + tr * turnMax;
        for (mi = 0; mi < moves.length; mi++) {
          var th = moves[mi];
          var x = nd.x, y = nd.y, dir = nd.dir;
          var p0x = x, p0y = y, p1x = x, p1y = y, p2x = x, p2y = y;
          var wallCost = 0, colPen = 0;
          for (var sub = 0; sub < 2; sub++) {
            var ddf = ts_wrap(des - dir), mrot = turnMax * 0.5;
            if (ddf > mrot) ddf = mrot; else if (ddf < -mrot) ddf = -mrot;
            dir += ddf;
            var mvx = Math.cos(dir) * th * stepMove * 0.5;
            var mvy = Math.sin(dir) * th * stepMove * 0.5;
            var nx = x + mvx, ny = y + mvy;
            var cl = ts_clear(g, nx, ny);
            if (cl >= 0) { x = nx; y = ny; }
            else {
              var clx = ts_clear(g, x + mvx, y);
              if (clx >= 0) { x += mvx; colPen -= 25; cl = clx; }
              else {
                var cly = ts_clear(g, x, y + mvy);
                if (cly >= 0) { y += mvy; colPen -= 25; cl = cly; }
                else { colPen -= 50; cl = 0; }
              }
            }
            if (cl < 5) wallCost -= (5 - cl) * 5;
            if (sub === 0) { p1x = x; p1y = y; }
            else { p2x = x; p2y = y; }
          }
          var hpen = 0;
          if (hs.length) {
            var sd0 = d * decDt, sd1 = sd0 + decDt, hm = sd0 + decDt * 0.5;
            for (hi = 0; hi < hs.length; hi++) {
              var h = hs[hi];
              var hminx = h.x0 < h.x1 ? h.x0 : h.x1, hmaxx = h.x0 > h.x1 ? h.x0 : h.x1;
              var hminy = h.y0 < h.y1 ? h.y0 : h.y1, hmaxy = h.y0 > h.y1 ? h.y0 : h.y1;
              var tminx = p0x < p1x ? p0x : p1x; if (p2x < tminx) tminx = p2x;
              var tmaxx = p0x > p1x ? p0x : p1x; if (p2x > tmaxx) tmaxx = p2x;
              var tminy = p0y < p1y ? p0y : p1y; if (p2y < tminy) tminy = p2y;
              var tmaxy = p0y > p1y ? p0y : p1y; if (p2y > tmaxy) tmaxy = p2y;
              var lim = SOFT + hitR + 1;
              if (tmaxx + lim < hminx || tminx - lim > hmaxx || tmaxy + lim < hminy || tminy - lim > hmaxy) continue;
              var d2 = ts_syncDist2(p0x, p0y, p1x, p1y, sd0, hm, h.x0, h.y0, h.x1, h.y1, h.t0, h.t1);
              var d2b = ts_syncDist2(p1x, p1y, p2x, p2y, hm, sd1, h.x0, h.y0, h.x1, h.y1, h.t0, h.t1);
              if (d2b < d2) d2 = d2b;
              if (d2 === Infinity) continue;
              var clr = Math.sqrt(d2) - hitR;
              if (clr < HARD) hpen += 80000 + (HARD - clr) * 8000;
              else if (clr < SOFT) {
                var u = (SOFT - clr) / (SOFT - HARD);
                hpen += 300 * u * u + 36 * u;
              }
            }
          }
          var cpen = 0;
          if (nCone) {
            var tEnd = (d + 1) * decDt, vdir = th < 0 ? dir + TS_PI : dir;
            for (var ci = 0; ci < nCone; ci++) {
              var cn = cones[ci];
              if (tEnd < cn.tF - 0.03) continue;
              var etx = cn.x + cn.vx * (tEnd < 0.5 ? tEnd : 0.5);
              var ety = cn.y + cn.vy * (tEnd < 0.5 ? tEnd : 0.5);
              var ddx = x - etx, ddy = y - ety;
              var dd = Math.hypot(ddx, ddy);
              if (dd >= 620) continue;
              if (dd < 114) {
                // 过近：任何速度都可能被击中，但静止最糟；给软惩罚并倾向向外/切向
                var u0 = (114 - dd) / 114;
                cpen += th === 0 ? (50000 + u0 * 50000) : (50000 + u0 * 50000);
                continue;
              }
              var band = ts_coneBand(dd);
              var phi = th === 0 ? 0 : Math.abs(ts_wrap(vdir - Math.atan2(-ddy, -ddx)));
              var viol = phi < band[0] ? band[0] - phi : (phi > band[1] ? phi - band[1] : 0);
              if (viol > 0) {
                var uu = viol / band[0]; if (uu > 1) uu = 1;
                cpen += (uu > 0.45 ? 30000 : 0) + 600 * uu * uu + 80 * uu;
              }
            }
          }
          var gd = Math.hypot(x - goal.x, y - goal.y);
          var cc = Math.floor(x / g.cell), rr = Math.floor(y / g.cell);
          if (cc < 0) cc = 0; else if (cc >= g.cols) cc = g.cols - 1;
          if (rr < 0) rr = 0; else if (rr >= g.rows) rr = g.rows - 1;
          var cellRisk = risk[rr * g.cols + cc];
          var sc = nd.sc - hpen - cpen + colPen + wallCost - perStepGoal * gd - 0.028 * cellRisk - 0.6 * Math.abs(tr);
          if (d === nS - 1) sc -= 0.9 * goalW * gd;
          cand.push({
            x: x, y: y, dir: dir, sc: sc,
            ft: d === 0 ? tr : nd.ft, fm: d === 0 ? th : nd.fm
          });
        }
      }
    }
    cand.sort(function (a, b) { return b.sc - a.sc; });
    var next = [], seen = Object.create(null), rseen = Object.create(null);
    for (i = 0; i < cand.length && next.length < K; i++) {
      var q = cand[i];
      var key = Math.round(q.x / 16) + "," + Math.round(q.y / 16);
      if (seen[key]) continue;
      seen[key] = 1; rseen[q.ft + "," + q.fm] = 1; next.push(q);
    }
    for (i = 0; i < cand.length && next.length < 24; i++) {
      var q2 = cand[i];
      var rk = q2.ft + "," + q2.fm;
      if (rseen[rk]) continue;
      rseen[rk] = 1;
      next.push(q2);
    }
    if (!next.length) next = cand.slice(0, K);
    beam = next;
  }
  var best = beam[0];
  return { heading: ts_wrap(me.dir + best.ft * turnMax), move: best.fm };
}

function ts_fastSteer(g, me, goal) {
  var dx = goal.x - me.x, dy = goal.y - me.y;
  var dist = Math.hypot(dx, dy);
  if (dist < 2) return { heading: me.dir, move: 0 };
  var des = Math.atan2(dy, dx);
  var diff = Math.abs(ts_wrap(des - me.dir));
  var mv = diff > 2.0 ? 0.12 : (diff > 1.0 ? 0.45 : 1);
  if (dist < 22 && diff < 0.8) mv = Math.min(mv, Math.max(0.35, dist / 18));
  return { heading: des, move: mv };
}

// 猎杀目标点：已上膛且对近距目标有车体级视线时，直接逼近目标的预判位置（细粒度，突破 100px 格点限制）
function ts_huntGoal(state, g, me, enemies) {
  if (TS.hunterOff) return null;
  var ammo = ts_num(state.ammo, 1);
  var cd = ts_num(+me.cooldown, 0);
  if (ammo <= 0 || cd > 0.15) return null;
  var tgt = null, best = 1e18, i;
  for (i = 0; i < enemies.length; i++) {
    var e = enemies[i];
    var d = Math.hypot(e.x - me.x, e.y - me.y);
    if (e.id === TS.targetId) { tgt = e; best = d; break; }
    if (d < best) { best = d; tgt = e; }
  }
  if (!tgt) return null;
  if (!ts_isDodger(tgt.id)) return null;
  var dm = Math.hypot(tgt.x - me.x, tgt.y - me.y);
  if (dm < 26 || dm > 520) return null;
  if (!ts_lineClear(g, me.x, me.y, +tgt.x, +tgt.y, g.tankClearR - 1.5)) return null;
  var vx = ts_num(+tgt.vx, 0), vy = ts_num(+tgt.vy, 0);
  var lead = dm > 200 ? 0.22 : 0.12;
  var tx = +tgt.x + vx * lead, ty = +tgt.y + vy * lead;
  if (!ts_clear(g, tx, ty) || !ts_lineClear(g, me.x, me.y, tx, ty, g.tankClearR - 1.5)) { tx = +tgt.x; ty = +tgt.y; }
  return { x: tx, y: ty };
}

function ts_chooseMove(g, me, hazards, goal, cones) {
  var any = false;
  for (var i = 0; i < hazards.length; i++) {
    if (hazards[i].length) { any = true; break; }
  }
  if (!any && !(cones && cones.length)) return ts_fastSteer(g, me, goal);
  return ts_beam(g, me, hazards, goal, g.fieldRisk, cones);
}

// ---------- 炮术：运动预测、弹道模拟、反弹镜面解 ----------
function ts_buildInfos(g, enemies) {
  var infos = [];
  for (var i = 0; i < enemies.length; i++) {
    var e = enemies[i];
    if (!e || e.alive === false) continue;
    var x = +e.x, y = +e.y, vx = ts_num(+e.vx, 0), vy = ts_num(+e.vy, 0);
    if (!isFinite(x) || !isFinite(y)) continue;
    var sp = Math.hypot(vx, vy), maxSp = g.speed * 1.08;
    if (sp > maxSp) { vx *= maxSp / sp; vy *= maxSp / sp; sp = maxSp; }
    if (sp < 5) { vx = 0; vy = 0; sp = 0; }
    var tStop, stopX, stopY;
    if (sp > 5) {
      var dx = vx / sp, dy = vy / sp;
      if (ts_cast(g, x, y, dx, dy, sp * 2.2, g.tankClearR + 1.2, -1)) {
        var d = tsHT - 0.5; if (d < 0) d = 0;
        tStop = d / sp; stopX = x + dx * d; stopY = y + dy * d;
      } else {
        tStop = 1e9; stopX = x; stopY = y;
      }
    } else { tStop = 0; stopX = x; stopY = y; }
    infos.push({ e: e, x: x, y: y, vx: vx, vy: vy, sp: sp, tStop: tStop, stopX: stopX, stopY: stopY });
  }
  return infos;
}

function ts_predictLead(ei, tf, me, s) {
  var rx = ei.x + ei.vx * tf - me.x, ry = ei.y + ei.vy * tf - me.y;
  var vr = ei.vx * ei.vx + ei.vy * ei.vy;
  var a = vr - s * s, b = 2 * (rx * ei.vx + ry * ei.vy), c = rx * rx + ry * ry;
  var disc = b * b - 4 * a * c, fl = -1;
  if (a < -1e-9 && disc >= 0) fl = (-b - Math.sqrt(disc)) / (2 * a);
  if (!(fl > 0)) fl = Math.sqrt(c) / s;
  if (tf + fl <= ei.tStop + 1e-6) {
    var lead = tf + fl;
    return { x: ei.x + ei.vx * lead, y: ei.y + ei.vy * lead, flight: fl, total: lead };
  }
  var flight = Math.sqrt(c) / s;
  var l2 = Math.min(tf + flight, ei.tStop);
  var tx = ei.x + ei.vx * l2, ty = ei.y + ei.vy * l2;
  for (var k = 0; k < 4; k++) {
    flight = Math.hypot(tx - me.x, ty - me.y) / s;
    l2 = Math.min(tf + flight, ei.tStop);
    tx = ei.x + ei.vx * l2; ty = ei.y + ei.vy * l2;
  }
  return { x: tx, y: ty, flight: flight, total: tf + flight };
}

function ts_closestOnEnemy(x, y, vx, vy, dur, tf, tBase, ei) {
  var best = 1e30, bu = 0;
  var uStop = ei.tStop > 1e8 ? dur + 1e6 : (ei.tStop - (tf + tBase));
  var bA = uStop > dur ? dur : (uStop > 0 ? uStop : 0);
  if (bA > 1e-9) {
    var absA = tf + tBase;
    var leadA = absA < ei.tStop ? absA : ei.tStop;
    var tx = ei.x + ei.vx * leadA, ty = ei.y + ei.vy * leadA;
    var rx = x - tx, ry = y - ty;
    var rvx = vx - ei.vx, rvy = vy - ei.vy;
    var rv2 = rvx * rvx + rvy * rvy;
    var u = rv2 > 1e-9 ? -(rx * rvx + ry * rvy) / rv2 : 0;
    if (u < 0) u = 0; else if (u > bA) u = bA;
    var qx = rx + rvx * u, qy = ry + rvy * u;
    var d2 = qx * qx + qy * qy;
    if (d2 < best) { best = d2; bu = u; }
  }
  var aB = uStop > 0 ? uStop : 0;
  if (dur > aB + 1e-9) {
    var sx = ei.stopX, sy = ei.stopY;
    var bx = x + vx * aB, by = y + vy * aB;
    var rx2 = bx - sx, ry2 = by - sy;
    var v2 = vx * vx + vy * vy, len = dur - aB;
    var w = v2 > 1e-9 ? -(rx2 * vx + ry2 * vy) / v2 : 0;
    if (w < 0) w = 0; else if (w > len) w = len;
    var qx2 = rx2 + vx * w, qy2 = ry2 + vy * w;
    var d22 = qx2 * qx2 + qy2 * qy2;
    if (d22 < best) { best = d22; bu = aB + w; }
  }
  tsCD2 = best; tsCU = bu;
}

function ts_evalShot(g, me, ang, tf, infos, maxTime) {
  var s = g.shotSpeed, hitR = g.hitR;
  var x = me.x, y = me.y;
  var dx = Math.cos(ang), dy = Math.sin(ang), vx = dx * s, vy = dy * s;
  var bounces = 0, t = 0, guard = 0;
  var life = Math.min(g.lifetime, maxTime || g.lifetime);
  var hitIdx = -1, hitT = 1e9, hitD2 = 1e18, hitB = 0, minD2 = 1e18, selfRisk = false;
  var meX = me.x, meY = me.y, hitR2 = hitR * hitR;
  while (t < life - 1e-7 && guard++ < 14) {
    var rem = life - t, maxDist = s * rem;
    var wallHit = ts_cast(g, x, y, dx, dy, maxDist, g.bulletClearR, -1);
    var travel = wallHit ? tsHT : maxDist;
    var dur = travel / s;
    var anyHit = false;
    if (dur > 1e-9) {
      for (var i = 0; i < infos.length; i++) {
        var ei = infos[i];
        ts_closestOnEnemy(x, y, vx, vy, dur, tf, t, ei);
        var d2 = tsCD2, u = tsCU;
        if (d2 < minD2) minD2 = d2;
        if (d2 <= hitR2) {
          var absT = tf + t + u;
          if (absT < hitT - 1e-9 || (Math.abs(absT - hitT) <= 1e-9 && d2 < hitD2)) {
            hitT = absT; hitIdx = i; hitD2 = d2; hitB = bounces; anyHit = true;
          }
        }
      }
    }
    if (bounces > 0 && dur > 1e-9) {
      var ex = x + vx * dur, ey = y + vy * dur;
      if (ts_ptSegD2(meX, meY, x, y, ex, ey) < 46 * 46) selfRisk = true;
    }
    if (anyHit) {
      return { hit: hitIdx, hitT: hitT, hitMiss: Math.sqrt(hitD2), bounces: hitB, selfRisk: selfRisk, minMiss: Math.sqrt(minD2) };
    }
    t += dur;
    if (!wallHit) break;
    var nx = tsHNx, ny = tsHNy;
    x += dx * travel; y += dy * travel;
    if (bounces >= g.bounces) break;
    bounces++;
    var dot = vx * nx + vy * ny;
    vx -= 2 * dot * nx; vy -= 2 * dot * ny;
    var nsp = Math.hypot(vx, vy);
    if (!(nsp > 1e-7)) break;
    dx = vx / nsp; dy = vy / nsp;
    x += dx * 0.012; y += dy * 0.012;
  }
  return { hit: -1, hitT: 1e9, hitMiss: 1e9, bounces: 0, selfRisk: selfRisk, minMiss: Math.sqrt(minD2) };
}

function ts_confidence(g, ev, infos, tf) {
  var ei = infos[ev.hit];
  var total = ev.hitT, flight = Math.max(0, total - tf);
  var p;
  if (ei.sp < 8) p = 1;
  else {
    var unc = ei.sp * total * 0.55 + 4 * flight;
    p = g.hitR / (g.hitR + 0.6 * unc);
  }
  if (ev.bounces === 1) p *= 0.9; else if (ev.bounces > 1) p *= 0.78;
  if (total > 0.6) p *= Math.max(0.22, 1 - (total - 0.6) * 0.55);
  return p < 0 ? 0 : (p > 1 ? 1 : p);
}

function ts_addCand(out, ev, aim, g, me, infos, tf) {
  var p = ts_confidence(g, ev, infos, tf);
  var flight = Math.max(0, ev.hitT - tf);
  var he = infos[ev.hit], e = he.e;
  var d = Math.hypot(e.x - me.x, e.y - me.y);
  var sc = p * 100 - flight * 30 - ev.bounces * 18 + 18 - 0.02 * d;
  if (ts_aimingAt(e, me)) sc += 22;
  if (ts_num(+e.cooldown, 0) > g.reload * 0.45) sc += 7;
  if (e.id === TS.targetId) sc += 10;
  if (he.sp < 15) sc += 5;
  out.push({ aim: aim, ev: ev, p: p, score: sc });
}

function ts_bankForTarget(g, me, ei, tf, infos, s, out, maxPathTime) {
  var R = g.bulletClearR, pad = R + 1.5, maxPath = s * maxPathTime;
  var walls = g.walls;
  for (var wi = 0; wi < walls.length; wi++) {
    var w = walls[wi];
    if (w.len < 2 * pad + 2) continue;
    if (ts_pointBoxDist(me.x, me.y, w) + ts_pointBoxDist(ei.x, ei.y, w) > maxPath) continue;
    for (var si = 0; si < 2; si++) {
      var off = (si === 0 ? 1 : -1) * R;
      var md = (me.x - w.x1) * w.nx + (me.y - w.y1) * w.ny - off;
      var lead0 = tf + 0.3 < ei.tStop ? tf + 0.3 : ei.tStop;
      var Tx = ei.x + ei.vx * lead0, Ty = ei.y + ei.vy * lead0;
      var valid = true, Bx = 0, By = 0, flight = 0;
      for (var it = 0; it < 4; it++) {
        var td = (Tx - w.x1) * w.nx + (Ty - w.y1) * w.ny - off;
        if (md * td <= 1e-4) { valid = false; break; }
        var mx = Tx - 2 * td * w.nx, my = Ty - 2 * td * w.ny;
        var u = md / (md + td);
        if (!(u > 0.002 && u < 0.998)) { valid = false; break; }
        Bx = me.x + (mx - me.x) * u; By = me.y + (my - me.y) * u;
        var sc = (Bx - w.x1) * w.tx + (By - w.y1) * w.ty;
        if (sc < pad || sc > w.len - pad) { valid = false; break; }
        var l1 = Math.hypot(Bx - me.x, By - me.y), l2 = Math.hypot(Tx - Bx, Ty - By);
        flight = (l1 + l2) / s;
        if (flight > maxPathTime) { valid = false; break; }
        var lead = tf + flight < ei.tStop ? tf + flight : ei.tStop;
        Tx = ei.x + ei.vx * lead; Ty = ei.y + ei.vy * lead;
      }
      if (!valid) continue;
      var ang = Math.atan2(By - me.y, Bx - me.x);
      if (!isFinite(ang)) continue;
      var ev = ts_evalShot(g, me, ang, tf, infos, Math.min(g.lifetime, maxPathTime + 0.15));
      if (ev.hit >= 0 && !ev.selfRisk) ts_addCand(out, ev, ang, g, me, infos, tf);
    }
  }
}

// 预测开火时刻自身位置（仅用于必中判定；调用方需确认该点不与墙相交）
function ts_predLaunch(g, me, mv, steps) {
  var x = ts_num(+me.x, 0), y = ts_num(+me.y, 0), d = ts_num(+me.dir, 0);
  var hd = ts_wrap(ts_num(mv && +mv.heading, d));
  var mvv = mv && isFinite(+mv.move) ? +mv.move : 0;
  if (mvv > 1) mvv = 1; else if (mvv < -1) mvv = -1;
  var stepR = g.turn / g.hz, dt = 1 / g.hz, sp = g.speed * mvv;
  for (var k = 0; k < steps; k++) {
    d = ts_wrap(d + ts_clamp(ts_wrap(hd - d), -stepR, stepR));
    x += Math.cos(d) * sp * dt; y += Math.sin(d) * sp * dt;
  }
  return { x: x, y: y };
}

// 必中判定：从发射点 ox,oy 以炮口角 gunAng 出膛（延迟 tf 秒），
// 在弹道坐标系中模拟敌人 5 种最激进逃逸（左转/右转 × 前进/后退，以及静止），并忽略墙体阻挡（对敌更有利）。
// 若所有逃逸路线都会在子弹飞行中被命中（最近距离 < hitR-1.5），返回预计飞行时间；否则返回 0。
function ts_guaranteed(g, ox, oy, gunAng, e, tf) {
  var ex = ts_num(+e.x, NaN), ey = ts_num(+e.y, NaN);
  if (!isFinite(ex) || !isFinite(ey)) return 0;
  var dx = Math.cos(gunAng), dy = Math.sin(gunAng);
  var rx = ex - ox, ry = ey - oy;
  var along = rx * dx + ry * dy;
  var perp = rx * dy - ry * dx;
  if (along < 8 || along > 340) return 0;
  var R = g.hitR - 1.5;
  if (Math.abs(perp) > R - 1.5) return 0;
  var d = Math.hypot(rx, ry);
  if (!ts_lineClear(g, ox, oy, ox + dx * (along + 34), oy + dy * (along + 34), g.bulletClearR)) return 0;
  var v = g.speed, w = g.turn, s = g.shotSpeed, R2 = R * R;
  var dt = 1 / 60;
  var rel0 = ts_wrap(ts_num(+e.dir, 0) - gunAng);
  var nf = Math.ceil((tf + d / (s - v) + 0.06) * 60);
  if (nf > 62) nf = 62;
  for (var p = 0; p < 5; p++) {
    var x = along, y = perp, th = rel0;
    var dirT = p < 4 ? ((p & 1) ? w : -w) : 0;
    var mv = p < 4 ? ((p & 2) ? -v : v) : 0;
    var c = Math.cos(th), sn = Math.sin(th);
    var escaped = true;
    for (var k = 1; k <= nf; k++) {
      var t = k * dt;
      if (dirT !== 0) { th += dirT * dt; c = Math.cos(th); sn = Math.sin(th); }
      x += c * mv * dt; y += sn * mv * dt;
      var bt = t - tf;
      if (bt < 0) continue;
      var bx = s * bt;
      var ddx = x - bx, ddy = y;
      if (ddx * ddx + ddy * ddy < R2) { escaped = false; break; }
      if (bx - x > R) break;
    }
    if (escaped) return 0;
  }
  return d / s;
}

// 闪避倾向追踪：记录一次非必中开火，在子弹到达时刻比较敌人实际位置与当时的预判点，
// 偏差大说明对手在躲炮弹（而非直线行驶），积累到阈值后对该对手只打必中弹并保持上膛。
function ts_trackEvade(state, enemies, now) {
  if (!TS.evade) TS.evade = {};
  var p = TS.pending;
  if (!p) return;
  if (!isFinite(now) || now < p.tArr + 0.02) return;
  TS.pending = null;
  if (now > p.tArr + 0.3) return;
  var e = null;
  for (var i = 0; i < enemies.length; i++) if (enemies[i].id === p.id) { e = enemies[i]; break; }
  if (!e) return;
  var dt = now - p.tArr;
  var estx = +e.x - ts_num(+e.vx, 0) * dt, esty = +e.y - ts_num(+e.vy, 0) * dt;
  if (!isFinite(estx) || !isFinite(esty)) return;
  var dev = Math.hypot(estx - p.px, esty - p.py);
  var cur = TS.evade[p.id] || 0;
  cur = 0.55 * cur + 0.45 * (dev > 26 ? 1 : 0);
  TS.evade[p.id] = cur;
}

function ts_isDodger(id) {
  return TS.evade && (TS.evade[id] || 0) > 0.5;
}

function ts_chooseShot(state, g, me, enemies, infos, mv) {
  var s = g.shotSpeed, cool = Math.max(0, ts_num(+me.cooldown, 0));
  var framesReady = Math.max(0, Math.ceil(cool * g.hz - 1e-6));
  var canWindow = framesReady <= g.fpd;
  var tf = canWindow ? Math.min(g.decDt, (framesReady + 0.75) / g.hz) : 0.14;
  var now = ts_num(+state.time, 0);
  ts_trackEvade(state, enemies, now);
  var gunNow = ts_num(+me.gun, 0), stepR = g.turret / g.hz;
  var cands = [], guars = [], i, result = null;
  var moveSteps = framesReady > 0 ? framesReady - 1 : 0;
  var gunStepsExp = framesReady > 0 ? framesReady : 1;
  var lp = ts_predLaunch(g, me, mv, moveSteps);
  var lpOk = isFinite(lp.x) && isFinite(lp.y) && ts_clear(g, lp.x, lp.y);
  if (!lpOk) { lp = { x: +me.x, y: +me.y }; }
  // 当前主目标（用于预瞄/保持炮口跟随）
  var prim = null, primD = 1e18;
  for (i = 0; i < infos.length; i++) {
    var dd = Math.hypot(infos[i].x - me.x, infos[i].y - me.y);
    if (infos[i].e.id === TS.targetId) { prim = infos[i]; break; }
    if (dd < primD) { primD = dd; prim = infos[i]; }
  }
  var primAim = null;
  if (prim) {
    var ltPre = tf < prim.tStop ? tf : prim.tStop;
    primAim = Math.atan2(prim.y + prim.vy * ltPre - me.y, prim.x + prim.vx * ltPre - me.x);
    if (!isFinite(primAim)) primAim = null;
  }
  // 必中候选：对所有近距敌人做逃逸模拟
  if (canWindow && lpOk) {
    for (i = 0; i < infos.length; i++) {
      var eG = infos[i].e;
      var exG = ts_num(+eG.x, 0), eyG = ts_num(+eG.y, 0);
      var dG = Math.hypot(exG - lp.x, eyG - lp.y);
      if (dG < 8 || dG > 250) continue;
      var ltG = tf < infos[i].tStop ? tf : infos[i].tStop;
      var aimG = Math.atan2(eyG + infos[i].vy * ltG - lp.y, exG + infos[i].vx * ltG - lp.x);
      if (!isFinite(aimG)) continue;
      var diffG = ts_wrap(aimG - gunNow);
      var gmax = gunStepsExp * stepR;
      var gunExp = gunNow + ts_clamp(diffG, -gmax, gmax);
      var flG = ts_guaranteed(g, lp.x, lp.y, gunExp, eG, tf);
      if (flG > 0) {
        guars.push({ aim: aimG, p: 1, guar: 1, gtf: tf, ev: { hit: i, hitT: tf + flG, hitMiss: 0, bounces: 0, selfRisk: false, minMiss: 0 }, score: 300 - flG * 30 + (eG.id === TS.targetId ? 15 : 0) });
      }
    }
  }
  for (i = 0; i < infos.length; i++) {
    var ei = infos[i];
    if (false) continue;
    var d = Math.hypot(ei.x - me.x, ei.y - me.y);
    if (d < 0.5 || d > s * Math.min(g.lifetime * 0.94, 2.5)) continue;
    var pr = ts_predictLead(ei, tf, me, s);
    var ang = Math.atan2(pr.y - me.y, pr.x - me.x);
    if (!isFinite(ang)) continue;
    var ev = ts_evalShot(g, me, ang, tf, infos, Math.min(g.lifetime, 2.5));
    if (ev.hit >= 0 && !ev.selfRisk) ts_addCand(cands, ev, ang, g, me, infos, tf);
  }
  if (g.bounces >= 1) {
    var maxPathTime = Math.min(g.lifetime * 0.85, 1.55);
    for (i = 0; i < infos.length; i++) {
      var ei2 = infos[i];
      if (false) continue;
      if (Math.hypot(ei2.x - me.x, ei2.y - me.y) > s * maxPathTime) continue;
      ts_bankForTarget(g, me, ei2, tf, infos, s, cands, maxPathTime);
    }
  }
  var best = null, bestAny = null, bestG = null;
  for (i = 0; i < guars.length; i++) {
    if (!bestG || guars[i].score > bestG.score) bestG = guars[i];
  }
  for (i = 0; i < cands.length; i++) {
    var c = cands[i];
    if (!bestAny || c.score > bestAny.score) bestAny = c;
    var thr = c.ev.bounces > 0 ? 0.12 : 0.05;
    if (c.p >= thr && (!best || c.score > best.score)) best = c;
  }
  if (bestG) best = bestG;
  var aim;
  if (best) aim = best.aim;
  else if (bestAny) aim = bestAny.aim;
  else if (primAim != null) aim = primAim;
  else aim = gunNow;
  if (!isFinite(aim)) aim = gunNow;
  aim = ts_wrap(aim);
  var fire = false;
  var ammo = ts_num(state.ammo, 1);
  if (best && ammo > 0 && canWindow) {
    var diff = ts_wrap(aim - gunNow);
    var lowSteps = framesReady > 0 ? framesReady - 1 : 0;
    var lowMax = lowSteps * stepR;
    var gunLB = gunNow + ts_clamp(diff, -lowMax, lowMax);
    if (best.guar) {
      var eBest = infos[best.ev.hit].e;
      var gMax = gunStepsExp * stepR;
      var gunHi = gunNow + ts_clamp(diff, -gMax, gMax);
      var lp2 = ts_predLaunch(g, me, mv, moveSteps + 1);
      var okA = ts_guaranteed(g, lp.x, lp.y, gunLB, eBest, tf) > 0;
      var okB = okA ? ts_guaranteed(g, lp.x, lp.y, gunHi, eBest, tf) > 0 : false;
      var okC = okB ? ts_guaranteed(g, lp2.x, lp2.y, gunHi, eBest, tf) > 0 : false;
      if (okC) fire = true;
    } else {
      var ev2 = ts_evalShot(g, me, gunLB, tf, infos, Math.min(g.lifetime, 2.5));
      if (ev2.hit >= 0 && !ev2.selfRisk) {
        var p2 = ts_confidence(g, ev2, infos, tf);
        var thr2 = ev2.bounces > 0 ? 0.12 : 0.05;
        if (p2 >= thr2) {
          fire = true;
          if (ev2.hitT > 0.22) {
            var he = infos[ev2.hit];
            if (he.sp > 30) {
              var ltP = Math.min(ev2.hitT, he.tStop);
              TS.pending = { id: he.e.id, tArr: now + ev2.hitT, px: he.x + he.vx * ltP, py: he.y + he.vy * ltP };
            }
          }
        }
      }
    }
  }
  return { aim: aim, fire: fire };
}

// ---------- 入口 ----------
function ts_fallback(state, api) {
  var me = state && state.me ? state.me : null;
  if (!me) return {};
  var out = {
    heading: ts_num(+me.dir, 0),
    move: 0,
    aim: ts_num(+me.gun, 0),
    fire: false
  };
  return out;
}

function decide(state, api) {
  try {
    var me = state && state.me;
    if (!me) return {};
    var apiObj = api || {};
    var g = ts_init(state);
    var rawEnemies = state.enemies || [], enemies = [], i;
    for (i = 0; i < rawEnemies.length; i++) {
      if (rawEnemies[i] && rawEnemies[i].alive !== false) enemies.push(rawEnemies[i]);
    }
    if (!enemies.length) return {};
    var ns = 10;
    var hazards = ts_buildHazards(state, g, me, ns);

    var needTac = TS.goalCell < 0 || TS.targetId < 0 || TS.tacCountdown <= 0;
    if (!needTac) {
      var foundTarget = false;
      for (i = 0; i < enemies.length; i++) if (enemies[i].id === TS.targetId) { foundTarget = true; break; }
      if (!foundTarget) needTac = true;
    }
    if (needTac) {
      ts_planTactical(state, g, me, enemies, hazards);
      TS.tacCountdown = 3;
    }
    TS.tacCountdown--;

    var startCell = ts_cellOf(g, me.x, me.y);
    var goalCell = TS.goalCell;
    if (goalCell < 0 || !g.walk[goalCell]) goalCell = startCell;
    var path = ts_astar(g, startCell, goalCell, g.fieldRisk);
    if (!path || !path.length) path = [startCell];
    TS.pathCells = path; TS.pathGoal = goalCell;
    var localGoal = ts_pickWaypoint(g, apiObj, me);
    var huntGoal = ts_huntGoal(state, g, me, enemies);
    if (huntGoal) localGoal = huntGoal;
    
    var cones = TS.coneOff ? null : ts_buildCones(state, g, me, enemies);

    var mv = ts_chooseMove(g, me, hazards, localGoal, cones);
    var infos = ts_buildInfos(g, enemies);
    var shot = ts_chooseShot(state, g, me, enemies, infos, mv);

    var heading = ts_wrap(ts_num(+mv.heading, +me.dir));
    var aim = ts_wrap(ts_num(+shot.aim, +me.gun));
    var move = ts_num(+mv.move, 0);
    if (move > 1) move = 1; else if (move < -1) move = -1;
    var act = {
      heading: isFinite(heading) ? heading : ts_wrap(ts_num(+me.dir, 0)),
      move: move,
      aim: isFinite(aim) ? aim : ts_wrap(ts_num(+me.gun, 0)),
      fire: shot.fire === true
    };
    if (TS.targetId >= 0) act.target = TS.targetId;
    if (localGoal && isFinite(localGoal.x) && isFinite(localGoal.y)) {
      act.waypoint = { x: localGoal.x, y: localGoal.y };
    }
    return act;
  } catch (err) {
    return ts_fallback(state, api);
  }
}

if (typeof module !== "undefined" && module.exports) module.exports = decide;

// 鬼影.js
// AI 坦克竞技场 · 参赛脚本「鬼影」(GhostShadow)
// 策略：生存优先 → 中距游击 → 提前量直射 / 镜面反弹冷枪 → 残局强攻收割
// 独胜 = 成为唯一幸存者，因此「不被命中」权重高于「多拿击杀」。

var _ready = false;
var _walls = [];
var _rw = 0, _rh = 0, _rcell = 100;
var _prevX = 0, _prevY = 0, _stuck = 0;
var _orbit = 1;
var _orbitHold = 0;
var _lastTargetId = -1;
var _lastSwitch = 0;

function decide(state, api) {
  try {
    return _think(state, api);
  } catch (e) {
    var m = state.me;
    return { heading: m.dir, move: 0, aim: m.gun, fire: false };
  }
}

// ───────────────────────────── 工具 ─────────────────────────────

function _clamp(v, a, b) {
  return v < a ? a : (v > b ? b : v);
}

function _dist(ax, ay, bx, by) {
  var dx = bx - ax, dy = by - ay;
  return Math.sqrt(dx * dx + dy * dy);
}

function _ang(ax, ay, bx, by) {
  return Math.atan2(by - ay, bx - ax);
}

function _wrap(a) {
  while (a > Math.PI) a -= 2 * Math.PI;
  while (a < -Math.PI) a += 2 * Math.PI;
  return a;
}

function _cross(ax, ay, bx, by) {
  return ax * by - ay * bx;
}

function _finite(v) {
  return typeof v === "number" && v === v && v !== Infinity && v !== -Infinity;
}

// 射线与线段求交，返回参数 t（沿方向距离）或 Infinity
function _raySeg(px, py, dx, dy, w) {
  var den = _cross(dx, dy, w.dx, w.dy);
  if (den > -1e-9 && den < 1e-9) return Infinity;
  var t = _cross(w.x1 - px, w.y1 - py, w.dx, w.dy) / den;
  var s = _cross(w.x1 - px, w.y1 - py, dx, dy) / den;
  if (t > 1e-3 && s >= -0.08 && s <= 1.08) return t;
  return Infinity;
}

// 最近接近：点 (mx,my) 相对从 (px,py) 以 (vx,vy) 运动的质点
function _approach(px, py, vx, vy, mx, my) {
  var vv = vx * vx + vy * vy;
  if (vv < 1e-8) {
    var d0 = _dist(px, py, mx, my);
    return { t: 0, d: d0 };
  }
  var t = ((mx - px) * vx + (my - py) * vy) / vv;
  if (t < 0) t = 0;
  return { t: t, d: _dist(px + vx * t, py + vy * t, mx, my) };
}

// ───────────────────────────── 初始化 ─────────────────────────────

function _initMap(state) {
  var map = state.map;
  var walls = map.walls;
  _walls = [];
  for (var i = 0; i < walls.length; i++) {
    var w = walls[i];
    var x1 = w[0], y1 = w[1], x2 = w[2], y2 = w[3];
    var dx = x2 - x1, dy = y2 - y1;
    var len = Math.sqrt(dx * dx + dy * dy);
    if (len < 1e-6) continue;
    _walls.push({
      x1: x1, y1: y1, x2: x2, y2: y2,
      dx: dx, dy: dy, len: len,
      ux: dx / len, uy: dy / len,
      nx: -dy / len, ny: dx / len
    });
  }
  _rw = map.width;
  _rh = map.height;
  _rcell = map.cell || 100;
  _ready = true;
}

// ───────────────────────────── 弹道 ─────────────────────────────

// 沿当前速度找最近墙碰撞（返回距离，无则 Infinity）
function _hitWall(x, y, vx, vy) {
  var best = Infinity, bw = null;
  var sp = Math.sqrt(vx * vx + vy * vy);
  if (sp < 1e-6) return { t: Infinity, w: null };
  for (var i = 0; i < _walls.length; i++) {
    var t = _raySeg(x, y, vx, vy, _walls[i]);
    if (t < best) {
      best = t;
      bw = _walls[i];
    }
  }
  return { t: best, w: bw };
}

// 生成炮弹折线路径（最多 maxSeg 段），用于威胁检测 / 自弹回旋检查
function _bulletPath(bx, by, vx, vy, bouncesLeft, maxTime, maxSeg) {
  var pts = [{ x: bx, y: by, t: 0 }];
  var x = bx, y = by, dx = vx, dy = vy;
  var t = 0;
  var seg = 0;
  var speed = Math.sqrt(dx * dx + dy * dy);
  if (speed < 1e-6) return pts;
  maxSeg = maxSeg || 5;

  while (seg < maxSeg && bouncesLeft >= 0 && t < maxTime) {
    var hit = _hitWall(x, y, dx, dy);
    var rem = maxTime - t;

    // 无墙或撞墙时间超出剩余寿命：直接飞到时间尽头
    if (!hit.w || hit.t === Infinity || hit.t > rem) {
      pts.push({ x: x + dx * rem, y: y + dy * rem, t: t + rem });
      break;
    }

    var hx = x + dx * hit.t;
    var hy = y + dy * hit.t;
    t += hit.t;
    pts.push({ x: hx, y: hy, t: t });

    // 反射
    var nx = hit.w.nx, ny = hit.w.ny;
    var dot = dx * nx + dy * ny;
    dx = dx - 2 * dot * nx;
    dy = dy - 2 * dot * ny;
    x = hx + dx * 0.4;
    y = hy + dy * 0.4;
    t += 0.4 / speed;
    bouncesLeft--;
    seg++;
  }
  return pts;
}

// 沿折线路径在时刻 t 的位置
function _posOnPath(pts, t) {
  if (pts.length < 2) return pts[0];
  for (var i = 0; i < pts.length - 1; i++) {
    if (t <= pts[i + 1].t) {
      var t0 = pts[i].t, t1 = pts[i + 1].t;
      var u = t1 > t0 ? (t - t0) / (t1 - t0) : 0;
      return {
        x: pts[i].x + (pts[i + 1].x - pts[i].x) * u,
        y: pts[i].y + (pts[i + 1].y - pts[i].y) * u
      };
    }
  }
  return pts[pts.length - 1];
}

// 路径上与某点的最近距离（可截断到 maxT）
function _pathMinDist(pts, mx, my, maxT) {
  if (!pts || pts.length === 0) return Infinity;
  if (pts.length === 1) return _dist(pts[0].x, pts[0].y, mx, my);
  var best = Infinity;
  for (var i = 0; i < pts.length - 1; i++) {
    var x1 = pts[i].x, y1 = pts[i].y, x2 = pts[i + 1].x, y2 = pts[i + 1].y;
    var t1 = pts[i].t, t2 = pts[i + 1].t;
    if (maxT !== undefined && t1 >= maxT) continue;
    if (maxT !== undefined && t2 > maxT) {
      var u0 = (maxT - t1) / ((t2 - t1) || 1e-9);
      if (u0 < 0) u0 = 0;
      if (u0 > 1) u0 = 1;
      x2 = x1 + (x2 - x1) * u0;
      y2 = y1 + (y2 - y1) * u0;
    }
    var dx = x2 - x1, dy = y2 - y1;
    var L = dx * dx + dy * dy;
    var u = 0;
    if (L > 1e-8) {
      u = ((mx - x1) * dx + (my - y1) * dy) / L;
      u = _clamp(u, 0, 1);
    }
    var d = _dist(mx, my, x1 + dx * u, y1 + dy * u);
    if (d < best) best = d;
  }
  return best;
}

// ───────────────────────────── 威胁评估 ─────────────────────────────

// 评估所有敌方炮弹（含反弹）对我的威胁
function _collectThreats(me, bullets, rules, dangerR) {
  var threats = [];
  var maxT = 2.4; // 只看近未来
  var meId = me.id;

  for (var i = 0; i < bullets.length; i++) {
    var b = bullets[i];
    if (b.owner === meId) continue;
    // 用年龄估算剩余寿命
    var ageSec = b.age / rules.hz;
    var lifeLeft = rules.lifetime - ageSec;
    if (lifeLeft <= 0.05) continue;

    var bl = Math.sqrt(b.vx * b.vx + b.vy * b.vy);
    if (bl < 1e-6) continue;

    var pts = _bulletPath(b.x, b.y, b.vx, b.vy, rules.bounces - (b.bounces || 0), Math.min(lifeLeft, maxT), 5);
    var md = _pathMinDist(pts, me.x, me.y);

    if (md > dangerR) continue;

    // 求到达最近点的时间（粗略：对每段投影）
    var bestT = 99, bestD = md;
    for (var k = 0; k < pts.length - 1; k++) {
      var ap = _approach(pts[k].x, pts[k].y,
        pts[k + 1].x - pts[k].x, pts[k + 1].y - pts[k].y,
        me.x, me.y);
      // ap.t 是该段上的参数（距离），转换为秒
      var segLen = _dist(pts[k].x, pts[k].y, pts[k + 1].x, pts[k + 1].y);
      var segT = pts[k].t + (segLen > 1e-6 ? (ap.t / (segLen / (pts[k + 1].t - pts[k].t + 1e-9))) : 0);
      // 简化：直接用段内比例
      var dt = pts[k + 1].t - pts[k].t;
      var frac = segLen > 1e-6 ? ap.t / segLen : 0;
      segT = pts[k].t + frac * dt;
      if (ap.d < bestD * 1.05 && segT < bestT) {
        bestT = segT;
        bestD = ap.d;
      }
    }
    if (bestT > maxT) bestT = maxT * 0.5;
    if (bestD > dangerR) continue;

    // 越近越危险
    var urgency = 1 / (0.12 + bestT);
    var tight = 1 / (0.08 + Math.max(0, dangerR - bestD) / dangerR);
    threats.push({
      t: bestT,
      d: bestD,
      vx: b.vx, vy: b.vy,
      x: b.x, y: b.y,
      w: urgency * tight,
      pts: pts
    });
  }

  // 按威胁权重排序
  threats.sort(function (a, b) { return b.w - a.w; });
  return threats;
}

// ───────────────────────────── 闪避 ─────────────────────────────

function _openDistance(x, y, dirX, dirY) {
  // 从 (x,y) 沿 (dirX,dirY) 方向到墙的距离（粗略，用于选边）
  var L = Math.sqrt(dirX * dirX + dirY * dirY);
  if (L < 1e-6) return 0;
  var dx = dirX / L, dy = dirY / L;
  var best = 9999;
  for (var i = 0; i < _walls.length; i++) {
    var t = _raySeg(x, y, dx, dy, _walls[i]);
    if (t < best) best = t;
  }
  return best;
}

function _dodge(me, threats, rules, enemies, api) {
  var dangerR = rules.radius + rules.shell + 22;
  var bestScore = -1e18;
  var bestDir = me.dir;
  var N = 12;

  for (var i = 0; i < N; i++) {
    var ang = (i / N) * Math.PI * 2;
    var dx = Math.cos(ang), dy = Math.sin(ang);
    // 评估该方向在未来 0.35~1.1s 的安全性
    var score = 0;

    for (var ti = 0; ti < threats.length && ti < 6; ti++) {
      var th = threats[ti];
      // 我的位置（近似：以车速沿该方向移动）
      for (var s = 1; s <= 3; s++) {
        var tt = s * 0.28;
        var mx = me.x + dx * rules.speed * tt * 0.85;
        var my = me.y + dy * rules.speed * tt * 0.85;
        // 炮弹在该时刻的位置（折线）
        var bp = _posOnPath(th.pts, th.t + tt);
        var d = _dist(mx, my, bp.x, bp.y);
        score += (d - dangerR) * th.w * (1.2 - s * 0.2);
      }
    }

    // 撞墙惩罚
    var open = _openDistance(me.x, me.y, dx, dy);
    var travel = rules.speed * 0.8;
    if (open < travel + rules.radius + 10) {
      score -= 8000;
    } else {
      score += Math.min(open, 250) * 3;
    }

    // 远离地图中心的角落惩罚
    var cornerX = me.x + dx * 120;
    var cornerY = me.y + dy * 120;
    if (cornerX < 80 || cornerY < 80 || cornerX > _rw - 80 || cornerY > _rh - 80) {
      score -= 4000;
    }

    // 远离其他坦克（避免被顺带命中 / 撞车）
    for (var e = 0; e < enemies.length; e++) {
      var en = enemies[e];
      var ed = _dist(me.x + dx * 60, me.y + dy * 60, en.x, en.y);
      if (ed < 130) score -= (130 - ed) * 40;
    }

    // 保持与当前威胁大致垂直（更易脱离弹道）
    if (threats.length > 0) {
      var th0 = threats[0];
      var bAng = Math.atan2(th0.vy, th0.vx);
      var perp = Math.abs(Math.abs(_wrap(ang - bAng)) - Math.PI / 2);
      score += (Math.PI / 2 - perp) * 800;
    }

    if (score > bestScore) {
      bestScore = score;
      bestDir = ang;
    }
  }

  return bestDir;
}

// ───────────────────────────── 瞄准 ─────────────────────────────

function _leadAngle(me, tx, ty, tvx, tvy, shotSpeed) {
  var px = tx, py = ty;
  for (var i = 0; i < 3; i++) {
    var d = _dist(me.x, me.y, px, py);
    var t = d / shotSpeed;
    px = tx + tvx * t;
    py = ty + tvy * t;
  }
  return Math.atan2(py - me.y, px - me.x);
}

// 估算射击脱靶量（越小越好）
function _missDist(me, tx, ty, tvx, tvy, aim, shotSpeed) {
  var d = _dist(me.x, me.y, tx, ty);
  var t = d / shotSpeed;
  var predX = tx + tvx * t;
  var predY = ty + tvy * t;
  // 实际弹道方向
  var bx = me.x + Math.cos(aim) * d;
  var by = me.y + Math.sin(aim) * d;
  // 预测点到弹道线的垂距
  return _dist(bx, by, predX, predY);
}

// 镜面法求一跳反弹射击角。返回 { aim, hitX, hitY } 或 null
function _bankShot(me, tx, ty, tvx, tvy, shotSpeed, api) {
  var best = null;
  var bestScore = -1;

  var tBase = _dist(me.x, me.y, tx, ty) / shotSpeed;
  var mx = tx + tvx * tBase;
  var my = ty + tvy * tBase;

  var limit = Math.min(_walls.length, 64);
  for (var i = 0; i < limit; i++) {
    var w = _walls[i];

    // 目标关于墙线的镜像
    var vx = mx - w.x1, vy = my - w.y1;
    var proj = vx * w.ux + vy * w.uy;
    var px = vx - proj * w.ux;
    var py = vy - proj * w.uy;
    var rx = mx - 2 * px;
    var ry = my - 2 * py;

    var toR = _dist(me.x, me.y, rx, ry);
    if (toR < 40 || toR > 1600) continue;
    var aim = _ang(me.x, me.y, rx, ry);

    // 求与墙的交点
    var dx = Math.cos(aim), dy = Math.sin(aim);
    var t = _raySeg(me.x, me.y, dx, dy, w);
    if (t === Infinity || t < 50 || t > 1200) continue;
    var hx = me.x + dx * t;
    var hy = me.y + dy * t;

    // 反射出射方向
    var nx = w.nx, ny = w.ny;
    var dot = dx * nx + dy * ny;
    if (dot > -1e-6) continue; // 背向墙打，无效
    var ox = dx - 2 * dot * nx;
    var oy = dy - 2 * dot * ny;

    // 出射方向应指向目标
    var outAng = _ang(hx, hy, mx, my);
    var shotOut = Math.atan2(oy, ox);
    var err = Math.abs(_wrap(outAng - shotOut));
    if (err > 0.12) continue;

    // 出射段必须完整畅通到目标预测点
    if (!api.clear({ x: hx, y: hy }, { x: mx, y: my }, 6)) continue;
    // 入射段畅通
    if (!api.clear(me, { x: hx, y: hy }, 6)) continue;

    // 出射弹道不得贴着我（自弹风险）
    var outNear = _dist(me.x, me.y, hx + ox * 60, hy + oy * 60);
    if (outNear < 70) continue;
    // 入射 + 出射总路径太长则不稳定
    var outLen = _dist(hx, hy, mx, my);
    if (t + outLen > 1400) continue;

    var score = 2000 - err * 4000 - (t + outLen) * 0.35 + outNear * 0.3;
    if (score > bestScore) {
      bestScore = score;
      best = { aim: aim, hitX: hx, hitY: hy, err: err };
    }
  }
  return best;
}

// ───────────────────────────── 自弹安全 ─────────────────────────────

function _selfHitRisk(me, aim, shotSpeed, rules) {
  // 模拟 2.2s 含反弹；只把 1.05s 内折返回来的弹道当作紧急自弹威胁，
  // 更远的回旋留给后续走位（1 秒足够跑开 112+ 单位）。
  var dx = Math.cos(aim), dy = Math.sin(aim);
  var ox = me.x + dx * 30, oy = me.y + dy * 30;
  var pts = _bulletPath(ox, oy, dx * shotSpeed, dy * shotSpeed, rules.bounces, 2.2, 5);
  if (pts.length < 2) return 90;

  // 跳过出膛段 pts[0]→pts[1]
  var later = pts.slice(1);
  var T = 1.05;
  var best = _pathMinDist(later, me.x, me.y, T);
  var m = 20;
  best = Math.min(best, _pathMinDist(later, me.x + m, me.y + m, T));
  best = Math.min(best, _pathMinDist(later, me.x - m, me.y - m, T));
  best = Math.min(best, _pathMinDist(later, me.x + m, me.y - m, T));
  best = Math.min(best, _pathMinDist(later, me.x - m, me.y + m, T));

  // 1.05s 内完全不靠近 → 视为安全
  if (best > 250) return 130;
  return best;
}

// ───────────────────────────── 目标选择 ─────────────────────────────

function _pickTarget(me, enemies, rules, api, timeNow) {
  if (!enemies.length) return null;

  var best = null, bestScore = -1e18;
  var reload = rules.reload || 0.6;

  for (var i = 0; i < enemies.length; i++) {
    var e = enemies[i];
    var d = api.dist(me, e);
    if (d < 1) continue;

    // 直射是否畅通
    var clearShot = api.clear(me, e, 6);

    // 提前量
    var aim = _leadAngle(me, e.x, e.y, e.vx || 0, e.vy || 0, rules.shotSpeed);
    var miss = _missDist(me, e.x, e.y, e.vx || 0, e.vy || 0, aim, rules.shotSpeed);

    // 分数构成
    var s = 0;

    // 距离偏好：中距 220~520 最佳
    var distPenalty = 0;
    if (d < 160) distPenalty = (160 - d) * 2.5;
    else if (d > 700) distPenalty = (d - 700) * 1.2;
    s -= distPenalty;

    // 畅通射击加分
    if (clearShot) s += 2200;
    // 脱靶量：越小越好
    s -= miss * 28;

    // 敌人在移动（难以命中）轻微减分，静止加分
    var sp = Math.sqrt((e.vx || 0) * (e.vx || 0) + (e.vy || 0) * (e.vy || 0));
    s -= sp * 4;

    // 越界 / 贴墙的敌人更好抓（反弹也更可预测）
    // 用「到最近墙距离」近似
    // （简化：地图边缘惩罚加成）

    // 粘滞：不频繁换目标
    if (e.id === _lastTargetId) s += 650;

    // 优先打「冷却中 / 不知所措」的：用速度低近似
    if (sp < 20) s += 350;

    // 轻微偏好 id 小的（确定性，利于可复现）
    s += (100 - e.id) * 2;

    if (s > bestScore) {
      bestScore = s;
      best = e;
    }
  }

  if (best) {
    if (best.id !== _lastTargetId && timeNow - _lastSwitch > 1.2) {
      _lastTargetId = best.id;
      _lastSwitch = timeNow;
    } else if (best.id === _lastTargetId) {
      _lastSwitch = timeNow;
    }
  }
  return best;
}

// ───────────────────────────── 移动 / 定位 ─────────────────────────────

function _clampPos(x, y, margin) {
  var m = margin || 40;
  if (x < m) x = m;
  if (y < m) y = m;
  if (x > _rw - m) x = _rw - m;
  if (y > _rh - m) y = _rh - m;
  return { x: x, y: y };
}

function _strategicPoint(me, enemies, target, rules, remaining, api) {
  var pt = _strategicRaw(me, enemies, target, rules, remaining, api);
  return _clampPos(pt.x, pt.y, 50);
}

function _strategicRaw(me, enemies, target, rules, remaining, api) {
  // 残局强攻：直接贴近到作战距离
  var n = enemies.length;
  if (target && n <= 2) {
    var d = api.dist(me, target);
    var preferred = 260;
    var ang = api.angle(me, target);
    if (d < 180) {
      // 太近，后撤一点但保持视野
      return { x: me.x - Math.cos(ang) * 200, y: me.y - Math.sin(ang) * 200 };
    }
    if (d > 380) {
      return {
        x: target.x - Math.cos(ang) * preferred,
        y: target.y - Math.sin(ang) * preferred
      };
    }
    // 绕圈
    return {
      x: me.x + Math.cos(ang + _orbit * Math.PI / 2) * 160,
      y: me.y + Math.sin(ang + _orbit * Math.PI / 2) * 160
    };
  }

  if (!target) {
    // 无目标：往地图上开阔、远离他人的区域走
    return { x: _rw / 2, y: _rh / 2 };
  }

  // 多车混战：保持中距，绕目标轨道运动，并倾向远离其他敌人
  var ang2 = api.angle(me, target);
  var d2 = api.dist(me, target);

  // 选一个「远离第三人」的轨道方向
  var sideA = ang2 + Math.PI / 2;
  var sideB = ang2 - Math.PI / 2;
  var scoreA = 0, scoreB = 0;
  for (var i = 0; i < enemies.length; i++) {
    var e = enemies[i];
    if (target && e.id === target.id) continue;
    var ea = _ang(me.x, me.y, e.x, e.y);
    scoreA += Math.abs(_wrap(sideA - ea));
    scoreB += Math.abs(_wrap(sideB - ea));
  }
  if (scoreA > scoreB) _orbit = 1;
  else _orbit = -1;

  var preferred2 = 320;
  if (d2 < 200) {
    // 后退
    return {
      x: me.x - Math.cos(ang2) * 180 + Math.cos(sideA) * 80 * _orbit,
      y: me.y - Math.sin(ang2) * 180 + Math.sin(sideA) * 80 * _orbit
    };
  }
  if (d2 > 620) {
    return {
      x: target.x - Math.cos(ang2) * preferred2,
      y: target.y - Math.sin(ang2) * preferred2
    };
  }

  // 轨道运动
  return {
    x: me.x + Math.cos(ang2 + _orbit * Math.PI / 2) * 140,
    y: me.y + Math.sin(ang2 + _orbit * Math.PI / 2) * 140
  };
}

// ───────────────────────────── 主决策 ─────────────────────────────

function _think(state, api) {
  if (!_ready) _initMap(state);

  var me = state.me;
  var rules = state.rules;
  var enemies = state.enemies || [];
  var bullets = state.bullets || [];
  var ammo = state.ammo;
  if (ammo === undefined || ammo === null) ammo = rules.maxShots;
  var now = state.time || 0;
  var remaining = state.remaining !== undefined ? state.remaining : (rules.limit - now);

  // 数值消毒
  var shotSpeed = rules.shotSpeed || 525;
  var tankR = rules.radius || 18;
  var shellR = rules.shell || 5;
  var speed = rules.speed || 112;
  var turretTurn = rules.turret || 6.5;

  if (!enemies.length) {
    return { heading: me.dir, move: 0, aim: me.gun, fire: false };
  }

  // 卡死检测
  var moved = _dist(me.x, me.y, _prevX, _prevY);
  if (moved < 3) _stuck++;
  else _stuck = 0;
  _prevX = me.x;
  _prevY = me.y;

  // 轨道方向偶尔翻转，避免被预判
  _orbitHold++;
  if (_orbitHold > 25) {
    _orbitHold = 0;
    if (Math.floor(now * 3) % 2 === 0) _orbit = -_orbit;
  }

  // ── 1. 威胁评估 ──
  var dangerR = tankR + shellR + 26;
  var threats = _collectThreats(me, bullets, rules, dangerR + 40);

  // 被敌方炮口锁定 → 预闪避（还没飞出的弹更危险）
  for (var ei = 0; ei < enemies.length; ei++) {
    var en = enemies[ei];
    if (en.gun === undefined || en.cooldown === undefined) continue;
    var toMe = _ang(en.x, en.y, me.x, me.y);
    var gunErr = Math.abs(_wrap(toMe - en.gun));
    var distE = _dist(me.x, me.y, en.x, en.y);
    if (gunErr < 0.22 && en.cooldown < 0.2 && distE < 620 && distE > 40) {
      // 合成一个「未来弹道」威胁
      var fakeVx = Math.cos(en.gun) * shotSpeed;
      var fakeVy = Math.sin(en.gun) * shotSpeed;
      threats.push({
        t: distE / shotSpeed,
        d: 0,
        vx: fakeVx, vy: fakeVy,
        x: en.x, y: en.y,
        w: 2.8 * (1 - gunErr / 0.22),
        pts: _bulletPath(en.x, en.y, fakeVx, fakeVy, 0, Math.min(1.2, distE / shotSpeed + 0.15), 3)
      });
    }
  }
  threats.sort(function (a, b) { return b.w - a.w; });

  // ── 2. 目标 ──
  var target = _pickTarget(me, enemies, rules, api, now);

  // ── 3. 瞄准 ──
  var aim = me.gun;
  var fire = false;
  var bank = null;
  var aimTol = 0.1;

  if (target) {
    var lead = _leadAngle(me, target.x, target.y, target.vx || 0, target.vy || 0, shotSpeed);
    var clearDirect = api.clear(me, target, 6);
    var miss = _missDist(me, target.x, target.y, target.vx || 0, target.vy || 0, lead, shotSpeed);
    // 距离越大，角容差越小；用脱靶量换算角容差
    var dToT = api.dist(me, target);
    var hitHalf = tankR + shellR - 2;
    aimTol = Math.max(0.025, Math.atan2(hitHalf * 0.75, Math.max(dToT, 80)));

    if (clearDirect && miss < hitHalf * 0.9) {
      aim = lead;
    } else if (!clearDirect) {
      bank = _bankShot(me, target.x, target.y, target.vx || 0, target.vy || 0, shotSpeed, api);
      if (bank && bank.err < 0.1) {
        aim = bank.aim;
        aimTol = Math.max(0.04, aimTol * 1.3);
      } else {
        // 无直接无反弹：仍然大致朝向目标，便于切入
        aim = lead;
        bank = null;
      }
    } else {
      // 有视线但脱靶偏大（目标在绕）：仍跟瞄，不开火
      aim = lead;
    }

    // 开火判断（fire 只是请求，冷却与弹药由引擎把关）
    // 用「当前炮管方向」算实际脱靶；直射优先，反弹几乎不打
    var aimErr = Math.abs(_wrap(aim - me.gun));
    if (aimErr < aimTol * 1.3) {
      var missActual = _missDist(me, target.x, target.y, target.vx || 0, target.vy || 0, me.gun, shotSpeed);
      var goodShot = false;

      // 直射：视线清晰且实际脱靶足够小（略放宽以抢首发）
      if (clearDirect && missActual < hitHalf * 0.82) {
        goodShot = true;
      } else if (bank && bank.err < 0.045) {
        // 极高质量反弹：炮管已压上，且出射远离自己
        var bankErr = Math.abs(_wrap(bank.aim - me.gun));
        if (bankErr < 0.035) goodShot = true;
      }

      if (goodShot && ammo > 0) {
        var risk = _selfHitRisk(me, me.gun, shotSpeed, rules);
        // 反弹弹自毁代价极高，要求非常安全
        var needRisk = bank ? (tankR + shellR + 40) : (tankR + shellR + 12);
        if (risk > needRisk) {
          fire = true;
        } else if (clearDirect && missActual < hitHalf * 0.5 && risk > tankR + shellR + 2) {
          fire = true;
        }
      }
    }
  }

  // ── 4. 移动 ──
  var heading = me.dir;
  var move = 1;

  if (threats.length > 0 && threats[0].t < 0.75) {
    // 紧急闪避：车身立即转向闪避方向，全速脱离
    heading = _dodge(me, threats, rules, enemies, api);
    move = 1;
    // 若正后方更近，也可后退——比较前后
    var fwdOpen = _openDistance(me.x, me.y, Math.cos(heading), Math.sin(heading));
    var backOpen = _openDistance(me.x, me.y, -Math.cos(heading), -Math.sin(heading));
    if (backOpen > fwdOpen + 60) {
      move = -1;
    }
  } else {
    // 常规定位
    var goal = _strategicPoint(me, enemies, target, rules, remaining, api);

    // 卡住时：随机偏转
    if (_stuck > 4) {
      var jitter = (api.random() - 0.5) * Math.PI;
      heading = _ang(me.x, me.y, goal.x, goal.y) + jitter;
      move = 1;
      if (_stuck > 10) {
        // 试着倒车
        move = -1;
        if (_stuck > 18) _stuck = 0;
      }
    } else {
      var wp = goal;
      try {
        var p = api.path(me, goal);
        if (p && p.length && p[0]) {
          wp = p[0];
        }
      } catch (e2) {
        wp = goal;
      }
      heading = _ang(me.x, me.y, wp.x, wp.y);
      move = 1;

      // 若朝向偏离目标过大且近距离作战，优先保命走位
      if (threats.length > 0 && threats[0].t < 1.1) {
        heading = _dodge(me, threats, rules, enemies, api);
      }
    }
  }

  // 车身朝向正规化
  heading = _wrap(heading);
  aim = _wrap(aim);

  if (!_finite(heading)) heading = me.dir;
  if (!_finite(aim)) aim = me.gun;
  if (!_finite(move)) move = 0;
  move = _clamp(move, -1, 1);

  var action = {
    heading: heading,
    move: move,
    aim: aim,
    fire: !!fire
  };
  if (target) action.target = target.id;
  return action;
}

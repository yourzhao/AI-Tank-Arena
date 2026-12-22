/*
 * AI Tank Arena controller
 * Survival-first pursuit, ricochet-aware aiming, and short-horizon shell avoidance.
 */
var __tankArenaMemory = typeof __tankArenaMemory === "object" && __tankArenaMemory
  ? __tankArenaMemory : Object.create(null);

function decide(state, api) {
  var me = state.me;
  var enemies = state.enemies || [];
  var bullets = state.bullets || [];
  var map = state.map || {};
  var rules = state.rules || {};
  var walls = map.walls || [];
  var speed = numberOr(rules.speed, 112);
  var bodyTurn = numberOr(rules.turn, 3.8);
  var gunTurn = numberOr(rules.turret, 6.5);
  var shotSpeed = numberOr(rules.shotSpeed, 315);
  var shellR = numberOr(rules.shell, 5);
  var tankR = numberOr(rules.radius, 18);
  var wallPad = shellR + numberOr(rules.wall, 6) * 0.5;
  var decisionDt = 1 / numberOr(rules.decisionHz, 10);
  var simDt = 0.1;
  var horizonSteps = 18;
  var now = numberOr(state.time, 0);
  var width = numberOr(map.width, 0);
  var height = numberOr(map.height, 0);
  var liveEnemies = [];
  var i, e;

  for (i = 0; i < enemies.length; i++) {
    e = enemies[i];
    if (e && e.alive !== false) liveEnemies.push(e);
  }

  updateMotionMemory(liveEnemies, now, speed);

  if (!liveEnemies.length) {
    return { heading: me.dir, move: 0, aim: me.gun, fire: false };
  }

  var enemyInfo = [];
  for (i = 0; i < liveEnemies.length; i++) {
    e = liveEnemies[i];
    var dd = distance(me, e);
    var clearNow = apiClear(api, me, e, shellR);
    var score = dd + (clearNow ? -65 : 70);
    score -= Math.min(45, numberOr(e.hits, 0) * 7);
    enemyInfo.push({ enemy: e, distance: dd, direct: clearNow, navScore: score });
  }
  enemyInfo.sort(function(a, b) { return a.navScore - b.navScore; });
  var navEnemy = enemyInfo[0].enemy;

  var navPoint = { x: navEnemy.x, y: navEnemy.y };
  var pathPoints = [];
  if (!apiClear(api, me, navEnemy, tankR + 2) && typeof api.path === "function") {
    try {
      pathPoints = api.path(me, navEnemy) || [];
    } catch (_) {
      pathPoints = [];
    }
  }
  if (pathPoints.length) {
    var pi = 0;
    while (pi < pathPoints.length - 1 && distance(me, pathPoints[pi]) < 42) pi++;
    if (pathPoints[pi] && isFinite(pathPoints[pi].x) && isFinite(pathPoints[pi].y)) {
      navPoint = { x: pathPoints[pi].x, y: pathPoints[pi].y };
    }
  }

  var goal = movementGoal(me, navEnemy, enemyInfo, navPoint, api, tankR);
  var bulletPaths = [];
  for (i = 0; i < bullets.length; i++) {
    var bp = forecastBullet(bullets[i], walls, wallPad, rules, horizonSteps, simDt);
    if (bp) bulletPaths.push(bp);
  }

  var chosenMove = chooseMovement(
    me, goal, navEnemy, enemyInfo, bulletPaths, api,
    speed, bodyTurn, tankR, horizonSteps, simDt, now, width, height
  );

  var shot = chooseShot(
    me, enemyInfo, walls, api, shotSpeed, shellR, wallPad, rules,
    width, height
  );

  var fire = false;
  var aim = me.gun;
  if (shot) {
    aim = shot.angle;
    var angularError = Math.abs(wrapAngle(numberOr(me.gun, me.dir) - shot.angle));
    var tolerance = Math.min(0.05, Math.max(0.018, Math.atan2(tankR + shellR - 2, Math.max(100, shot.range)) * 0.58));
    var cooldown = numberOr(me.cooldown, 0);
    var ammo = numberOr(state.ammo, 0);
    if (cooldown <= decisionDt * 0.25 && ammo > 0 && angularError <= tolerance) {
      fire = selfSafeShot(
        me, shot.angle, chosenMove, walls, wallPad, shellR, tankR,
        speed, bodyTurn, rules, simDt
      );
    }
  }

  return {
    heading: chosenMove.heading,
    move: chosenMove.move,
    aim: aim,
    fire: fire,
    target: shot ? shot.target.id : navEnemy.id,
    waypoint: navPoint
  };
}

function numberOr(v, fallback) {
  return typeof v === "number" && isFinite(v) ? v : fallback;
}
function clamp(v, lo, hi) { return v < lo ? lo : (v > hi ? hi : v); }
function distance(a, b) {
  var dx = a.x - b.x, dy = a.y - b.y;
  return Math.sqrt(dx * dx + dy * dy);
}
function wrapAngle(a) {
  while (a > Math.PI) a -= Math.PI * 2;
  while (a < -Math.PI) a += Math.PI * 2;
  return a;
}
function angleTo(a, b) { return Math.atan2(b.y - a.y, b.x - a.x); }
function apiClear(api, a, b, radius) {
  try { return typeof api.clear !== "function" || api.clear(a, b, radius) !== false; }
  catch (_) { return false; }
}
function unit(x, y) {
  var d = Math.sqrt(x * x + y * y);
  return d > 1e-6 ? { x: x / d, y: y / d } : { x: 1, y: 0 };
}
function rotateAngle(current, desired, maxDelta) {
  var d = wrapAngle(desired - current);
  return current + clamp(d, -maxDelta, maxDelta);
}

function updateMotionMemory(enemies, now, maxSpeed) {
  var seen = Object.create(null);
  for (var i = 0; i < enemies.length; i++) {
    var e = enemies[i];
    var key = String(e.id);
    seen[key] = 1;
    var vx = numberOr(e.vx, 0), vy = numberOr(e.vy, 0);
    var vmag = Math.sqrt(vx * vx + vy * vy);
    if (vmag > maxSpeed * 1.3) { vx *= maxSpeed * 1.3 / vmag; vy *= maxSpeed * 1.3 / vmag; }
    var old = __tankArenaMemory[key];
    var ax = 0, ay = 0;
    if (old && now > old.time + 0.015) {
      var dt = clamp(now - old.time, 0.04, 0.5);
      var dxv = (e.x - old.x) / dt, dyv = (e.y - old.y) / dt;
      var dvmag = Math.sqrt(dxv * dxv + dyv * dyv);
      if (dvmag > maxSpeed * 1.4) { dxv *= maxSpeed * 1.4 / dvmag; dyv *= maxSpeed * 1.4 / dvmag; }
      vx = 0.72 * vx + 0.28 * dxv;
      vy = 0.72 * vy + 0.28 * dyv;
      ax = clamp((vx - numberOr(old.vx, vx)) / dt, -260, 260);
      ay = clamp((vy - numberOr(old.vy, vy)) / dt, -260, 260);
    }
    __tankArenaMemory[key] = { x: e.x, y: e.y, vx: vx, vy: vy, ax: ax, ay: ay, time: now };
  }
}

function predictTank(e, t, width, height, radius) {
  t = clamp(t, 0, 2.8);
  var m = __tankArenaMemory[String(e.id)] || { vx: numberOr(e.vx, 0), vy: numberOr(e.vy, 0), ax: 0, ay: 0 };
  var ta = Math.min(t, 0.38);
  var extra = Math.max(0, t - ta);
  var x = e.x + m.vx * t + 0.5 * m.ax * ta * ta + m.ax * ta * extra;
  var y = e.y + m.vy * t + 0.5 * m.ay * ta * ta + m.ay * ta * extra;
  if (width > 0) x = clamp(x, radius, width - radius);
  if (height > 0) y = clamp(y, radius, height - radius);
  return { x: x, y: y };
}

function movementGoal(me, target, infos, navPoint, api, tankR) {
  var d = distance(me, target);
  var direct = apiClear(api, me, target, tankR + 2);
  var vx, vy;
  if (!direct || d > 560) {
    vx = navPoint.x - me.x;
    vy = navPoint.y - me.y;
  } else {
    var radial = unit(me.x - target.x, me.y - target.y);
    var side = ((numberOr(me.id, 0) % 2) === 0) ? 1 : -1;
    var tangent = { x: -radial.y * side, y: radial.x * side };
    if (d < 260) {
      vx = radial.x * 0.8 + tangent.x * 0.55;
      vy = radial.y * 0.8 + tangent.y * 0.55;
    } else if (d > 480) {
      vx = radial.x * -0.35 + tangent.x;
      vy = radial.y * -0.35 + tangent.y;
    } else {
      vx = tangent.x;
      vy = tangent.y;
    }
  }

  var crowdX = 0, crowdY = 0;
  for (var i = 0; i < infos.length; i++) {
    var other = infos[i].enemy;
    if (other.id === target.id) continue;
    var od = distance(me, other);
    if (od < 340 && od > 1) {
      var w = (340 - od) / 340;
      crowdX += (me.x - other.x) / od * w * 0.8;
      crowdY += (me.y - other.y) / od * w * 0.8;
    }
  }
  vx += crowdX;
  vy += crowdY;
  var g = unit(vx, vy);
  return { x: g.x, y: g.y, angle: Math.atan2(g.y, g.x), direct: direct, distance: d };
}

/* Return the nearest ray collision with an axis aligned wall segment. */
function rayWallHit(x, y, ux, uy, maxDist, walls, pad) {
  var best = null;
  for (var i = 0; i < walls.length; i++) {
    var w = walls[i];
    if (!w || w.length < 4) continue;
    var x1 = w[0], y1 = w[1], x2 = w[2], y2 = w[3];
    var d, cross;
    if (Math.abs(x2 - x1) < 0.01 && Math.abs(y2 - y1) > 0.01 && Math.abs(ux) > 1e-8) {
      var wx = x1;
      var surfX = wx - (ux > 0 ? pad : -pad);
      d = (surfX - x) / ux;
      if (d > 0.005 && d <= maxDist && (!best || d < best.d)) {
        cross = y + uy * d;
        if (cross >= Math.min(y1, y2) - pad && cross <= Math.max(y1, y2) + pad) {
          best = { d: d, x: x + ux * d, y: cross, nx: ux > 0 ? -1 : 1, ny: 0, wall: i };
        }
      }
    } else if (Math.abs(y2 - y1) < 0.01 && Math.abs(x2 - x1) > 0.01 && Math.abs(uy) > 1e-8) {
      var wy = y1;
      var surfY = wy - (uy > 0 ? pad : -pad);
      d = (surfY - y) / uy;
      if (d > 0.005 && d <= maxDist && (!best || d < best.d)) {
        cross = x + ux * d;
        if (cross >= Math.min(x1, x2) - pad && cross <= Math.max(x1, x2) + pad) {
          best = { d: d, x: cross, y: y + uy * d, nx: 0, ny: uy > 0 ? -1 : 1, wall: i };
        }
      }
    }
  }
  return best;
}

function advanceShell(pos, vel, dt, walls, pad) {
  var p = { x: pos.x, y: pos.y }, v = { x: vel.x, y: vel.y };
  var remaining = dt;
  for (var bounce = 0; bounce < 4 && remaining > 1e-5; bounce++) {
    var mag = Math.sqrt(v.x * v.x + v.y * v.y);
    if (mag < 1e-6) break;
    var ux = v.x / mag, uy = v.y / mag;
    var hit = rayWallHit(p.x, p.y, ux, uy, mag * remaining, walls, pad);
    if (!hit) {
      p.x += v.x * remaining;
      p.y += v.y * remaining;
      remaining = 0;
    } else {
      var travelTime = hit.d / mag;
      p.x = hit.x; p.y = hit.y;
      remaining -= travelTime;
      if (hit.nx) v.x = -v.x;
      if (hit.ny) v.y = -v.y;
      var vm = Math.sqrt(v.x * v.x + v.y * v.y);
      if (vm > 0) { p.x += v.x / vm * 0.025; p.y += v.y / vm * 0.025; }
    }
  }
  return { p: p, v: v };
}

function forecastBullet(b, walls, pad, rules, steps, dt) {
  if (!b || !isFinite(b.x) || !isFinite(b.y)) return null;
  var hz = numberOr(rules.hz, 60);
  var age = numberOr(b.age, 0) / hz;
  var life = numberOr(rules.lifetime, 6) - age;
  if (life <= 0) return null;
  var path = [{ x: b.x, y: b.y }];
  var p = { x: b.x, y: b.y };
  var v = { x: numberOr(b.vx, 0), y: numberOr(b.vy, 0) };
  var activeSteps = Math.min(steps, Math.ceil(life / dt));
  for (var s = 1; s <= steps; s++) {
    if (s <= activeSteps) {
      var stepDt = Math.min(dt, Math.max(0, life - (s - 1) * dt));
      var moved = advanceShell(p, v, stepDt, walls, pad);
      p = moved.p; v = moved.v;
      path.push({ x: p.x, y: p.y });
    } else {
      path.push(null);
    }
  }
  return { path: path, owner: b.owner, age: age };
}

function movementCandidates(goalAngle, me) {
  var dirs = [];
  for (var i = 0; i < 16; i++) dirs.push(wrapAngle(goalAngle + i * Math.PI / 8));
  dirs.push(wrapAngle(goalAngle));
  dirs.push(wrapAngle(numberOr(me.dir, 0)));
  var actions = [];
  for (var j = 0; j < dirs.length; j++) {
    actions.push({ heading: dirs[j], move: 1, travelAngle: dirs[j] });
    actions.push({ heading: wrapAngle(dirs[j] + Math.PI), move: -1, travelAngle: dirs[j] });
  }
  actions.push({ heading: numberOr(me.dir, 0), move: 0, travelAngle: numberOr(me.dir, 0), stop: true });
  return actions;
}

function simulateMove(me, action, wallsApi, speed, turn, tankR, steps, dt) {
  var p = { x: me.x, y: me.y };
  var h = numberOr(me.dir, 0);
  var points = [{ x: p.x, y: p.y }];
  var earlyBlocked = false, frozen = false;
  for (var s = 1; s <= steps; s++) {
    if (!frozen && action.move !== 0) {
      h = rotateAngle(h, action.heading, turn * dt);
      var nx = p.x + Math.cos(h) * speed * action.move * dt;
      var ny = p.y + Math.sin(h) * speed * action.move * dt;
      if (!apiClear(wallsApi.api, p, { x: nx, y: ny }, tankR)) {
        if (s <= 5) earlyBlocked = true;
        frozen = true;
      } else {
        p.x = nx; p.y = ny;
      }
    }
    points.push({ x: p.x, y: p.y });
  }
  return { points: points, final: p, earlyBlocked: earlyBlocked };
}

function chooseMovement(me, goal, target, infos, bulletPaths, api, speed, turn, tankR, steps, dt, now, width, height) {
  var actions = movementCandidates(goal.angle, me);
  var best = null;
  var curDist = distance(me, target);
  for (var i = 0; i < actions.length; i++) {
    var action = actions[i];
    var sim = simulateMove(me, action, { api: api }, speed, turn, tankR, steps, dt);
    if (sim.earlyBlocked) continue;
    var p08 = sim.points[Math.min(8, sim.points.length - 1)];
    var displacementX = p08.x - me.x, displacementY = p08.y - me.y;
    var progress = (displacementX * goal.x + displacementY * goal.y) / Math.max(1, speed * 0.8);
    var predTarget = predictTank(target, 0.8, width, height, tankR);
    if (!predTarget || !isFinite(predTarget.x)) predTarget = { x: target.x, y: target.y };
    var rangeEnd = distance(p08, predTarget);
    var desiredRange = goal.direct ? 410 : Math.max(260, curDist - 180);
    var rangePenalty = Math.abs(rangeEnd - desiredRange) / 170;
    var score = progress * 1.05 - rangePenalty * 0.28;
    if (action.stop) score -= 0.16;

    for (var j = 0; j < infos.length; j++) {
      var other = infos[j].enemy;
      if (other.id === me.id) continue;
      var od = distance(sim.final, other);
      if (od < 80) score -= (80 - od) * 0.035;
    }

    var bulletRisk = 0;
    for (var b = 0; b < bulletPaths.length; b++) {
      var bpath = bulletPaths[b].path;
      for (var s = 1; s < bpath.length && s <= sim.points.length - 1; s++) {
        if (!bpath[s]) continue;
        var own = sim.points[s];
        var d = distance(own, bpath[s]);
        if (d < 25) bulletRisk += (25 - d) * 0.7 + 18;
        else if (d < 58) bulletRisk += (58 - d) * 0.11;
        else if (d < 100) bulletRisk += (100 - d) * 0.025;
      }
    }
    score -= bulletRisk;
    if (!action.stop) score += safeRandom(api) * 0.018;
    if (!best || score > best.score) best = { heading: wrapAngle(action.heading), move: action.move, score: score, points: sim.points };
  }

  if (!best) {
    var fallback = angleTo(me, { x: goal.x + me.x, y: goal.y + me.y });
    return { heading: fallback, move: 0, points: [{ x: me.x, y: me.y }] };
  }
  return best;
}

function safeRandom(api) {
  try { return typeof api.random === "function" ? api.random() : 0.5; }
  catch (_) { return 0.5; }
}

function chooseShot(me, enemyInfo, walls, api, shotSpeed, shellR, wallPad, rules, width, height) {
  var best = null;
  for (var i = 0; i < enemyInfo.length; i++) {
    var e = enemyInfo[i].enemy;
    var direct = directIntercept(me, e, shotSpeed, width, height, numberOr(rules.radius, 18));
    if (direct && apiClear(api, me, direct.point, shellR)) {
      var directScore = shotScore(me, e, direct.time, direct.angle, true);
      if (!best || directScore > best.score) {
        best = { angle: direct.angle, target: e, range: direct.range, time: direct.time, score: directScore, point: direct.point };
      }
    } else {
      var ric = ricochetCandidates(me, e, walls, shotSpeed, shellR, wallPad, width, height, rules);
      for (var r = 0; r < ric.length; r++) {
        var ricScore = shotScore(me, e, ric[r].time, ric[r].angle, false) - 0.12;
        if (!best || ricScore > best.score) {
          best = { angle: ric[r].angle, target: e, range: ric[r].range, time: ric[r].time, score: ricScore, point: ric[r].point, bounce: true };
        }
      }
    }
  }
  return best;
}

function directIntercept(me, enemy, speed, width, height, tankR) {
  var t = clamp(distance(me, enemy) / speed, 0.05, 2.8);
  var p;
  for (var i = 0; i < 7; i++) {
    p = predictTank(enemy, t, width, height, tankR);
    var nt = distance(me, p) / speed;
    if (!isFinite(nt)) return null;
    t = clamp(nt, 0.04, 2.8);
  }
  p = predictTank(enemy, t, width, height, tankR);
  return { angle: angleTo(me, p), point: p, time: t, range: distance(me, p) };
}

function shotScore(me, enemy, t, angle, direct) {
  var d = distance(me, enemy);
  var threat = 1 + Math.min(0.22, numberOr(enemy.hits, 0) * 0.04);
  var align = Math.abs(wrapAngle(angle - numberOr(me.gun, me.dir)));
  return threat * 2.4 - t * 0.42 - align * 0.06 + (direct ? 0.28 : 0) - d * 0.00015;
}

function ricochetCandidates(me, enemy, walls, shotSpeed, shellR, pad, width, height, rules) {
  var out = [];
  var tankR = numberOr(rules.radius, 18);
  for (var wi = 0; wi < walls.length; wi++) {
    var w = walls[wi];
    if (!w || w.length < 4) continue;
    var vertical = Math.abs(w[2] - w[0]) < 0.01 && Math.abs(w[3] - w[1]) > 0.01;
    var horizontal = Math.abs(w[3] - w[1]) < 0.01 && Math.abs(w[2] - w[0]) > 0.01;
    if (!vertical && !horizontal) continue;
    var wallCoord = vertical ? w[0] : w[1];
    var toWall = vertical ? wallCoord - me.x : wallCoord - me.y;
    if (Math.abs(toWall) < pad + 10) continue;
    var initial = clamp(distance(me, enemy) / shotSpeed, 0.12, 2.7);
    var p = null, image = null, t = initial, surf = 0;
    for (var it = 0; it < 5; it++) {
      p = predictTank(enemy, t, width, height, tankR);
      var towardSign = vertical ? (wallCoord - me.x >= 0 ? 1 : -1) : (wallCoord - me.y >= 0 ? 1 : -1);
      surf = wallCoord - towardSign * pad;
      image = vertical
        ? { x: 2 * surf - p.x, y: p.y }
        : { x: p.x, y: 2 * surf - p.y };
      var nd = distance(me, image);
      t = clamp(nd / shotSpeed, 0.08, 2.8);
    }
    p = predictTank(enemy, t, width, height, tankR);
    image = vertical
      ? { x: 2 * surf - p.x, y: p.y }
      : { x: p.x, y: 2 * surf - p.y };
    var dx = image.x - me.x, dy = image.y - me.y;
    var rayLen = Math.sqrt(dx * dx + dy * dy);
    if (rayLen < 80 || t > 2.8) continue;
    var ux = dx / rayLen, uy = dy / rayLen;
    var along;
    if (vertical) {
      if (Math.abs(ux) < 1e-6) continue;
      along = (surf - me.x) / ux;
    } else {
      if (Math.abs(uy) < 1e-6) continue;
      along = (surf - me.y) / uy;
    }
    if (along <= 20 || along >= rayLen - 10) continue;
    var bx = me.x + ux * along, by = me.y + uy * along;
    var cross = vertical ? by : bx;
    if (cross < (vertical ? Math.min(w[1], w[3]) : Math.min(w[0], w[2])) - 2 ||
        cross > (vertical ? Math.max(w[1], w[3]) : Math.max(w[0], w[2])) + 2) continue;

    var hit = rayWallHit(me.x, me.y, ux, uy, rayLen + 8, walls, pad);
    if (!hit || Math.abs(hit.x - bx) + Math.abs(hit.y - by) > 14) continue;

    var rx = ux, ry = uy;
    if (vertical) rx = -rx; else ry = -ry;
    var post = { x: bx + rx * 1.5, y: by + ry * 1.5 };
    var remain = distance(post, p);
    if (remain > 8) {
      var secondHit = rayWallHit(post.x, post.y, rx, ry, Math.max(1, remain - 4), walls, pad);
      if (secondHit) continue;
    }
    var finalT = (along + remain + 1.5) / shotSpeed;
    if (finalT > 2.8) continue;
    var finalPred = predictTank(enemy, finalT, width, height, tankR);
    var miss = distance(finalPred, { x: bx + rx * (along + remain), y: by + ry * (along + remain) });
    if (miss > tankR + shellR + 4) continue;
    out.push({
      angle: Math.atan2(uy, ux),
      point: finalPred,
      time: finalT,
      range: along + remain
    });
  }
  return out;
}

function simulateSelfPath(me, action, speed, turn, tankR, rules, dt, steps) {
  var points = [{ x: me.x, y: me.y }];
  var p = { x: me.x, y: me.y };
  var h = numberOr(me.dir, 0);
  for (var s = 1; s <= steps; s++) {
    if (action && action.move !== 0 && action.heading !== undefined) {
      h = rotateAngle(h, action.heading, turn * dt);
      p = { x: p.x + Math.cos(h) * speed * action.move * dt, y: p.y + Math.sin(h) * speed * action.move * dt };
    }
    points.push({ x: p.x, y: p.y });
  }
  return points;
}

function selfSafeShot(me, angle, movement, walls, pad, shellR, tankR, speed, turn, rules, dt) {
  var bulletSpeed = numberOr(rules.shotSpeed, 315);
  var startOffset = tankR + shellR + 2;
  var p = { x: me.x + Math.cos(angle) * startOffset, y: me.y + Math.sin(angle) * startOffset };
  var v = { x: Math.cos(angle) * bulletSpeed, y: Math.sin(angle) * bulletSpeed };
  var own = simulateSelfPath(me, movement, speed, turn, tankR, rules, dt, 16);
  for (var s = 1; s <= 16; s++) {
    var moved = advanceShell(p, v, dt, walls, pad);
    p = moved.p; v = moved.v;
    var mep = own[s];
    if (distance(p, mep) < tankR + shellR + 4) return false;
  }
  return true;
}

if (typeof module !== "undefined" && module.exports) module.exports = decide;


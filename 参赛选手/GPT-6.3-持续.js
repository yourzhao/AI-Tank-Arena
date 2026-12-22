// 藏锋.js · AI 坦克竞技场 v1
// 轨迹以秒为单位。每局只在本脚本的闭包中记忆，地图和输入对象均只读。
var cangFeng = (function () {
  "use strict";
  const PI = Math.PI,
    TAU = PI * 2,
    abs = Math.abs,
    min = Math.min,
    max = Math.max;
  const cos = Math.cos,
    sin = Math.sin,
    atan = Math.atan2,
    sqrt = Math.sqrt,
    floor = Math.floor;
  const clip = (x, a, b) => (x < a ? a : x > b ? b : x);
  const norm = (x, y) => sqrt(x * x + y * y);
  const wrap = (a) => a - TAU * floor((a + PI) / TAU);
  const distance = (a, b) => norm(a.x - b.x, a.y - b.y);
  let game,
    rules,
    map,
    me,
    helpers,
    selfX,
    selfY,
    bodyAngle,
    gunAngle,
    cols,
    rows,
    cells,
    tile,
    shotSpeed,
    speed,
    hz,
    period,
    step,
    rotation,
    spin,
    frames,
    hitRadius,
    hullGap,
    shellGap;
  let walls,
    grid,
    gridCols,
    gridRows,
    cell,
    serial = 0,
    nx = 0,
    ny = 0,
    round = 0,
    face = null;
  let memory,
    prevTime = -1,
    previous,
    tick,
    hand,
    glue,
    stuck,
    lastThrottle,
    lastTarget,
    lastAim;
  let start, from, depth, queue, count, shelter, goal, duel, focus, foes, lead, urgency, protect, alive, pursue;
  let bins, hot, cap, salvo, muzzle, bounceLag, lastBullets, ready, offer, cornerTime;
  let available, nextSlot, expires, used;
  let fit, observed, sub, drift, cache;

  // 空间索引。把墙段放入连同车体半径一起扩展过的格子。
  function setup() {
    cols = map.cols;
    rows = map.rows;
    cells = cols * rows;
    tile = map.cell || 100;
    cell = tile * max(1, Math.ceil(sqrt(cells / 1450)));
    gridCols = Math.ceil(map.width / cell);
    gridRows = Math.ceil(map.height / cell);
    grid = [];
    walls = [];
    for (let i = 0; i < gridCols * gridRows; i++) grid.push([]);
    for (let i = 0; i < map.walls.length; i++) {
      let a = map.walls[i],
        v = abs(a[0] - a[2]) < 0.0001;
      let x = min(a[0], a[2]),
        y = min(a[1], a[3]),
        u = max(a[0], a[2]),
        z = max(a[1], a[3]);
      let w = { v: v, k: v ? x : y, l: v ? y : x, h: v ? z : u, m: 0, o: false };
      if (!v && z - y > 0.0001) {
        let len = norm(u - x, z - y);
        w.o = true;
        w.x = a[0];
        w.y = a[1];
        w.c = (a[2] - a[0]) / len;
        w.s = (a[3] - a[1]) / len;
        w.l = 0;
        w.h = len;
      }
      walls.push(w);
      let r = hullGap + 3;
      let x0 = max(0, floor((x - r) / cell)),
        x1 = min(gridCols - 1, floor((u + r) / cell));
      let y0 = max(0, floor((y - r) / cell)),
        y1 = min(gridRows - 1, floor((z + r) / cell));
      for (let j = y0; j <= y1; j++)
        for (let k = x0; k <= x1; k++) {
          if (w.o && abs(((j + 0.5) * cell - w.y) * w.c - ((k + 0.5) * cell - w.x) * w.s) > cell * 0.71 + r)
            continue;
          grid[k + j * gridCols].push(w);
        }
    }
    from = new Int32Array(cells);
    depth = new Int32Array(cells);
    queue = new Int32Array(cells);
    start = -1;
    shelter = -1;
    goal = null;
    count = 0;
    memory = [];
    previous = [];
    lastBullets = {};
    tick = 0;
    glue = stuck = 0;
    lastThrottle = 0;
    lastTarget = -1;
    lastAim = gunAngle;
    hand = helpers.random() < 0.5 ? -1 : 1;
    muzzle = rules.radius + rules.shell + 3;
    bounceLag = 0;
    fit = [0, 0, 0, 0, 0, 0, 0, 0, 0];
    observed = 0;
    sub = -1;
    drift = 0;
    salvo = { id: -1, t: -10, a: 0 };
  }

  // 沿单位射线逐格求与胶囊形墙体的第一次接触，顺带保存接触法线。
  function ray(x, y, dx, dy, limit, r) {
    let i = clip(floor(x / cell), 0, gridCols - 1),
      j = clip(floor(y / cell), 0, gridRows - 1);
    let sx = dx < 0 ? -1 : 1,
      sy = dy < 0 ? -1 : 1;
    let rx = abs(dx) < 1e-10 ? 1e10 : cell / abs(dx),
      ry = abs(dy) < 1e-10 ? 1e10 : cell / abs(dy);
    let tx = rx * (dx < 0 ? x / cell - i : i + 1 - x / cell),
      ty = ry * (dy < 0 ? y / cell - j : j + 1 - y / cell);
    let key = ++serial,
      best = limit,
      r2 = r * r;
    nx = ny = round = 0;
    face = null;
    for (let c = 0; c < gridCols + gridRows + 1; c++) {
      let list = grid[i + j * gridCols];
      for (let q = 0; q < list.length; q++) {
        let w = list[q];
        if (w.m === key) continue;
        w.m = key;
        let s = w.v,
          u = (s ? x : y) - w.k,
          a = s ? dx : dy;
        if (w.o) {
          u = (y - w.y) * w.c - (x - w.x) * w.s;
          a = dy * w.c - dx * w.s;
        }
        if ((u > r && (a >= 0 || u + a * best > r)) || (u < -r && (a <= 0 || u + a * best < -r))) continue;
        let v = s ? y : x,
          b = s ? dy : dx,
          lo = w.l,
          hi = w.h;
        if (w.o) {
          v = (x - w.x) * w.c + (y - w.y) * w.s;
          b = dx * w.c + dy * w.s;
        }
        if (
          (v < lo - r && (b <= 0 || v + b * best < lo - r)) ||
          (v > hi + r && (b >= 0 || v + b * best > hi + r))
        )
          continue;
        let t = 0,
          sign = u < 0 ? -1 : 1;
        if (abs(u) > r) t = (sign * r - u) / a;
        let z = v + t * b;
        if (z >= lo && z <= hi) {
          if (u * a >= 0 || t >= best) continue;
          best = max(0, t);
          nx = s ? sign : 0;
          ny = s ? 0 : sign;
          round = 0;
          face = w;
          if (w.o) {
            nx = -sign * w.s;
            ny = sign * w.c;
          }
        } else {
          let e = v - (z < lo ? lo : hi),
            dot = u * a + e * b,
            side = u * b - e * a;
          if (dot >= 0 || side * side >= r2) continue;
          t = max(0, -dot - sqrt(r2 - side * side));
          if (t >= best) continue;
          let h = u + t * a,
            k = e + t * b,
            f = 1 / max(0.001, sqrt(h * h + k * k));
          best = t;
          nx = (s ? h : k) * f;
          ny = (s ? k : h) * f;
          round = 1;
          face = w;
          if (w.o) {
            nx = (k * w.c - h * w.s) * f;
            ny = (k * w.s + h * w.c) * f;
          }
        }
      }
      if (tx >= best && ty >= best) break;
      if (tx < ty) {
        i += sx;
        if (i < 0 || i >= gridCols) break;
        tx += rx;
      } else {
        j += sy;
        if (j < 0 || j >= gridRows) break;
        ty += ry;
      }
    }
    return best;
  }

  function clear(x, y, u, v, r) {
    let a = u - x,
      b = v - y,
      l = norm(a, b);
    return l < 0.001 || ray(x, y, a / l, b / l, l, r) >= l - 0.01;
  }

  // 遮住中心线的墙所占的角区间。取最近一端的外切线，检查露出的车体边缘。
  function tangent(x, y, dx, dy, w, r) {
    let low = 10,
      high = -10;
    for (let i = 0; i < 2; i++) {
      let a = i ? w.h : w.l,
        u = (w.v ? w.k : a) - x,
        v = (w.v ? a : w.k) - y;
      if (w.o) {
        u = w.x + a * w.c - x;
        v = w.y + a * w.s - y;
      }
      let base = atan(v * dx - u * dy, u * dx + v * dy),
        span = Math.asin(min(1, r / norm(u, v)));
      low = min(low, base - span);
      high = max(high, base + span);
    }
    return abs(low) < abs(high) ? low : high;
  }

  function slide(p) {
    let x = p.x,
      y = p.y;
    let list = grid[clip(floor(x / cell), 0, gridCols - 1) + clip(floor(y / cell), 0, gridRows - 1) * gridCols];
    for (let j = 0; j < list.length; j++) {
      let w = list[j],
        s = w.v,
        u = (s ? x : y) - w.k;
      if (w.o) {
        let t = clip((x - w.x) * w.c + (y - w.y) * w.s, 0, w.h);
        let a = x - w.x - w.c * t,
          b = y - w.y - w.s * t,
          d = a * a + b * b;
        if (d < hullGap * hullGap && d > 0.00001) {
          let k = hullGap / sqrt(d) - 1;
          x += k * a;
          y += k * b;
        }
        continue;
      }
      if (u >= hullGap || u <= -hullGap) continue;
      let v = s ? y : x,
        h = v < w.l ? v - w.l : v > w.h ? v - w.h : 0,
        d = u * u + h * h;
      if (d < hullGap * hullGap && d > 0.00001) {
        let k = hullGap / sqrt(d) - 1;
        x += k * (s ? u : h);
        y += k * (s ? h : u);
      }
    }
    p.x = x;
    p.y = y;
  }

  // 单个决策周期内先转车身再平移，允许倒车时保持炮塔独立。
  function advance(p, h, m, fine) {
    let d = wrap(h - p.d),
      z = clip(d, -rotation, rotation);
    if (m) {
      if (fine) {
        for (let k = 1; k <= frames; k++) {
          let a = p.d + clip(d, (-k * rotation) / frames, (k * rotation) / frames);
          p.x += ((m * step) / frames) * cos(a);
          p.y += ((m * step) / frames) * sin(a);
          if (k === frames || k === frames >> 1) slide(p);
        }
      } else {
        let a = p.d + z * min(1, 1 + 0.5 / frames - (0.5 * abs(z)) / rotation);
        let f = m * step * (1 - (z * z) / 24);
        p.x += f * cos(a);
        p.y += f * sin(a);
        slide(p);
      }
    }
    p.d = wrap(p.d + z);
  }

  // 同一套反射计算用于来弹、自弹和准星。段坐标外推到 t=0，方便求相对速度。
  function trace(x, y, a, b, v, t, end, allowed, kind, id) {
    let out = [],
      unc = 0,
      soft = 0;
    for (let i = 0; i <= min(allowed, 10) && t < end - 0.0001; i++) {
      let reach = (end - t) * v,
        len = ray(x, y, a, b, reach, shellGap);
      let z = t + len / v,
        vx = v * a,
        vy = v * b;
      let q = {
        x: x - t * vx,
        y: y - t * vy,
        u: vx,
        v: vy,
        l: t,
        h: z,
        n: i,
        p: unc,
        c: soft,
        k: kind,
        id: id,
        edge: 1e6,
        cap: 0,
        glance: 1
      };
      out.push(q);
      if (len >= reach - 0.001 || i >= allowed) break;
      x += len * a;
      y += len * b;
      let along = face.v ? y : x;
      if (face.o) along = (x - face.x) * face.c + (y - face.y) * face.s;
      q.edge = min(along - face.l, face.h - along);
      q.cap = round;
      let dot = a * nx + b * ny;
      q.glance = -dot;
      let extra = sub > 0 ? (Math.ceil(z * hz * sub - 1e-7) / (hz * sub) - z) * v : sub < 0 ? bounceLag : 0;
      extra = max(0, extra);
      if (round && sub > 0 && extra < -shellGap * dot) {
        let u = nx * shellGap + a * extra,
          w = ny * shellGap + b * extra,
          g = norm(u, w);
        if (g > 0.001) {
          x += (u / g - nx) * shellGap;
          y += (w / g - ny) * shellGap;
          nx = u / g;
          ny = w / g;
          dot = a * nx + b * ny;
        }
      } else if (!round) {
        x += extra * (a - dot * nx);
        y += extra * (b - dot * ny);
      }
      let f = 2 * dot;
      x += nx * 0.004;
      y += ny * 0.004;
      a -= f * nx;
      b -= f * ny;
      t = z + extra / v;
      unc += round ? 3.8 : sub < 0 ? 1.1 : 0.44;
      if (round || q.edge < shellGap * 0.82) soft = 1;
    }
    return out;
  }

  function near2(p, x, y, u, v, l, h) {
    let a = p.x - x,
      b = p.y - y,
      c = p.u - u,
      d = p.v - v;
    let t = -(a * c + b * d) / (c * c + d * d + 0.00001);
    if (t < l) t = l;
    else if (t > h) t = h;
    a += t * c;
    b += t * d;
    return a * a + b * b;
  }

  function project(x, y, a, kind, id, end) {
    return trace(
      x,
      y,
      cos(a),
      sin(a),
      shotSpeed,
      -muzzle / shotSpeed,
      min(end, rules.lifetime),
      rules.bounces,
      kind,
      id
    );
  }

  // 用观测到的新弹和碰撞学习炮口偏移、反射时损失的行程以及每帧的碰撞采样次数。
  function calibrate() {
    let last = lastBullets,
      now = {};
    for (let i = 0; i < game.bullets.length; i++) {
      let b = game.bullets[i],
        p = last[b.id],
        v = norm(b.vx, b.vy);
      if (v < 1) continue;
      if (!p && !b.bounces && b.age <= frames + 1) {
        let e = previous[b.owner];
        if (e) {
          let u = b.x - e.x,
            w = b.y - e.y,
            k = (u * b.vx + w * b.vy) / v - (v * b.age) / hz;
          if (k >= -1 && k < 40 && abs(u * b.vy - w * b.vx) < 4 * v) muzzle = muzzle * 0.36 + 0.64 * max(0, k);
          if (e.gun !== undefined) {
            let da = abs(wrap(atan(b.vy, b.vx) - e.gun));
            if (da < rules.turret / hz + 0.02) drift = max(da, drift * 0.95);
          }
        }
      } else if (p && b.bounces === p.bounces + 1 && b.age > p.age) {
        let dx = p.vx / v,
          dy = p.vy / v,
          d = ((b.age - p.age) * v) / hz;
        let len = ray(p.x, p.y, dx, dy, d + 2, shellGap);
        let dot = dx * nx + dy * ny;
        if (face && !round && dot < -0.35 && abs((b.vx * nx + b.vy * ny) / v + dot) < 0.002) {
          let miss = d - len + ((b.x - p.x - dx * len) * nx + (b.y - p.y - dy * len) * ny) / dot;
          if (miss >= -0.35 && miss <= v / hz + 0.36) {
            bounceLag = 0.76 * bounceLag + 0.24 * max(0, miss);
            observed = min(16, observed * 0.94 + 1);
            let best = 1e5,
              which = -1;
            for (let k = 0; k < fit.length; k++) {
              let delta = k ? (Math.ceil((len * hz * k) / v - 1e-7) * v) / (hz * k) - len : 0;
              fit[k] = 0.94 * fit[k] + min(2, abs(delta - miss));
              if (fit[k] < best) {
                best = fit[k];
                which = k;
              }
            }
            sub = observed > 2.6 && best < 0.22 * observed ? which : -1;
          }
        }
      }
      now[b.id] = { x: b.x, y: b.y, vx: b.vx, vy: b.vy, age: b.age, bounces: b.bounces };
    }
    lastBullets = now;
  }

  function index(x, y) {
    return clip(floor(y / tile), 0, rows - 1) * cols + clip(floor(x / tile), 0, cols - 1);
  }

  function center(i) {
    return { x: ((i % cols) + 0.5) * tile, y: (floor(i / cols) + 0.5) * tile };
  }

  // 只有换格时才重建最短路树。每一格存下回到起点的第一步。
  function flood() {
    let n = index(selfX, selfY);
    if (n === start) return;
    start = n;
    count = 1;
    queue[0] = n;
    from.fill(-1);
    depth[n] = 0;
    from[n] = n;
    for (let i = 0; i < count && i < 4096; i++) {
      let k = queue[i],
        ns = map.graph[k];
      for (let j = 0; j < ns.length; j++) {
        let q = ns[j];
        if (from[q] !== -1) continue;
        queue[count++] = q;
        from[q] = k;
        depth[q] = depth[k] + 1;
      }
    }
  }

  // 沿最短路回溯，找最远的可直达路点。过拐角要给车身留出空间。
  function route(to) {
    let n = index(to.x, to.y);
    if (clear(selfX, selfY, to.x, to.y, hullGap + 0.45)) return { x: to.x, y: to.y };
    if (from[n] < 0) return helpers.path(me, to)[0] || center(start);
    let k = 0;
    for (; k < 4096 && depth[n] > 6; k++) n = from[n];
    for (; n !== start && k < 4104; k++, n = from[n]) {
      let p = center(n);
      if (clear(selfX, selfY, p.x, p.y, hullGap + 0.5)) return p;
      if (depth[n] === 1) {
        let a = center(start),
          b = { x: (a.x + p.x) * 0.5, y: (a.y + p.y) * 0.5 };
        if (clear(selfX, selfY, b.x, b.y, hullGap + 0.3)) return b;
      }
    }
    return center(start);
  }

  // 区分撞墙不动和小范围反复折返，分别用回正和提高路径权重脱困。
  function remember() {
    let own = previous[me.id];
    if (own) {
      let delta = distance(me, own);
      glue = delta < step * 0.24 && abs(own.m) > 0.4 ? glue + 1 : max(0, glue - 2);
    }
    let pos = memory[tick % 18];
    stuck = pos && distance(me, pos) < 27 ? min(24, stuck + 1) : max(0, stuck - 1);
    memory[tick % 18] = { x: selfX, y: selfY };
    if (glue === 5 || stuck === 9) {
      hand = -hand;
      shelter = -1;
    }
  }

  // 统计活跃弹位，估计敌车的转向、急停和换向习惯。当前主要威胁与射击目标可以不同。
  function sense() {
    alive = game.enemies.length;
    duel = alive === 1;
    foes = [];
    let top = 0,
      score = -1e9;
    used = [];
    expires = [];
    for (let b of game.bullets) used[b.owner] = (used[b.owner] || 0) + 1;
    for (let e of game.enemies) {
      let o = previous[e.id],
        x = e.x,
        y = e.y,
        j = index(x, y);
      let d = norm(x - selfX, y - selfY),
        a = atan(y - selfY, x - selfX),
        side = abs(wrap(e.gun - a - PI));
      let los = clear(selfX, selfY, x, y, shellGap),
        reach = clear(selfX, selfY, x, y, hullGap);
      let len = reach ? d : max(d, (from[j] === -1 ? 1000 : depth[j]) * tile);
      let cd = e.cooldown || 0,
        empty = (used[e.id] || 0) >= rules.maxShots;
      let wait = max(cd, empty ? 0.63 : 0, max(0, side - 0.13) / rules.turret);
      let z = o ? 1 / period : 0,
        vx = o ? (x - o.x) * z : e.vx,
        vy = o ? (y - o.y) * z : e.vy;
      let sx = 0.64 * e.vx + 0.36 * vx,
        sy = 0.64 * e.vy + 0.36 * vy;
      let delta = o ? norm(sx - o.sx, sy - o.sy) : 0;
      let steady = o ? 0.71 * o.steady + 0.29 * max(0, 1 - delta / speed) : 0.55;
      let turn = o ? clip(wrap(e.dir - o.dir), -rotation, rotation) : 0;
      let idle = o && x === o.x && y === o.y && e.gun === o.gun && e.shots === o.shots ? o.idle + 1 : 0;
      let dodge = o ? o.dodge * 0.97 : 0;
      if (o && o.sx * sx + o.sy * sy < -0.35 * speed * speed) dodge = min(1, dodge + 0.37);
      if (o && o.checkAt && game.time >= o.checkAt) dodge = min(1, dodge + 0.39);
      // 对方炮塔停止转动时，反推它通常给运动目标留多大的提前量。
      let track = o ? o.track : 0.48,
        old = previous[me.id];
      if (o && old && los && side < 0.55 && abs(wrap(e.gun - o.gun)) < spin * 0.97) {
        let u = cos(e.gun),
          v = sin(e.gun),
          s = u * old.vy - v * old.vx;
        if (abs(s) > speed * 0.42) {
          let t = ((old.x - x) * v - (old.y - y) * u) / s,
            k = t / (period + d / shotSpeed);
          if (k >= -0.42 && k <= 1.64) track = 0.73 * track + 0.27 * clip(k, 0, 1.1);
        }
      }
      let snap = los && d < max(200, shotSpeed * 0.5) && wait < 0.25;
      let rank =
        380 -
        len +
        (los ? 145 : 0) +
        (snap ? 136 : 0) +
        min(85, wait * 96) +
        (lastTarget === e.id ? 58 : 0) +
        e.kills * 16;
      let f = {
        b: e,
        x,
        y,
        d,
        a,
        len,
        side,
        los,
        reach,
        cd,
        empty,
        wait,
        sx,
        sy,
        steady,
        turn,
        rank,
        track,
        idle,
        dodge,
        ux: cos(e.dir),
        uy: sin(e.dir),
        moving: norm(sx, sy),
        path: null
      };
      foes.push(f);
      if (rank > score) {
        score = rank;
        focus = f;
      }
      top = max(top, e.kills);
      let checkAt = o && o.checkAt > game.time ? o.checkAt : 0;
      previous[e.id] = {
        x,
        y,
        sx,
        sy,
        steady,
        dir: e.dir,
        gun: e.gun,
        track,
        shots: e.shots,
        idle,
        dodge,
        checkAt
      };
    }
    foes.sort((a, b) => b.rank - a.rank);
    lead = me.kills - top;
    let left = game.remaining,
      travel = focus.len / speed;
    urgency = lead > 0 ? 0 : clip((max(8, travel + 5) - left) / max(4, travel * 0.6 + 3), 0, 1);
    protect = lead > 0 && (duel || left < 15 || lead > 1 || me.kills >= 2);
    ready = game.ammo > 0 && me.cooldown < 0.0001;
  }

  // 短期保留观测速度和转向，远期对不稳定的速度降权，投影位置沿墙滑动。
  function future(e, t) {
    if (t <= 0) return e;
    let p = e.path;
    if (!p) p = e.path = [{ x: e.x, y: e.y, u: e.sx, v: e.sy }];
    let f = min(t / period, 17),
      k = floor(f),
      a = f - k;
    while (p.length <= k + 1) {
      let i = p.length,
        q = p[i - 1],
        r = e.turn * (i === 1 ? 0.49 : i === 2 ? 0.23 : 0.04);
      let c = 1 - r * r * 0.5,
        u = q.u * c - q.v * r,
        v = q.v * c + q.u * r;
      let w = i < 3 ? 1 : (0.51 + 0.48 * e.steady) * max(0.52, 1 - 0.036 * (i - 3));
      let h = { x: q.x + u * period * w, y: q.y + v * period * w, u, v };
      slide(h);
      p.push(h);
    }
    let q = p[k],
      r = p[k + 1];
    return { x: q.x + (r.x - q.x) * a, y: q.y + (r.y - q.y) * a };
  }

  // 领先时在可达区域中比较掩体，远离多辆敌车的共同射界，避免困进死路。
  function refuge() {
    let best = -1e9,
      choice = start,
      ideal = 930;
    for (let i = 0; i < min(count, 48); i++) {
      let j = queue[i],
        steps = depth[j];
      if (steps > 7) break;
      let p = center(j),
        ns = map.graph[j].length;
      let close = 1e6,
        tax = (ns < 2 ? 70 : ns === 2 ? 7 : 0) + steps * 15 - (j === shelter ? 23 : 0);
      for (let e of foes) {
        let d = distance(p, e);
        close = min(close, d);
        if (d < 395) tax += 0.62 * (395 - d);
        if (min(close, ideal) * 0.53 - tax <= best) break;
        if (d < 600 && clear(p.x, p.y, e.x, e.y, shellGap)) tax += 115 + max(0, 360 - d) * 0.45;
      }
      let v = min(close, ideal) * 0.53 - max(0, close - ideal) * 0.52 - tax;
      if (v > best) {
        choice = j;
        best = v;
      }
    }
    shelter = choice;
  }

  // 独胜优先。在有击杀优势时找掩体，落后或打平时主动接敌。
  function navigate() {
    if (protect) {
      if (shelter < 0 || tick % 6 === 0 || from[shelter] < 0) refuge();
      goal = route(center(shelter));
    } else {
      shelter = -1;
      goal = route(focus);
    }
    pursue = !protect && !focus.los && stuck > 6 && game.time - salvo.t > 1.4;
    if (glue > 4) {
      let c = center(start);
      if (distance(c, me) > 19) goal = c;
    }
  }

  // 把弹道按决策时间分桶。k 为 0 表示实弹，1 是敌人此刻可能射出的弹，2 是准备发射的自弹，3 是擦角的备选轨迹。
  function distribute(arr) {
    for (let p of arr) {
      let t = max(0, p.l),
        h = min(cap * period, p.h);
      if (h <= t || (p.k === 2 && !p.n)) continue;
      let min2 = near2(p, selfX, selfY, 0, 0, t, h);
      if (min2 > (hitRadius + 23 + h * speed) ** 2) continue;
      let i = floor(t / period),
        last = min(cap - 1, floor(h / period));
      for (; i <= last; i++) {
        let l = max(t, i * period),
          z = min(h, (i + 1) * period);
        let rr = hitRadius + 19 + z * speed;
        if (l >= z || near2(p, selfX, selfY, 0, 0, l, z) > rr * rr) continue;
        let q = bins[i];
        if (q.length >= 10 && p.k) continue;
        q.push({
          x: p.x,
          y: p.y,
          u: p.u,
          v: p.v,
          l,
          h: z,
          k: p.k,
          n: p.n,
          c: p.c,
          pad: min(7, p.p + (p.c ? 3 : 0)),
          id: p.id
        });
        // 较晚才折返的实弹若会掠过当前位置，提前转向，给贴墙倒车留出时间。
        if (p.k !== 1 && (i < 6 || min2 < (hitRadius + 10) ** 2)) hot = max(hot, i <= 3 ? 2 : 1);
      }
    }
  }

  // 所有在场炮弹一视同仁，包括自己的反弹和已被淘汰者留下的炮弹。
  function incoming() {
    cap = clip(Math.ceil(0.82 / period), 6, 10);
    bins = [];
    hot = 0;
    for (let i = 0; i < cap; i++) bins.push([]);
    let examined = 0;
    for (let b of game.bullets) {
      let v = norm(b.vx, b.vy),
        left = rules.lifetime - b.age / hz,
        life = min(left, cap * period);
      if (v < 1 || life <= 0) continue;
      let near = distance(me, b) <= (v + speed) * life + hitRadius + 15;
      let watch = used[b.owner] >= rules.maxShots || (b.owner === me.id && game.ammo === 1);
      if (watch) expires[b.owner] = min(expires[b.owner] || 99, left);
      if (!near && !watch) continue;
      let remain = rules.bounces - b.bounces;
      let a = trace(b.x, b.y, b.vx / v, b.vy / v, v, 0, life, min(remain, examined > 85 ? 2 : 7), 0, b.id);
      examined += a.length;
      if (watch && a.length === remain + 1) {
        let end = a[a.length - 1].h;
        if (end < life - 0.00001) expires[b.owner] = min(expires[b.owner], end);
      }
      if (!near) continue;
      distribute(a);
      for (let p of a) {
        if (!p.cap || p.h > 0.57 || p.glance > 0.72) continue;
        // 擦过圆角时，离散碰撞有可能漏过切点，保留短暂的直行假设。
        distribute([
          {
            x: p.x,
            y: p.y,
            u: p.u,
            v: p.v,
            l: p.h,
            h: min(life, p.h + 0.38),
            n: p.n,
            p: 1.8,
            c: 1,
            k: 3,
            id: p.id
          }
        ]);
        break;
      }
    }
    // 四发占满后，以最先耗尽反弹次数或寿命的炮弹估算恢复弹位的时间。
    nextSlot = expires[me.id] || 99;
    available = max(me.cooldown, game.ammo ? 0 : min(0.9, nextSlot));
    for (let e of foes)
      if (e.empty) e.wait = max(e.cd, min(0.66, expires[e.b.id] || 99), max(0, e.side - 0.13) / rules.turret);
    // 敌人本次可以发射但还看不到的炮弹单独计险，不能盖过已经在空中的炮弹。
    let extra = 0;
    for (let e of foes) {
      if (e.cd > 0.0001 || e.empty || e.d > shotSpeed * 0.55 + 70 || (pursue && e.idle * period > 1.8))
        continue;
      if (e.side > 1.5 && e.d > shotSpeed * 0.46 + 45) continue;
      let a = project(e.x, e.y, e.b.gun, 1, e.b.id, 0.54);
      if (a.length && a[0].h >= -0.001) distribute(a);
      if (drift > 0.022 && extra < 2 && e.d < shotSpeed * 0.44 + 42 && e.idle < 3) {
        extra++;
        for (let s of [-1, 1]) {
          let b = project(e.x, e.y, e.b.gun + s * drift * 0.76, 1, e.b.id, 0.44);
          if (!b.length || b[0].h < 0) continue;
          for (let q of b) q.c = 2;
          distribute(b);
        }
      }
    }
  }

  // 实际炮口方向只在这一帧能用。先单独验证整条弹道，瞄准下一发稍后进行。
  function trigger() {
    offer = null;
    if (!ready || game.remaining <= 0) return;
    let range = min(1.85, game.remaining),
      arr = project(selfX, selfY, gunAngle, 2, me.id, range);
    if (!arr.length || arr[0].h * shotSpeed + muzzle < max(28, muzzle + 2)) return;
    let best = -1e9,
      cut = 1e5,
      risk = 0,
      soon = 1e5,
      seam = 1e5;
    for (let q of arr) {
      // 同一接缝处可能先撞到另一墙段的圆端。若反弹前还没有足够的闪避时间，就放弃这一发。
      if (q.edge < shellGap + 1.7 && q.h < cornerTime) seam = min(seam, q.h);
      let l = max(0, q.l),
        h = q.h;
      if (h < l) continue;
      if (q.n) {
        let t = clip(((selfX - q.x) * q.u + (selfY - q.y) * q.v) / (shotSpeed * shotSpeed), l, h);
        let d = norm(q.x + q.u * t - selfX, q.y + q.v * t - selfY);
        if (d < hitRadius + 6 + min(15, speed * t * 0.24)) {
          soon = min(soon, t);
          if (t < 0.39) cut = min(cut, t);
          risk = max(risk, max(0, 0.89 - t));
        }
      }
      for (let e of foes) {
        if (e.d > (speed + shotSpeed) * h + muzzle + hitRadius + 8) continue;
        let z = (e.x - q.x) * q.u + (e.y - q.y) * q.v;
        let t = clip(z / (shotSpeed * shotSpeed), l, h);
        let stop = norm(q.x + q.u * t - e.x, q.y + q.v * t - e.y);
        if (stop > hitRadius + speed * h + 10) continue;
        let p = future(e, t);
        t = clip(((p.x - q.x) * q.u + (p.y - q.y) * q.v) / (shotSpeed * shotSpeed), l, h);
        p = future(e, t);
        let miss = norm(q.x + q.u * t - p.x, q.y + q.v * t - p.y);
        let spread = abs(e.ux * q.v - e.uy * q.u) / shotSpeed;
        let reach = speed * t * min(1, spread + rules.turn * t * 0.49);
        let must = stop + reach < hitRadius - 1;
        let aim = min(miss, stop + min(17, 5 + e.moving * 0.07 + 9 * e.steady));
        // 近距离决斗中，对方可能瞬间刹车或换向，允许抢先打它当前的车身。
        if (duel && !q.n && t < 0.22 && stop < hitRadius - 2) aim = min(aim, stop);
        if (!must && aim > hitRadius - 1.5) continue;
        let exposed = e.los && e.d < 185 && e.wait < 0.29;
        let score =
          1.58 -
          0.48 * t -
          0.072 * q.n -
          0.029 * aim -
          0.18 * spread -
          0.12 * q.c +
          0.18 * e.steady +
          (e.moving < 12 ? 0.12 : 0) +
          (must ? 1.2 : 0) +
          (exposed ? 0.3 : 0);
        if (q.n >= 1 && t < 0.78) score += 0.075;
        if (score > best) {
          best = score;
          offer = { e, t, n: q.n, miss, stop, aim, must, arr, score };
        }
      }
    }
    if (!offer) return;
    let o = offer;
    if (o.n && o.e.los && o.e.d < max(200, shotSpeed * 0.42)) {
      let direct = max(0, o.e.d - muzzle) / shotSpeed + Math.ceil(abs(wrap(o.e.a - gunAngle)) / spin) * period;
      if (o.t > direct + 0.19 && !o.must) {
        offer = null;
        return;
      }
    }
    let reserve = clip(0.83 - game.ammo * 0.18, 0, 0.75) + min(0.17, max(0, rules.reload - 0.5) * 0.15);
    let danger = focus.los && focus.d < shotSpeed * 0.46 + 40 && focus.wait < 0.55;
    // 对频繁掉头、已经躲开过瞄准弹的对手，优先保留近战用的弹位。
    let caution = clip(o.e.dodge + (o.e.moving > 60 ? 0.12 : 0), 0, 1);
    let standard = duel ? 0.48 + 0.68 * caution : 0.26 + 0.56 * caution;
    if (o.e.moving < 12 && o.e.steady > 0.76) standard *= 0.58;
    let gate = standard + reserve + max(0, o.t - 0.66) * 0.18 + risk * (duel ? 0.68 : 1.1);
    if (danger && o.e !== focus) gate += 0.6;
    if (protect) gate += 0.35;
    gate -= 0.51 * urgency;
    if (game.ammo === 1 && o.t > 0.215 && focus.d < 455 && urgency < 0.5)
      gate += nextSlot > rules.reload + 0.07 ? 1.04 : 0.21;
    let off = o.aim > min(19, 7 + max(0, 0.56 - o.t) * 22) && o.t > 0.14;
    if (off && o.t > 0.26 && o.aim > 11 && o.e.d > 170 && abs(wrap(gunAngle - lastAim)) > 0.08) gate += 0.36;
    if (
      seam < o.t - 0.007 ||
      (!o.must && (best < gate || (cut < 1e4 && !(duel && o.t + 0.08 < cut && o.aim < 6 && o.t < 0.17)))) ||
      (!duel && soon < 0.29)
    ) {
      offer = null;
      return;
    }
    distribute(arr);
  }
  let aimX, aimY, delay, bestShot, shotValue, tests;
  // 综合飞行时间、转炮耗时、射击角度与目标的横移能力给候选弹道打分。
  function value(e, a, dx, dy, l, n, err) {
    let t = max(0, l - muzzle) / shotSpeed;
    if (t + delay > game.remaining + 0.05 || t > rules.lifetime) return;
    let slew = abs(wrap(a - gunAngle)),
      side = abs(e.ux * dy - e.uy * dx);
    let angleCost = max(0, slew - spin * max(1, delay / period));
    let same = e.b.id === lastTarget;
    let v =
      760 -
      410 * t -
      72 * n -
      1.6 * err -
      38 * side -
      24 * slew -
      109 * angleCost +
      min(75, e.b.kills * 21) +
      (same ? 28 : 0) +
      30 * e.steady;
    if (!n && e.los && e.d < 215) v += 144;
    if (e.d < 180) v += 95;
    if (salvo.id === e.b.id && game.time - salvo.t < 1.75 && abs(wrap(a - salvo.a)) < 0.075 && t > 0.39)
      v -= 60;
    if (same && abs(wrap(a - lastAim)) < 0.075) v += 19;
    if (v > shotValue) {
      shotValue = v;
      bestShot = { a, e, n, l };
    }
  }

  function straight(e, p, cost, edge) {
    let dx = p.x - aimX,
      dy = p.y - aimY,
      l = norm(dx, dy);
    if (l < 1 || l > shotSpeed * 1.9 + muzzle) return false;
    let a = atan(dy, dx);
    dx /= l;
    dy /= l;
    let reach = ray(aimX, aimY, dx, dy, l, shellGap);
    if (reach >= l - hitRadius + 4) {
      value(e, a, dx, dy, l, 0, cost + max(0, l - reach));
      return true;
    }
    if (edge && face) {
      let turn = tangent(aimX, aimY, dx, dy, face, shellGap + 0.92);
      if (abs(turn) > 0.74 || abs(turn) * l > hitRadius + 32) return false;
      let z = wrap(a + turn),
        u = cos(z),
        v = sin(z),
        off = abs(sin(turn)) * l;
      if (ray(aimX, aimY, u, v, l, shellGap) > l - hitRadius * 0.41) {
        if (off < hitRadius - 1) {
          value(e, z, u, v, l, 0, cost + off * 1.4);
          return true;
        }
        if (l < 230 && cost === 0 && off < hitRadius + 22 && shotValue < 18) {
          shotValue = 18;
          bestShot = { a: z, e, n: 0, l };
        }
      }
    }
    return false;
  }

  // 展开镜像取炮弹中心到墙面的有效距离，随后逐段回投，拒绝穿墙和擦过圆端的解。
  function diagonal(e, w) {
    let u = -w.s,
      v = w.c,
      d = u * (aimX - w.x) + v * (aimY - w.y);
    let r = d > 0 ? shellGap : -shellGap;
    let p = e,
      x = 0,
      y = 0,
      l = 0;
    for (let i = 0; i < 2; i++) {
      let f = 2 * (r - u * (p.x - w.x) - v * (p.y - w.y));
      x = p.x + u * f - aimX;
      y = p.y + v * f - aimY;
      l = norm(x, y);
      if (l < 28 || l > 1.7 * shotSpeed + 35) return;
      if (!i) p = future(e, delay + max(0, l - muzzle) / shotSpeed);
    }
    x /= l;
    y /= l;
    tests++;
    let b = ray(aimX, aimY, x, y, l, shellGap);
    if (face !== w || round || b < max(30, muzzle + 3)) return;
    let f = 2 * (x * nx + y * ny),
      a = x - f * nx,
      c = y - f * ny;
    if (ray(aimX + b * x, aimY + b * y, a, c, l - b, shellGap) >= l - b - hitRadius + 7)
      value(e, atan(y, x), a, c, l, 1, 1);
  }

  function bank(e, w, z) {
    if (w.o || (z && z.o)) {
      if (!z) diagonal(e, w);
      return;
    }
    let i = w.v,
      k = w.k + (w.k < (i ? aimX : aimY) ? shellGap : -shellGap);
    let j = z && z.v,
      m = z ? z.k + (z.k < (j ? e.x : e.y) ? shellGap : -shellGap) : 0;
    let u = e.x,
      v = e.y,
      l = 0,
      x = aimX,
      y = aimY;
    if (z) {
      if (j) u = m + m - u;
      else v = m + m - v;
    }
    if (i) u = k + k - u;
    else v = k + k - v;
    let dx = u - x,
      dy = v - y;
    if ((i ? dx : dy) * (k - (i ? x : y)) <= 0) return;
    let bound = min(1.64 * shotSpeed + muzzle, e.d + (e.los ? 200 : 440));
    if (abs(dx) > bound || abs(dy) > bound) return;
    l = norm(dx, dy);
    if (l > bound || l < 30) return;
    let p = future(e, delay + max(0, l - muzzle) / shotSpeed);
    u = p.x;
    v = p.y;
    if (z) {
      if (j) u = m + m - u;
      else v = m + m - v;
    }
    if (i) u = k + k - u;
    else v = k + k - v;
    dx = u - x;
    dy = v - y;
    let scale = (k - (i ? x : y)) / (i ? dx : dy);
    if (!(scale > 0.015 && scale < 0.98)) return;
    let l1 = i ? y + scale * dy : x + scale * dx;
    if (l1 < w.l + 1.4 || l1 > w.h - 1.4) return;
    let mx = x + scale * dx,
      my = y + scale * dy;
    if (z) {
      let f = (m - (j ? mx : my)) / (j ? p.x - mx : p.y - my);
      f = 1 / (2 - 1 / f);
      if (!(f > 0.012 && f < 0.98)) return;
      let l2 = j ? my + (p.y - my) * f : mx + (p.x - mx) * f;
      if (l2 < z.l + 1.2 || l2 > z.h - 1.2) return;
    }
    let len = norm(dx, dy);
    if (len > bound || len * scale < max(30, muzzle + 3) || len < e.d - 160) return;
    if (len * scale < muzzle + shotSpeed * cornerTime && min(l1 - w.l, w.h - l1) < shellGap + 1.7) return;
    let angle = atan(dy, dx);
    dx /= len;
    dy /= len;
    if (abs(i ? dx : dy) < 0.09) return;
    tests++;
    let d = ray(x, y, dx, dy, len, shellGap);
    if (face !== w || round || abs(d - len * scale) > 0.2) return;
    x += dx * d + nx * 0.01;
    y += dy * d + ny * 0.01;
    if (i) dx = -dx;
    else dy = -dy;
    let remain = len - d;
    if (z) {
      let a = ray(x, y, dx, dy, remain, shellGap);
      if (face !== z || round || a >= remain - 1) return;
      x += dx * a + nx * 0.01;
      y += dy * a + ny * 0.01;
      remain -= a;
      if (j) dx = -dx;
      else dy = -dy;
    }
    let dot = (selfX - x) * dx + (selfY - y) * dy;
    if (dot > 0 && dot < remain - 12 && abs((selfX - x) * dy - (selfY - y) * dx) < hitRadius + 5) return;
    if (ray(x, y, dx, dy, remain, shellGap) < remain - hitRadius + 7) return;
    value(e, angle, dx, dy, len, z ? 2 : 1, abs(len - l) * 0.25);
  }

  function around(x, y, r) {
    let out = [];
    for (let i = 0; i < walls.length; i++) {
      let w = walls[i],
        d = abs((w.v ? x : y) - w.k);
      if (w.o) {
        let t = clip((x - w.x) * w.c + (y - w.y) * w.s, 0, w.h);
        let f = (x - w.x - t * w.c) ** 2 + (y - w.y - t * w.s) ** 2;
        if (f < r * r) out.push({ w, f });
        continue;
      }
      if (d > r) continue;
      let u = w.v ? y : x,
        a = u - clip(u, w.l, w.h),
        f = d * d + a * a;
      if (f < r * r) out.push({ w, f });
    }
    if (out.length > 9) out.sort((a, b) => a.f - b.f);
    return out;
  }

  // 开火使用当前炮管。未开火时从下一次决策的预计位置重新计算截击角。
  function aim(p, fire) {
    if (fire && rules.reload > period * 1.36) return { a: gunAngle, e: offer.e };
    aimX = p.x;
    aimY = p.y;
    delay = period;
    bestShot = null;
    shotValue = -1e8;
    tests = 0;
    let planning = available < period * 2.2;
    if (!planning) delay = min(0.36, max(period, available));
    for (let k = 0; k < foes.length; k++) {
      let e = foes[k];
      if (k > 0 && e.d > shotSpeed * 1.86 + 40) continue;
      let dt = max(0, e.d - muzzle) / shotSpeed;
      let p = future(e, delay + dt);
      let z = max(0, norm(p.x - aimX, p.y - aimY) - muzzle) / shotSpeed;
      let eta = duel && z < 0.16 ? delay * 0.83 : z < 0.39 ? delay * 0.42 : delay + z * 0.96;
      let q = future(e, eta);
      let direct = straight(e, q, 0, planning && k < 2);
      if (!direct && e.moving > 10)
        straight(e, future(e, delay + min(0.43, z * 0.65)), 29, planning && k === 0);
    }
    if (planning && rules.bounces > 0 && (!bestShot || bestShot.l > 185)) {
      let list = around(aimX, aimY, min(620, shotSpeed * 1.32 + 35));
      for (let j = 0; j < min(3, foes.length) && tests < 18; j++) {
        let e = foes[j];
        if (e.d > shotSpeed * 1.72 + 48) continue;
        for (let i = 0; i < min(32, list.length) && tests < 18; i++) bank(e, list[i].w, null);
        if (j === 0 && rules.bounces > 1 && (!bestShot || bestShot.l > 365) && tests < 16) {
          let near = around(e.x, e.y, min(370, shotSpeed * 0.78));
          for (let i = 0; i < min(9, list.length) && tests < 18; i++) {
            let a = list[i].w;
            for (let q = 0; q < min(9, near.length) && tests < 18; q++) {
              let b = near[q].w;
              if (a !== b) bank(e, a, b);
            }
          }
        }
      }
    }
    if (bestShot) return bestShot;
    let q = future(focus, delay + 0.16);
    return { a: atan(q.y - aimY, q.x - aimX), e: focus };
  }
  let horizon, closeFoes, safe, drive, way, wayD, sideway, front, second, third, traffic;
  let firstGoal, fifthGoal, desiredRange, progressValue;
  function prepare() {
    // 战术评价到第 5 个周期。只有尚有来弹时才把路线继续向后推演。
    horizon = 5;
    traffic = 0;
    for (let i = 0; i < cap; i++) {
      traffic += bins[i].length;
      if (hot && bins[i].length && i >= 5) horizon = i + 1;
    }
    closeFoes = [];
    safe = muzzle + shotSpeed * (period + hitRadius / speed);
    way = atan(goal.y - selfY, goal.x - selfX);
    wayD = distance(me, goal);
    sideway = focus.a + PI * 0.5;
    drive = !protect && focus.reach;
    if (drive) {
      firstGoal = future(focus, period);
      fifthGoal = future(focus, 5 * period);
      desiredRange = safe * (1 - 0.34 * clip((focus.wait - 0.13) * 2.4, 0, 1) - 0.51 * urgency);
      progressValue = 0.7 + 0.45 * urgency;
    }
    let win = ready && focus.wait > 0.24 && abs(wrap(gunAngle - focus.a)) < 0.42;
    for (let e of foes) {
      if (e.d > max(390, safe + 196)) continue;
      let a = future(e, period),
        b = future(e, min(0.5, horizon * period)),
        k = min(0.45, e.track * (period + e.d / shotSpeed));
      closeFoes.push({ e, a, b, win: e === focus && win, tx: selfX + me.vx * k, ty: selfY + me.vy * k });
      if (closeFoes.length >= 3) break;
    }
    front = second = third = null;
    cache = [];
  }

  // 估算从这里被对手抢射的风险。同样距离下，车身横对射线时避让余量更大。
  function exposure(p, q, mid) {
    let e = q.e,
      v = mid ? q.a : q.b;
    let dx = v.x - p.x,
      dy = v.y - p.y,
      d = norm(dx, dy);
    if (d < 1) return 560;
    let dt = mid ? period : 5 * period;
    if (duel && !protect && d > safe + 0.16 * shotSpeed + 96) return 0;
    let open = ray(p.x, p.y, dx / d, dy / d, d, shellGap) >= d - 0.01;
    if (!open) {
      if (face && d < safe + 23 && !pursue) {
        let w = face;
        let cd = offer ? rules.reload : available;
        let active =
          !protect && cd <= dt + 0.04 && abs(wrap(atan(dy, dx) - gunAngle)) < rules.turret * (dt + 0.05);
        let danger = e.wait <= dt + 0.09;
        let benefit = active
          ? clip((hitRadius + 10 - abs(tangent(p.x, p.y, dx, dy, w, shellGap + 0.9)) * d) * 2.55, 0, 65)
          : 0;
        let cost = danger
          ? clip((hitRadius + 12 - abs(tangent(v.x, v.y, -dx, -dy, w, shellGap)) * d) * 3.72, 0, 105)
          : 0;
        return (cost - benefit) * clip((safe + 55 - d) / 80, 0.35, 1);
      }
      return protect ? -18 : 0;
    }
    let cool = max(0, e.wait - dt),
      live = clip(1 - cool / 0.38, 0, 1);
    let sine = abs(cos(p.d) * dy - sin(p.d) * dx) / d;
    let threat = safe + (0.16 * shotSpeed + 7) * (1 - sine);
    let pressure = clip((threat + 88 - d) / 118, 0, 1);
    let loss = (max(0, threat - d) * 1.16 + pressure * (38 * (1 - sine) + 13)) * live;
    if (mid && pressure > 0) {
      let active = !offer && available <= dt + 0.001 && abs(wrap(atan(dy, dx) - gunAngle)) < spin + 0.08;
      let shot = e.wait <= dt + 0.025;
      let off = abs((p.x - q.tx) * dy - (p.y - q.ty) * dx) / d;
      if (shot) loss += pressure * min(23, max(0, hitRadius + 5 - off)) * 1.65;
      if (active && !protect) {
        let bonus = shot ? 25 : 73;
        loss -= bonus * clip((safe + 18 - d) / 65, 0, 1);
      }
      if (!active && shot && d < safe) loss += min(70, safe - d);
    }
    if (q.win || urgency > 0.25) loss *= max(0.19, 1 - urgency * 0.69 - (q.win ? 0.42 : 0));
    if (!duel || protect) loss += live * (protect ? 30 : 14);
    if (!e.los && d < safe + 20 && e.wait < dt + 0.12) {
      let readyIn = max(available, abs(wrap(atan(dy, dx) - gunAngle)) / rules.turret);
      if (readyIn > dt) loss += 83;
    }
    if (d < 46) loss += 3 * (46 - d);
    // 贴身对射，下一轮若双方都能开火，让车头或车尾朝向威胁以便全速拉开。
    if (
      mid &&
      duel &&
      !offer &&
      available < period + 0.02 &&
      e.wait < dt + 0.04 &&
      d < muzzle + hitRadius + shotSpeed * 0.18
    ) {
      let f = clip((muzzle + hitRadius + shotSpeed * 0.18 - d) / 43, 0, 1);
      loss += f * (sine * 200 - (75 * abs(cos(p.d) * dx + sin(p.d) * dy)) / d);
    }
    return loss;
  }

  function danger(p, x, y, i, l) {
    let arr = bins[i];
    if (!arr.length) return;
    let u = (p.x - x) / period,
      v = (p.y - y) / period;
    x -= u * i * period;
    y -= v * i * period;
    for (let j = 0; j < arr.length; j++) {
      let q = arr[j],
        r = hitRadius + q.pad,
        d = near2(q, x, y, u, v, q.l, q.h);
      if (d > (r + 17) * (r + 17)) continue;
      let s = sqrt(d) - r,
        f = 1 - 0.064 * i,
        cost;
      // 在命中边缘平滑计分，所有路径都不够安全时也尽力争取擦身而过。
      if (q.k === 1) {
        cost = (s < 1 ? 675 - 13 * s : 3.4 * (12 - s)) * max(0, 1 - i * 0.165);
        if (s < 1 && s > -1.2) cost *= clip(0.52 - 0.39 * s, 0.14, 1);
        // 贴身对射时，即使横移不出弹道，倒车也可能把受击推迟一两个物理帧。
        if (duel && offer && offer.t < 0.32 && s < 0.5 && q.id === offerID) {
          let a = q.x - x,
            b = q.y - y,
            c = q.u - u,
            d = q.v - v,
            k = c * c + d * d;
          let cross = a * d - b * c;
          let entry = clip(
            (-(a * c + b * d) - sqrt(max(0, hitRadius * hitRadius * k - cross * cross))) / max(0.01, k),
            q.l,
            q.h
          );
          if (offer.must && entry > offer.t + 0.01) continue;
          cost = 1120 + 4200 * (0.34 - entry);
        }
        if (q.n) cost *= 0.84;
        if (q.c === 2) cost *= 0.43;
        l.ghost = max(l.ghost, cost);
        continue;
      }
      if (s <= 0.7 - q.pad) {
        cost = (300000 + min(24, 2 - s) * 620) * f * (q.c && i > 1 ? 0.84 : 1);
        if (s + q.pad > -1.28) cost *= clip(0.49 - 0.39 * (s + q.pad), 0.14, 1);
      } else if (s < 0.7) cost = (3700 + 260 * (0.7 - s)) * f;
      else if (s < 4) cost = (48 + 62 * (4 - s)) * f;
      else cost = (17 - s) * 2.9 * f;
      if (q.k === 3) cost *= 0.19;
      if (q.k === 2) l.own = max(l.own, cost);
      else {
        l.worst = max(l.worst, cost);
        l.sum += min(1000, cost);
      }
    }
  }
  let offerID;
  // 以相对运动解每个小时间段上的最近距离，避免快速炮弹从采样点之间穿过。
  function roll(h, m, k, b, g) {
    let p = { x: selfX, y: selfY, d: bodyAngle },
      l = { worst: 0, sum: 0, ghost: 0, own: 0 };
    let cost = 0,
      progress = 0;
    // 不同远期方向经常具有相同的第一步，缓存本轮的精确运动和风险。
    let z = wrap(h - bodyAngle),
      key = abs(z) < 1e-8 ? 0 : z <= -rotation ? 1 : z >= rotation ? 2 : -1;
    if (m !== 1 && m !== -1 && m !== 0) key = -1;
    if (key >= 0) key += (m + 1) * 3;
    let memo = key < 0 ? null : cache[key];
    if (memo) {
      p.x = memo.x;
      p.y = memo.y;
      p.d = memo.d;
      l.worst = memo.w;
      l.sum = memo.s;
      l.ghost = memo.g;
      l.own = memo.o;
      cost = memo.cost;
      progress = memo.travel;
    }
    for (let i = memo ? 1 : 0; i < horizon; i++) {
      let x = p.x,
        y = p.y,
        head = i < k ? h : b,
        gear = i < k ? m : g;
      advance(p, head, gear, i === 0);
      danger(p, x, y, i, l);
      if (front && l.worst > front.loss + 1800) return;
      if (i < 5) progress += norm(p.x - x, p.y - y);
      if (i === 0 || i === 4) {
        let mid = i === 0;
        for (let z of closeFoes) cost += (mid ? 0.62 : 0.4) * exposure(p, z, mid);
        if (drive) {
          let r = distance(mid ? firstGoal : fifthGoal, p);
          let loss = (r - focus.d) * progressValue + max(0, desiredRange - r) * 0.79;
          cost += (mid ? 0.32 : 0.68) * loss;
        } else {
          let scale = protect ? 0.88 : pursue ? 2.35 : 1.24;
          cost += (mid ? 0.29 : 0.71) * scale * (distance(p, goal) - wayD);
        }
      }
      if (i === 0 && key >= 0)
        cache[key] = {
          x: p.x,
          y: p.y,
          d: p.d,
          w: l.worst,
          s: l.sum,
          g: l.ghost,
          o: l.own,
          cost,
          travel: progress
        };
    }
    let fire = !!offer;
    if (fire) {
      let worth = offer.must ? 3600 : offer.t < 0.23 ? 330 : offer.t < 0.56 ? 85 : 35;
      if (l.own > worth) {
        fire = false;
        cost += worth;
      } else cost += l.own;
    }
    let idle = protect && wayD < 21 && !hot && focus.d > 300;
    if (!idle) cost += max(0, step * 4 - progress) * 0.46;
    if (glue > 2 || stuck > 5) cost -= progress * 0.45;
    if (protect && wayD < 17 && progress < 10) cost -= 4;
    let moveDir = h + (m < 0 ? PI : 0);
    if (drive && focus.d < safe + 135) {
      cost += hand * sin(moveDir - focus.a) * 4;
      cost += max(0, step * 4.4 - progress) * 0.24;
    }
    if (abs(m) < 0.05 && !idle) cost += 5;
    if (m * lastThrottle < 0) cost += 3.8;
    cost += abs(wrap(h - bodyAngle)) * 0.95;
    cost += l.worst + l.sum * 0.12 + l.ghost * (offer && offer.must ? 0.57 : 1);
    let o = { h, m, loss: cost, fire, penalty: l.worst + l.sum * 0.12 + l.ghost };
    if (!front || cost < front.loss) {
      third = second;
      second = front;
      front = o;
    } else if (!second || cost < second.loss) {
      third = second;
      second = o;
    } else if (!third || cost < third.loss) third = o;
  }

  function go(a, m) {
    let d = wrap(a - bodyAngle);
    if (abs(d) > PI * 0.5) roll(wrap(a + PI), -m, cap, 0, 0);
    else roll(wrap(a), m, cap, 0, 0);
  }

  // 常规轨迹都可能遇险时，逐周期重新选油门和转向。保留空间上不同的分支。
  function rescue() {
    let total = 0,
      end = 0;
    for (let i = 0; i < cap; i++)
      if (bins[i].length) {
        total += bins[i].length;
        end = i + 1;
      }
    if (!end || total > 62) return;
    // 弹道密集时缩小每层保留的路线数，控制分支总量。
    let width = min(total < 10 ? 8 : total < 24 ? 6 : 4, floor(33 / max(1, end - 1))),
      turn = rotation;
    let first = {
      x: selfX,
      y: selfY,
      d: bodyAngle,
      h: bodyAngle,
      m: 0,
      worst: 0,
      sum: 0,
      own: 0,
      ghost: 0,
      cost: 0
    };
    let beam = [first],
      limit = min(end, cap),
      best = front.penalty - 4;
    for (let i = 0; i < limit; i++) {
      let out = [],
        arr = i + 1 < limit ? bins[i + 1] : [],
        after = i + 2 < limit ? bins[i + 2] : [];
      for (let b of beam) {
        for (let j = 0; j < (i ? 8 : 15); j++) {
          let m = j < 3 ? 1 : j < 6 ? -1 : j < 9 ? 0 : j < 12 ? 0.5 : -0.5;
          let h = b.d + (j % 3 === 0 ? -turn : j % 3 === 1 ? turn : 0);
          let p = {
            x: b.x,
            y: b.y,
            d: b.d,
            h: i ? b.h : h,
            m: i ? b.m : m,
            worst: b.worst,
            sum: b.sum,
            own: b.own,
            ghost: b.ghost
          };
          advance(p, h, m, i === 0);
          danger(p, b.x, b.y, i, p);
          let risk = p.worst + 0.12 * p.sum + p.ghost;
          if (risk > best + 10) continue;
          p.fire = !!offer;
          if (offer) {
            let v = offer.must ? 3500 : offer.t < 0.24 ? 350 : 95;
            if (p.own > v) p.fire = false;
            risk += min(p.own, v);
          }
          let path = distance(p, goal) - wayD,
            delay = 0;
          if (i + 1 < limit) {
            for (let k = 0; k < arr.length + after.length; k++) {
              let q = k < arr.length ? arr[k] : after[k - arr.length];
              if (q.k === 2 && !p.fire) continue;
              let d = near2(q, p.x, p.y, 0, 0, q.l, q.h);
              if (d > (hitRadius + 11) * (hitRadius + 11)) continue;
              let r = hitRadius + q.pad + 4 - sqrt(d),
                t = k < arr.length ? 1 : 0.44;
              if (q.k === 1) t *= 0.3;
              if (r > 0) delay = max(delay, (r * 7 + max(0, r - 9) * 50) * t);
            }
          }
          p.cost = risk + path * 0.22 + delay + (abs(p.m) < 0.1 ? 2 : 0);
          if (i === limit - 1) {
            if (p.cost < best && risk < front.penalty) {
              best = p.cost;
              front = { h: p.h, m: p.m, fire: p.fire, loss: p.cost, penalty: risk };
            }
            continue;
          }
          if (out.length === width && p.cost >= out[width - 1].cost) continue;
          let n = out.length,
            dup = false;
          for (let k = 0; k < n; k++) {
            let u = out[k];
            if (abs(u.x - p.x) + abs(u.y - p.y) < 6 && abs(wrap(u.d - p.d)) < turn * 1.2) {
              if (u.cost <= p.cost) dup = true;
              else out.splice(k, 1);
              break;
            }
          }
          if (dup) continue;
          n = out.length;
          while (n && out[n - 1].cost > p.cost) {
            out[n] = out[n - 1];
            n--;
          }
          out[n] = p;
          if (out.length > width) out.length = width;
        }
      }
      if (!out.length) return;
      beam = out;
    }
  }

  // 先试直行、倒车、侧移、急停与不同转弯半径，再细化前几条路线的后续动作。
  function move() {
    prepare();
    offerID = offer ? offer.e.b.id : -1;
    go(way, 1);
    if (drive || focus.d < 350) {
      go(sideway, 1);
      go(sideway + PI, 1);
      let lean = clip((focus.d - safe) / 170, -0.55, 0.67);
      go(sideway - lean, 1);
      go(sideway + PI + lean, 1);
    }
    let z = wrap(sideway - bodyAngle);
    if (abs(z) > PI / 2) z = wrap(z + PI);
    roll(bodyAngle + z, 0, cap, 0, 0);
    for (let m of [-1, 1]) {
      roll(bodyAngle, m, cap, 0, 0);
      for (let s of [-1, 1]) {
        roll(bodyAngle + s * 1.68, m, cap, 0, 0);
        if (hot || stuck || drive) roll(bodyAngle + s * 0.65, m, cap, 0, 0);
        if (hot === 2) roll(bodyAngle + s * 1.3, 0, 1, bodyAngle + s * 1.3, m);
      }
    }
    if (hot) {
      let keep = traffic > 38 ? [front, second] : [front, second, third];
      for (let n = 0; n < keep.length; n++) {
        let o = keep[n];
        if (!o) break;
        let d = o.h,
          m = o.m || 1,
          k = n === 1 ? 3 : 2;
        roll(d, o.m, k, d, -m);
        roll(d, o.m, k, bodyAngle + 1.95, m);
        roll(d, o.m, k, bodyAngle - 1.95, m);
        if (hot === 2 && front.loss > 50 && (n < 2 || traffic < 28)) {
          roll(d, o.m, 1, bodyAngle + 1.7, -m);
          roll(d, o.m, 1, bodyAngle - 1.7, -m);
          roll(d, o.m, 2, d, 0);
        }
      }
      if (front.loss > 140) {
        for (let m of [-0.52, 0.52]) {
          roll(bodyAngle, m, cap, 0, 0);
          for (let a of [-1.55, 1.55]) roll(bodyAngle + a, m, 2, bodyAngle + a, 2 * m > 0 ? 1 : -1);
        }
      }
    }
    if (front.penalty > 210) rescue();
    return front;
  }

  // 主循环。预定射击后，把可能产生的自弹也交给走位搜索，有危险就取消这次射击。
  return function (state, api) {
    game = state;
    helpers = api;
    rules = game.rules;
    map = game.map;
    me = game.me;
    if (!game.enemies.length) return {};
    selfX = me.x;
    selfY = me.y;
    bodyAngle = me.dir;
    gunAngle = me.gun;
    shotSpeed = rules.shotSpeed;
    speed = rules.speed;
    hz = rules.hz;
    period = 1 / rules.decisionHz;
    step = speed * period;
    frames = max(1, Math.round(hz * period));
    rotation = rules.turn * period;
    spin = rules.turret * period;
    hullGap = rules.radius + rules.wall * 0.5;
    shellGap = rules.shell + rules.wall * 0.5;
    hitRadius = rules.radius + rules.shell;
    cornerTime = period + hitRadius / speed + 1 / hz;
    if (!grid || game.time <= prevTime || map.cols !== cols || map.rows !== rows) setup();
    prevTime = game.time;
    calibrate();
    remember();
    flood();
    sense();
    navigate();
    incoming();
    trigger();
    let plan = move(),
      p = { x: selfX, y: selfY, d: bodyAngle };
    advance(p, plan.h, plan.m, true);
    let gun = aim(p, plan.fire);
    lastThrottle = plan.m;
    lastAim = gun.a;
    lastTarget = gun.e.b.id;
    previous[me.id] = { x: selfX, y: selfY, vx: me.vx, vy: me.vy, m: plan.m };
    if (plan.fire) {
      salvo = { id: offer.e.b.id, t: game.time, a: gunAngle };
      previous[salvo.id].checkAt = game.time + offer.t + 0.07;
    }
    tick++;
    return {
      heading: wrap(plan.h),
      move: plan.m,
      aim: wrap(gun.a),
      fire: plan.fire,
      target: plan.fire ? offer.e.b.id : lastTarget,
      waypoint: { x: goal.x, y: goal.y }
    };
  };
})();
function decide(state, api) {
  return cangFeng(state, api);
}

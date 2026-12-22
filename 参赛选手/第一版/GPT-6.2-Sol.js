// AI 坦克竞技场 v1。单文件，适用于独立的 QuickJS 对局环境。
function decide(state, api) {
  return mazeTank(state);
}

const mazeTank = (() => {
  const PI = Math.PI;
  const TAU = PI * 2;
  const TURN_SAMPLES = 3;
  const PREFIX = 4;
  const MOVE_STEPS = 17;
  const ENEMY_DT = 0.1;
  const ENEMY_STEPS = 24;
  let game;

  function clamp(x, lo, hi) {
    return x < lo ? lo : x > hi ? hi : x;
  }

  function wrap(x) {
    if (x > PI) return x - TAU;
    if (x < -PI) return x + TAU;
    return x;
  }

  function turnToward(from, to, limit) {
    return wrap(from + clamp(wrap(to - from), -limit, limit));
  }

  function norm(x, y) {
    return Math.sqrt(x * x + y * y);
  }

  function init(map, r, id) {
    const cells = map.cols * map.rows;
    const bins = Array.from({length: cells}, () => []);
    const walls = [];
    const pad = Math.max(r.radius, r.shell) + r.wall + 5;
    for (const line of map.walls) {
      const vertical = Math.abs(line[0] - line[2]) < 0.001;
      const p = vertical ? line[0] : line[1];
      const a = vertical ? Math.min(line[1], line[3]) : Math.min(line[0], line[2]);
      const b = vertical ? Math.max(line[1], line[3]) : Math.max(line[0], line[2]);
      if (b - a < 0.001) continue;
      const wall = {vertical, p, a, b};
      walls.push(wall);
      const x0 = clamp(Math.floor(((vertical ? p : a) - pad) / map.cell), 0, map.cols - 1);
      const x1 = clamp(Math.floor(((vertical ? p : b) + pad) / map.cell), 0, map.cols - 1);
      const y0 = clamp(Math.floor(((vertical ? a : p) - pad) / map.cell), 0, map.rows - 1);
      const y1 = clamp(Math.floor(((vertical ? b : p) + pad) / map.cell), 0, map.rows - 1);
      for (let y = y0; y <= y1; y++) {
        for (let x = x0; x <= x1; x++) bins[y * map.cols + x].push(wall);
      }
    }
    const seen = new Float64Array(cells);
    seen.fill(-1000);
    return {
      map, r, id, cells, bins, walls, seen,
      tankRadius: r.radius + r.wall * 0.5 + 0.4,
      shellRadius: r.shell + r.wall * 0.5,
      dt: TURN_SAMPLES / r.hz,
      cooldownStep: 1 / r.decisionHz,
      hit: {d: 0, nx: 0, ny: 0, corner: false},
      motion: {x: 0, y: 0, dir: 0, bump: 0},
      danger: {cost: 0, impact: 0},
      opponents: new Map(), oldBullets: new Map(),
      queue: new Int32Array(cells), prev: new Int32Array(cells),
      lastTime: -1, tick: 0, home: -1, goal: -1, goalTime: -1,
      focus: null, lock: null, lastAction: null, waypointCell: -1
    };
  }

  function cellAt(g, x, y) {
    const m = g.map;
    const col = clamp(Math.floor(x / m.cell), 0, m.cols - 1);
    const row = clamp(Math.floor(y / m.cell), 0, m.rows - 1);
    return row * m.cols + col;
  }

  function center(g, n) {
    return {x: (n % g.map.cols + 0.5) * g.map.cell,
      y: (Math.floor(n / g.map.cols) + 0.5) * g.map.cell};
  }

  function fits(g, x, y, radius) {
    const m = g.map;
    if (x < radius || x > m.width - radius || y < radius || y > m.height - radius) return false;
    const walls = g.bins[Math.floor(y / m.cell) * m.cols + Math.floor(x / m.cell)];
    for (let i = 0; i < walls.length; i++) {
      const w = walls[i];
      const delta = (w.vertical ? x : y) - w.p;
      if (Math.abs(delta) >= radius) continue;
      const u = w.vertical ? y : x;
      const end = u - clamp(u, w.a, w.b);
      if (delta * delta + end * end < radius * radius) return false;
    }
    return true;
  }

  // 网格 DDA 找到候选线段，随后解射线与墙面、圆形墙端的首次接触。
  function ray(g, x, y, dx, dy, reach, radius, square) {
    const m = g.map;
    let col = clamp(Math.floor(x / m.cell), 0, m.cols - 1);
    let row = clamp(Math.floor(y / m.cell), 0, m.rows - 1);
    const sx = dx >= 0 ? 1 : -1;
    const sy = dy >= 0 ? 1 : -1;
    const stepX = Math.abs(dx) > 1e-9 ? m.cell / Math.abs(dx) : Infinity;
    const stepY = Math.abs(dy) > 1e-9 ? m.cell / Math.abs(dy) : Infinity;
    let tx = stepX === Infinity ? Infinity : ((col + (sx > 0 ? 1 : 0)) * m.cell - x) / dx;
    let ty = stepY === Infinity ? Infinity : ((row + (sy > 0 ? 1 : 0)) * m.cell - y) / dy;
    let best = reach, nx = 0, ny = 0, corner = false;
    for (let i = 0; i <= m.cols + m.rows; i++) {
      const walls = g.bins[row * m.cols + col];
      for (let j = 0; j < walls.length; j++) {
        const w = walls[j];
        const q = w.vertical ? x : y;
        const u = w.vertical ? y : x;
        const v = w.vertical ? dx : dy;
        const s = w.vertical ? dy : dx;
        const face = v > 0 ? -1 : 1;
        const a = w.a, b = w.b;
        const d = q - w.p;
        if (Math.abs(v) > 1e-9 && d * face > 0) {
          let t = (face * radius - d) / v;
          if (t < 0 && Math.abs(d) >= radius - 3.5) t = 0;
          if (t >= 0 && t < best) {
            const h = u + s * t;
            const ext = square ? radius : 0;
            if (h >= a - ext && h <= b + ext) {
              best = t;
              nx = w.vertical ? face : 0;
              ny = w.vertical ? 0 : face;
              corner = Math.min(Math.abs(h - a), Math.abs(h - b)) < 3;
            }
          }
        }
        if (square) {
          if (Math.abs(s) < 1e-9) continue;
          const side = s > 0 ? -1 : 1;
          const t = ((s > 0 ? a : b) + side * radius - u) / s;
          if (t >= 0 && t < best && Math.abs(d + v * t) <= radius) {
            best = t;
            nx = w.vertical ? 0 : side;
            ny = w.vertical ? side : 0;
            corner = true;
          }
          continue;
        }
        for (let cap = 0; cap < 2; cap++) {
          const k = u - (cap === 0 ? a : b);
          const along = d * v + k * s;
          if (along >= 0 || -along > best + radius) continue;
          const cross = d * s - k * v;
          const disc = radius * radius - cross * cross;
          if (disc <= 1e-8) continue;
          let t = -along - Math.sqrt(disc);
          if (t < 0) {
            if (d * d + k * k >= (radius - 3.5) * (radius - 3.5)) t = 0;
            else continue;
          }
          if (t >= best) continue;
          const ct = k + s * t;
          if (cap === 0 ? ct >= 0 : ct <= 0) continue;
          const cn = d + v * t;
          const len = norm(cn, ct);
          if (len < 1e-8) continue;
          best = t;
          nx = w.vertical ? cn / len : ct / len;
          ny = w.vertical ? ct / len : cn / len;
          corner = true;
        }
      }
      if (best <= tx && best <= ty) break;
      if (tx < ty) {
        col += sx;
        if (col < 0 || col >= m.cols) break;
        tx += stepX;
      } else {
        row += sy;
        if (row < 0 || row >= m.rows) break;
        ty += stepY;
      }
    }
    const h = g.hit;
    h.d = best;
    h.nx = nx;
    h.ny = ny;
    h.corner = corner;
    return h;
  }

  function clear(g, ax, ay, bx, by, radius) {
    const dx = bx - ax, dy = by - ay;
    const d = norm(dx, dy);
    return d < 0.01 || ray(g, ax, ay, dx / d, dy / d, d, radius, false).d >= d;
  }

  function calibrateShells(g, state, elapsed) {
    const next = new Map();
    let sum = 0, count = 0;
    for (const b of state.bullets) {
      const old = g.oldBullets.get(b.id);
      next.set(b.id, b);
      if (!old || b.bounces !== old.bounces + 1 || elapsed > 0.13 || elapsed < 0.07) continue;
      const vertical = Math.abs(old.vx + b.vx) < 1 && Math.abs(old.vy - b.vy) < 1;
      const horizontal = Math.abs(old.vy + b.vy) < 1 && Math.abs(old.vx - b.vx) < 1;
      if (vertical === horizontal) continue;
      const v = vertical ? old.vx : old.vy;
      if (Math.abs(v) < 60) continue;
      const p = vertical ? (b.x + old.x + v * elapsed) * 0.5 : (b.y + old.y + v * elapsed) * 0.5;
      const u = vertical ? (b.y + old.y) * 0.5 : (b.x + old.x) * 0.5;
      for (const w of g.bins[cellAt(g, vertical ? p : u, vertical ? u : p)]) {
        if (w.vertical !== vertical || u < w.a + 24 || u > w.b - 24) continue;
        const offset = (w.p - p) * Math.sign(v);
        if (offset < g.r.shell - 2 || offset > g.r.shell + g.r.wall + 3) continue;
        sum += offset;
        count++;
        break;
      }
    }
    if (count) {
      const estimate = clamp(sum / count, g.r.shell - 0.4, g.r.shell + g.r.wall + 1);
      g.shellRadius += 0.23 * (estimate - g.shellRadius);
    }
    g.oldBullets = next;
  }

  function enemyHistory(g, state, elapsed) {
    const list = [];
    for (const e of state.enemies) {
      if (e.alive === false) continue;
      const old = g.opponents.get(e.id);
      let vx = e.vx, vy = e.vy;
      let omega = 0, mobility = 0.5, consistency = 0.5, gunRate = 0;
      if (old && elapsed > 0.04 && elapsed < 0.24) {
        const sx = (e.x - old.x) / elapsed;
        const sy = (e.y - old.y) / elapsed;
        const measured = norm(sx, sy);
        const speed = norm(vx, vy);
        if (measured < speed * 0.45) {
          vx = 0.70 * sx + 0.30 * vx;
          vy = 0.70 * sy + 0.30 * vy;
        }
        let same = 0.45;
        if (norm(vx, vy) > 15 && norm(old.vx, old.vy) > 15) {
          const delta = wrap(Math.atan2(vy, vx) - Math.atan2(old.vy, old.vx));
          same = Math.max(0, Math.cos(delta));
          if (Math.abs(delta) < 0.75) {
            const rate = clamp(delta / elapsed, -g.r.turn, g.r.turn);
            omega = 0.55 * old.omega + 0.45 * rate;
          }
        } else if (measured < 10 && norm(old.vx, old.vy) < 12) {
          same = 0.98;
        }
        mobility = 0.87 * old.mobility + 0.13 * clamp(measured / g.r.speed, 0, 1);
        consistency = 0.79 * old.consistency + 0.21 * same;
        gunRate = clamp(wrap(e.gun - old.gun) / elapsed, -g.r.turret, g.r.turret);
      }
      const model = {e, x: e.x, y: e.y, vx, vy, omega, mobility, consistency, gunRate,
        gx: Math.cos(e.gun), gy: Math.sin(e.gun), distance: norm(e.x - state.me.x, e.y - state.me.y),
        visible: clear(g, state.me.x, state.me.y, e.x, e.y, g.shellRadius)};
      list.push(model);
    }
    g.opponents = new Map(list.map(o => [o.e.id, o]));
    return list;
  }

  function bfs(g, start, dist, parents) {
    dist.fill(-1);
    const q = g.queue, graph = g.map.graph;
    let head = 0, tail = 1;
    q[0] = start;
    dist[start] = 0;
    if (parents) parents[start] = -1;
    while (head < tail) {
      const n = q[head++];
      for (const next of graph[n]) {
        if (dist[next] >= 0) continue;
        dist[next] = dist[n] + 1;
        if (parents) parents[next] = n;
        q[tail++] = next;
      }
    }
  }

  function route(g, state, opponents) {
    const me = state.me, home = cellAt(g, me.x, me.y);
    const graph = g.map.graph;
    const homeDist = new Int32Array(g.cells);
    bfs(g, home, homeDist, g.prev);
    if (g.home !== home) g.seen[home] = state.time;
    let focus = opponents[0], focusScore = Infinity;
    let visible = 0, strongest = 0;
    for (const o of opponents) {
      o.cell = cellAt(g, o.x, o.y);
      if (o.visible && o.distance < 450) visible++;
      strongest = Math.max(strongest, o.e.kills || 0);
      const graphDist = homeDist[o.cell];
      const cost = (graphDist < 0 ? 30 : graphDist) * 54 + o.distance * 0.36
        - (o.visible ? 92 : 0) - (g.focus === o.e.id ? 32 : 0)
        + Math.max(0, 110 - o.distance) * (o.e.cooldown < 0.25 ? 0.65 : 0);
      if (cost < focusScore) {
        focus = o;
        focusScore = cost;
      }
    }
    const changed = g.focus !== focus.e.id;
    const lead = (me.kills || 0) > strongest && state.remaining < 14;
    const hurry = (me.kills || 0) < strongest && state.remaining < 13;
    const hold = lead || visible >= 2;
    const desired = opponents.length === 1 ? (lead ? 2.8 : hurry ? 0.8 : 1.35)
      : (hold ? 3.1 : hurry ? 1.35 : 2.0);
    const goalChanged = g.goal < 0 || homeDist[g.goal] < 0 || changed || state.time >= g.goalTime;
    g.focus = focus.e.id;
    if (goalChanged) {
      for (const o of opponents) {
        o.routes = new Int32Array(g.cells);
        bfs(g, o.cell, o.routes, null);
      }
      const shortlist = [];
      for (let n = 0; n < g.cells; n++) {
        const steps = homeDist[n], near = focus.routes[n];
        if (steps < 0 || steps > 10 || near < 0) continue;
        let score = -Math.abs(near - desired) * 3.7 - steps * 0.40;
        score += Math.min(3, graph[n].length) * 1.05;
        score -= steps > 0 ? Math.max(0, 5.0 - (state.time - g.seen[n])) * 0.66 : 1.8;
        if (n === g.goal) score += 0.9;
        for (const o of opponents) {
          if (o === focus || o.routes[n] < 0) continue;
          score -= Math.max(0, 3 - o.routes[n]) * (hold ? 2.8 : 1.7);
        }
        shortlist.push({n, score});
      }
      shortlist.sort((a, b) => b.score - a.score);
      let best = -Infinity;
      for (let i = 0; i < Math.min(12, shortlist.length); i++) {
        const {n, score} = shortlist[i];
        const p = center(g, n);
        let value = score;
        for (const o of opponents) {
          const distance = norm(p.x - o.x, p.y - o.y);
          if (distance > 410 || !clear(g, p.x, p.y, o.x, o.y, g.shellRadius)) continue;
          if (o === focus) {
            value += (hold ? 0.5 : 4.1) - Math.max(0, 125 - distance) * (hold ? 0.085 : 0.033);
          } else {
            value -= Math.max(0, 1 - distance / 440) * (hold ? 10 : 6);
          }
        }
        if (value > best) {
          g.goal = n;
          best = value;
        }
      }
      if (g.goal < 0 || homeDist[g.goal] < 0) g.goal = home;
      g.goalTime = state.time + 0.49;
    }
    g.home = home;
    let first = g.goal, second = g.goal;
    while (g.prev[first] >= 0 && g.prev[first] !== home) {
      second = first;
      first = g.prev[first];
    }
    let waypoint = center(g, first), cell = first;
    if (first !== second) {
      const far = center(g, second);
      const margin = g.waypointCell === second ? 0.8 : 2.7;
      if (clear(g, me.x, me.y, far.x, far.y, g.tankRadius + margin)) {
        waypoint = far;
        cell = second;
      }
    }
    g.waypointCell = cell;
    return {waypoint, focus, hold, lead};
  }

  function flight(g, x, y, dx, dy, speed, start, end, bounceCount, square) {
    const segments = [];
    let at = start, uncertain = false;
    for (let hop = 0; hop < 12 && at < end - 0.00001; hop++) {
      const limit = (end - at) * speed;
      const contact = ray(g, x, y, dx, dy, limit, g.shellRadius, square);
      const t = at + contact.d / speed;
      if (t > at + 0.000001) {
        segments.push({x, y, vx: dx * speed, vy: dy * speed, at, end: t, hop, uncertain});
      }
      if (contact.d >= limit || bounceCount + hop >= g.r.bounces) break;
      uncertain = uncertain || contact.corner;
      const dot = dx * contact.nx + dy * contact.ny;
      x += dx * contact.d + contact.nx * 0.04;
      y += dy * contact.d + contact.ny * 0.04;
      dx -= 2 * dot * contact.nx;
      dy -= 2 * dot * contact.ny;
      at = t + 0.00002;
    }
    return segments;
  }

  function putFlight(g, table, parts, me, strength, hard, extra) {
    const dt = g.dt, shell = g.r.radius + g.r.shell;
    let relevant = false;
    for (const s of parts) {
      const first = Math.max(0, Math.floor(s.at / dt));
      const last = Math.min(MOVE_STEPS - 1, Math.floor(s.end / dt));
      for (let i = first; i <= last; i++) {
        const a = Math.max(s.at, i * dt), b = Math.min(s.end, (i + 1) * dt);
        if (b <= a) continue;
        const x = s.x + s.vx * (a - s.at), y = s.y + s.vy * (a - s.at);
        const relax = shell + extra + Math.min(8, s.hop * 1.8) + (s.uncertain ? 3 : 0);
        const dx = s.vx * (b - a), dy = s.vy * (b - a);
        const band = relax + 12, extent = band + g.r.speed * dt;
        const left = x + Math.min(0, dx) - extent, right = x + Math.max(0, dx) + extent;
        const top = y + Math.min(0, dy) - extent, bottom = y + Math.max(0, dy) + extent;
        const reach = g.r.speed * i * dt;
        if (me.x + reach < left || me.x - reach > right || me.y + reach < top || me.y - reach > bottom) continue;
        table[i].push({x, y, dx, dy, left, right, top, bottom, band, band2: band * band,
          from: (a - i * dt) / dt, frac: (b - a) / dt, relax, strength,
          core: shell + (s.hop === 0 ? 2.8 : s.uncertain ? 1.5 : 4),
          confidence: hard ? (s.uncertain ? 0.83 : 1) : 0});
        relevant = true;
      }
    }
    return relevant;
  }

  // 每个时间片只比较附近的弹段。四乘四分桶覆盖完整的规划半径。
  function binThreats(table, me, extent) {
    const x0 = me.x - extent, y0 = me.y - extent, scale = 2 / extent;
    const slices = table.map(list => {
      if (list.length < 7) return {list, bins: null};
      const bins = Array.from({length: 16}, () => []);
      for (const s of list) {
        const x1 = clamp(Math.floor((s.left - x0) * scale), 0, 3);
        const x2 = clamp(Math.floor((s.right - x0) * scale), 0, 3);
        const y1 = clamp(Math.floor((s.top - y0) * scale), 0, 3);
        const y2 = clamp(Math.floor((s.bottom - y0) * scale), 0, 3);
        for (let y = y1; y <= y2; y++) for (let x = x1; x <= x2; x++) bins[y * 4 + x].push(s);
      }
      return {list, bins};
    });
    return {slices, x0, y0, scale};
  }

  function dangerTable(g, state, opponents) {
    const table = Array.from({length: MOVE_STEPS}, () => []);
    const me = state.me, r = g.r, horizon = MOVE_STEPS * g.dt;
    let nearby = 0;
    for (const b of state.bullets) {
      const life = Math.min(horizon, r.lifetime - b.age / r.hz + 1 / r.hz);
      const speed = norm(b.vx, b.vy);
      if (life <= 0 || speed < 1) continue;
      const bound = (r.speed + speed) * life + r.radius + r.shell + 24;
      if (Math.abs(b.x - me.x) > bound || Math.abs(b.y - me.y) > bound) continue;
      const parts = flight(g, b.x, b.y, b.vx / speed, b.vy / speed, speed, 0, life, b.bounces, false);
      if (putFlight(g, table, parts, me, 1, true, b.owner === me.id ? 2 : 3)) nearby++;
      if (parts.some(s => s.uncertain) && nearby <= 8) {
        const alternate = flight(g, b.x, b.y, b.vx / speed, b.vy / speed, speed, 0, life, b.bounces, true);
        const split = parts.find(s => s.uncertain).at;
        putFlight(g, table, alternate.filter(s => s.end > split - 0.035 && s.hop > 0), me, 0.56, false, 3);
      }
    }
    let threats = 0;
    const threatsByRange = opponents.slice().sort((a, b) => a.distance - b.distance);
    for (const o of threatsByRange) {
      if (threats >= 3 || !o.visible || o.e.cooldown > 0.23 || o.distance > 365) continue;
      const aim = Math.atan2(me.y - o.y, me.x - o.x);
      const error = wrap(aim - o.e.gun);
      const maxTurn = Math.abs(error) / r.turret;
      const close = o.distance < 170;
      if (maxTurn > (close ? 0.25 : 0.19) || (!close && Math.abs(error) > 0.36 && Math.abs(o.gunRate) < 0.1)) continue;
      const launch = Math.max(o.e.cooldown, maxTurn * 0.85) + 0.012;
      const flightTime = clamp((o.distance - 25) / r.shotSpeed, 0, 0.55);
      const leadX = me.x + me.vx * flightTime * (close ? 0.28 : 0.52);
      const leadY = me.y + me.vy * flightTime * (close ? 0.28 : 0.52);
      const angle = turnToward(o.e.gun, Math.atan2(leadY - o.y, leadX - o.x), r.turret * launch);
      const dx = Math.cos(angle), dy = Math.sin(angle), muzzle = r.radius + r.shell + 2;
      const x = o.x + o.vx * launch, y = o.y + o.vy * launch;
      if (!clear(g, x, y, x + dx * muzzle, y + dy * muzzle, g.shellRadius)) continue;
      const parts = flight(g, x + dx * muzzle, y + dy * muzzle, dx, dy, r.shotSpeed,
        launch, horizon, r.bounces, false);
      const pointBlank = o.distance < 125;
      putFlight(g, table, parts, me, pointBlank ? 1.16 : close ? 0.84 : 0.40, false, close ? 7 : 3);
      if (pointBlank && launch < 0.22 && nearby < 5) {
        const sweep = Math.atan2(me.y - (y + o.vy * 0.08), me.x - (x + o.vx * 0.08));
        const sx = Math.cos(sweep), sy = Math.sin(sweep);
        if (Math.abs(wrap(sweep - angle)) > 0.052 &&
            Math.abs(wrap(sweep - o.e.gun)) < r.turret * (launch + 0.11) &&
            clear(g, x, y, x + sx * muzzle, y + sy * muzzle, g.shellRadius)) {
          const straight = flight(g, x + sx * muzzle, y + sy * muzzle, sx, sy, r.shotSpeed,
            launch, horizon, r.bounces, false);
          putFlight(g, table, straight, me, 0.52, false, 5);
        }
      }
      threats++;
    }
    return {grid: binThreats(table, me, r.speed * horizon + 1), nearby};
  }

  function relativeDistance2(x, y, dx, dy) {
    const d = dx * dx + dy * dy;
    const f = d > 1e-9 ? clamp(-(x * dx + y * dy) / d, 0, 1) : 0;
    const nx = x + dx * f, ny = y + dy * f;
    return nx * nx + ny * ny;
  }

  function dangerAt(g, list, x, y, dx, dy, k) {
    let cost = 0, impact = 0;
    for (let i = 0; i < list.length; i++) {
      const s = list[i];
      if (x < s.left || x > s.right || y < s.top || y > s.bottom) continue;
      const rx = x + dx * s.from - s.x, ry = y + dy * s.from - s.y;
      const vx = dx * s.frac - s.dx, vy = dy * s.frac - s.dy;
      const squared = relativeDistance2(rx, ry, vx, vy);
      if (squared >= s.band2) continue;
      const d = Math.sqrt(squared);
      const near = (s.band - d) / 12;
      const penalty = (4.2 * near * near + 2.9 * Math.max(0, s.relax - d)) * s.strength;
      cost += penalty * (1 - k * 0.023);
      if (s.confidence > 0 && d < s.core) {
        const risk = (98 + 25 * (s.core - d)) * s.confidence / (1 + k * 0.12);
        impact = Math.max(impact, risk);
      }
    }
    g.danger.cost = cost;
    g.danger.impact = impact;
    return g.danger;
  }

  function advance(g, x, y, dir, command) {
    const delta = clamp(wrap(command.heading - dir), -g.r.turn * g.dt, g.r.turn * g.dt);
    const next = g.motion;
    next.x = x;
    next.y = y;
    next.dir = wrap(dir + delta);
    next.bump = 0;
    if (command.move === 0) return next;
    const middle = dir + delta * (TURN_SAMPLES + 1) / (2 * TURN_SAMPLES);
    const length = g.r.speed * g.dt * command.move;
    const nx = x + Math.cos(middle) * length, ny = y + Math.sin(middle) * length;
    const radius = g.tankRadius;
    if (fits(g, nx, ny, radius)) {
      next.x = nx;
      next.y = ny;
      return next;
    }
    const stride = length / TURN_SAMPLES;
    const turn = g.r.turn / g.r.hz;
    for (let i = 0; i < TURN_SAMPLES; i++) {
      dir = turnToward(dir, command.heading, turn);
      const px = next.x + Math.cos(dir) * stride;
      const py = next.y + Math.sin(dir) * stride;
      if (fits(g, px, py, radius)) {
        next.x = px;
        next.y = py;
      } else {
        next.bump += 0.17;
        if (fits(g, px, next.y, radius)) next.x = px;
        else if (fits(g, next.x, py, radius)) next.y = py;
        else next.bump += 0.19;
      }
    }
    return next;
  }

  function drive(angle, dir, throttle) {
    const front = Math.abs(wrap(angle - dir)) <= PI * 0.5;
    return {heading: front ? angle : wrap(angle + PI), move: front ? throttle : -throttle};
  }

  function runMove(g, x, y, dir, command, from, to, grid, save, cut) {
    let cost = 0, impact = 0, immediate = 0, bumps = 0;
    if (save) save.push({x, y});
    for (let i = from; i < to; i++) {
      const next = advance(g, x, y, dir, command);
      if (grid) {
        const slice = grid.slices[i];
        let list = slice.list;
        if (slice.bins) {
          const col = clamp(Math.floor((x - grid.x0) * grid.scale), 0, 3);
          const row = clamp(Math.floor((y - grid.y0) * grid.scale), 0, 3);
          list = slice.bins[row * 4 + col];
        }
        if (list.length) {
          const threat = dangerAt(g, list, x, y, next.x - x, next.y - y, i);
          cost += threat.cost;
          impact = Math.max(impact, threat.impact);
          if (i < 3) immediate = Math.max(immediate, threat.impact);
        }
        if (cost + impact > cut) return null;
      }
      x = next.x;
      y = next.y;
      dir = next.dir;
      bumps += next.bump;
      if (save) save.push({x, y});
    }
    return {x, y, dir, cost, impact, immediate, bumps};
  }

  function positionValue(g, start, finish, routePlan, opponents) {
    const focus = routePlan.focus;
    const point = routePlan.waypoint;
    const distance = norm(finish.x - focus.x, finish.y - focus.y);
    const p = norm(finish.x - point.x, finish.y - point.y);
    const contact = focus.visible && focus.distance < 410;
    let score = -p * (contact && !routePlan.hold ? 0.105 : 0.29);
    const unfavorable = start.cooldown > 0.27 && focus.e.cooldown < 0.28;
    const preferred = routePlan.hold ? 240 : unfavorable ? 215 : opponents.length === 1 ? 145 : 178;
    if (contact) {
      score -= Math.abs(distance - preferred) * (routePlan.lead ? 0.24 : 0.19);
      const travelX = finish.x - start.x, travelY = finish.y - start.y;
      const lateral = Math.abs(travelX * (focus.y - start.y) - travelY * (focus.x - start.x));
      score += lateral / Math.max(60, focus.distance) * (focus.e.cooldown < 0.58 ? 0.17 : 0.086);
    }
    for (const o of opponents) {
      const dx = finish.x - o.x, dy = finish.y - o.y;
      if (Math.abs(dx) > 355 || Math.abs(dy) > 355) continue;
      const d = norm(dx, dy);
      if (d > 355) continue;
      score -= Math.max(0, 61 - d) * 0.92;
      if (!o.visible && o !== focus) continue;
      if (!clear(g, o.x, o.y, finish.x, finish.y, g.shellRadius)) {
        if (o.visible && (routePlan.hold || o.e.cooldown < 0.28)) score += d < 200 ? 7 : 3;
        continue;
      }
      const ready = clamp(1 - o.e.cooldown * 1.45, 0, 1);
      const facing = (dx * o.gx + dy * o.gy) / Math.max(1, d);
      const aiming = clamp((facing - 0.68) / 0.32, 0, 1);
      const near = 1 - d / 355;
      score -= near * (2.5 + 14 * ready * aiming + Math.max(0, 147 - d) * ready * (0.14 + 0.21 * aiming));
      if (!o.visible || start.cooldown > 0.27) {
        score -= Math.max(0, 147 - d) * ready * (0.16 + 0.27 * aiming);
      }
      if (o !== focus) score -= near * (routePlan.hold ? 16 : 9);
      else if (!routePlan.hold) score += 4 + (1 - ready) * 4;
    }
    return score;
  }

  function movePlan(g, me, routePlan, opponents, danger) {
    const grid = danger.grid;
    const point = routePlan.waypoint, focus = routePlan.focus;
    const travel = Math.atan2(point.y - me.y, point.x - me.x);
    const attack = Math.atan2(focus.y - me.y, focus.x - me.x);
    const actions = [{heading: me.dir, move: 0}, {heading: me.dir, move: 1}, {heading: me.dir, move: -1}];
    function offer(action) {
      for (const a of actions) {
        if (a.move === action.move && Math.abs(wrap(a.heading - action.heading)) < 0.085) return;
      }
      actions.push(action);
    }
    for (const off of [0, 0.35, -0.35, 0.73, -0.73, 1.15, -1.15, PI]) {
      offer(drive(wrap(travel + off), me.dir, 1));
    }
    for (const off of [0, 0.37, -0.37, 0.79, -0.79, 1.19, -1.19, PI]) {
      offer(drive(wrap(me.dir + off), me.dir, 1));
      offer(drive(wrap(me.dir + off + PI), me.dir, 1));
    }
    if (focus.visible) {
      offer(drive(wrap(attack + PI * 0.5), me.dir, 1));
      offer(drive(wrap(attack - PI * 0.5), me.dir, 1));
    }
    const wish = drive(travel, me.dir, 1);
    offer({heading: wish.heading, move: 0});
    offer({heading: wish.heading, move: wish.move * 0.48});
    if (g.lastAction) offer(g.lastAction);

    const ranked = [];
    for (const a of actions) {
      const p = runMove(g, me.x, me.y, me.dir, a, 0, PREFIX, grid, null, Infinity);
      const risk = p.cost + p.impact + p.immediate * 2.8;
      const rank = positionValue(g, me, p, routePlan, opponents) - risk - p.bumps * 1.7;
      ranked.push({a, p, rank});
    }
    ranked.sort((a, b) => b.rank - a.rank);
    const beam = [];
    const beamSize = danger.nearby >= 10 ? 3 : danger.nearby >= 6 ? 4 : 5;
    for (const item of ranked) {
      if (beam.length >= beamSize) break;
      if (beam.some(b => norm(b.p.x - item.p.x, b.p.y - item.p.y) < 4.2
        && Math.abs(wrap(b.p.dir - item.p.dir)) < 0.24)) continue;
      beam.push(item);
    }
    if (danger.nearby > 0 && danger.nearby < 6) {
      // 面对稍晚到达的弹道，保留不同油门的起步方向供后半段评估。
      for (const sign of [-1, 1, 0]) {
        if (beam.some(item => Math.sign(item.a.move) === sign)) continue;
        const extra = ranked.find(item => Math.sign(item.a.move) === sign);
        if (extra && extra.p.immediate <= beam[0].p.immediate + 15) beam.push(extra);
      }
    }
    let best = -Infinity, bestDanger = Infinity, first = ranked[0].a, second = first;
    for (const {a, p} of beam) {
      const toward = Math.atan2(point.y - p.y, point.x - p.x);
      const prefixRisk = 1.20 * p.cost + p.immediate * 2.8;
      if (bestDanger + 85 < prefixRisk + p.impact) continue;
      const pace = a.move < 0 ? -1 : 1;
      const tails = [a, {heading: p.dir, move: 0}, {heading: p.dir, move: -pace},
        drive(toward, p.dir, 1), {heading: wrap(p.dir + 0.96), move: pace},
        {heading: wrap(p.dir - 0.96), move: pace},
        {heading: wrap(p.dir + 0.72), move: -pace}, {heading: wrap(p.dir - 0.72), move: -pace}];
      if (danger.nearby < 5) tails.push({heading: p.dir, move: pace});
      for (const b of tails) {
        const limit = bestDanger + 85 - prefixRisk;
        const q = runMove(g, p.x, p.y, p.dir, b, PREFIX, MOVE_STEPS, grid, null, limit);
        if (!q) continue;
        const risk = prefixRisk + q.cost + Math.max(p.impact, q.impact);
        let score = positionValue(g, me, q, routePlan, opponents) - risk - (p.bumps + q.bumps) * 1.35;
        if (g.lastAction && a.move === g.lastAction.move) {
          score += 0.9 - 0.55 * Math.abs(wrap(a.heading - g.lastAction.heading));
        }
        score -= Math.abs(wrap(a.heading - me.dir)) * 0.42;
        if (score > best) {
          best = score;
          bestDanger = risk;
          first = a;
          second = b;
        }
      }
    }
    const path = [];
    const p = runMove(g, me.x, me.y, me.dir, first, 0, PREFIX, null, path, Infinity);
    path.pop();
    runMove(g, p.x, p.y, p.dir, second, PREFIX, MOVE_STEPS, null, path, Infinity);
    g.lastAction = first;
    return {command: first, path};
  }

  function forecast(g, o) {
    if (o.paths) return;
    const paths = [];
    const speed = norm(o.vx, o.vy);
    const angle = Math.atan2(o.vy, o.vx);
    const spin = clamp(Math.abs(o.omega) / 2.7, 0, 1);
    const brake = clamp(0.17 + 0.25 * (1 - o.consistency) + 0.24 * (1 - o.mobility), 0.18, 0.58);
    const curved = (1 - brake) * (0.22 + spin * 0.43);
    const useCurve = Math.abs(o.omega) >= 0.21 && speed >= 22;
    o.weights = [1 - brake - curved, curved, brake];
    for (let mode = 0; mode < 3; mode++) {
      if (mode === 1 && !useCurve) {
        paths.push(paths[0]);
        o.weights[0] += o.weights[1];
        o.weights[1] = 0;
        continue;
      }
      if (mode === 2 && speed < 9) {
        paths.push(paths[0]);
        o.weights[0] += o.weights[2];
        o.weights[2] = 0;
        continue;
      }
      const track = new Float64Array((ENEMY_STEPS + 1) * 2);
      let x = o.x, y = o.y;
      track[0] = x;
      track[1] = y;
      const stepX = Math.cos(angle) * speed * ENEMY_DT;
      const stepY = Math.sin(angle) * speed * ENEMY_DT;
      for (let i = 1; i <= ENEMY_STEPS; i++) {
        const t = i * ENEMY_DT;
        let dx = stepX, dy = stepY;
        if (mode === 1) {
          const theta = angle + o.omega * Math.min(t, 0.65);
          dx = Math.cos(theta) * speed * ENEMY_DT;
          dy = Math.sin(theta) * speed * ENEMY_DT;
        } else if (mode === 2) {
          const factor = Math.max(0.04, 1 - t * 2.9);
          dx *= factor;
          dy *= factor;
        }
        if (speed < 1) {
          track[2 * i] = x;
          track[2 * i + 1] = y;
          continue;
        }
        if (fits(g, x + dx, y + dy, g.tankRadius)) {
          x += dx;
          y += dy;
        } else {
          if (fits(g, x + dx, y, g.tankRadius)) x += dx;
          if (fits(g, x, y + dy, g.tankRadius)) y += dy;
        }
        track[2 * i] = x;
        track[2 * i + 1] = y;
      }
      paths.push(track);
    }
    o.paths = paths;
  }

  function sampleTrack(path, t, axis) {
    const u = clamp(t / ENEMY_DT, 0, ENEMY_STEPS - 0.00001);
    const k = Math.floor(u) * 2 + axis;
    return path[k] + (path[k + 2] - path[k]) * (u - Math.floor(u));
  }

  function poseAt(g, points, t) {
    const u = clamp(t / g.dt, 0, points.length - 1.00001);
    const i = Math.floor(u), w = u - i;
    return {x: points[i].x + (points[i + 1].x - points[i].x) * w,
      y: points[i].y + (points[i + 1].y - points[i].y) * w};
  }

  function pointWallDistance(w, x, y, offset) {
    const across = (w.vertical ? x : y) - (w.p + offset);
    const along = w.vertical ? y : x;
    return norm(across, along - clamp(along, w.a, w.b));
  }

  function facesNear(g, me, o) {
    const faces = [];
    for (const w of g.walls) {
      const rank = pointWallDistance(w, me.x, me.y, 0) + pointWallDistance(w, o.x, o.y, 0);
      if (rank > 590) continue;
      faces.push({w, rank});
    }
    faces.sort((a, b) => a.rank - b.rank);
    const first = [], last = [];
    for (let i = 0; i < Math.min(9, faces.length); i++) {
      const w = faces[i].w;
      const side = (w.vertical ? me.x : me.y) > w.p ? 1 : -1;
      const other = (w.vertical ? o.x : o.y) > w.p ? 1 : -1;
      first.push({w, side, p: w.p + side * g.shellRadius});
      last.push({w, side: other, p: w.p + other * g.shellRadius});
    }
    return {first, last};
  }

  function crossFace(ax, ay, bx, by, f) {
    const av = f.w.vertical ? ax : ay, bv = f.w.vertical ? bx : by;
    if ((bv - f.p) * f.side <= 0 || (av - f.p) * f.side >= 0) return null;
    const t = (f.p - av) / (bv - av);
    const along = f.w.vertical ? ay + (by - ay) * t : ax + (bx - ax) * t;
    if (along < f.w.a + 4 || along > f.w.b - 4) return null;
    return f.w.vertical ? {x: f.p, y: along} : {x: along, y: f.p};
  }

  function imageAim(g, me, movement, o, track, a, b) {
    const r = g.r, muzzle = r.radius + r.shell + 2;
    let x = me.x, y = me.y, delay = 0, sx, sy, mx, my, ex, ey, length = o.distance;
    let angle = Math.atan2(o.y - y, o.x - x);
    for (let pass = 0; pass < 3; pass++) {
      sx = a && a.w.vertical ? 2 * a.p - x : x;
      sy = a && !a.w.vertical ? 2 * a.p - y : y;
      mx = b && b.w.vertical ? 2 * b.p - sx : sx;
      my = b && !b.w.vertical ? 2 * b.p - sy : sy;
      if (pass === 0) length = norm(o.x - mx, o.y - my);
      const when = delay + Math.max(0, length - muzzle) / r.shotSpeed;
      ex = sampleTrack(track, when, 0);
      ey = sampleTrack(track, when, 1);
      length = norm(ex - mx, ey - my);
      if (length > (a ? 665 : 750)) return null;
      // 先用无限镜面求提前量，最后才验证折点是否位于有限线段上。
      let imageX = ex, imageY = ey;
      if (b) {
        if (b.w.vertical) imageX = 2 * b.p - imageX;
        else imageY = 2 * b.p - imageY;
      }
      if (a) {
        if (a.w.vertical) imageX = 2 * a.p - imageX;
        else imageY = 2 * a.p - imageY;
      }
      angle = Math.atan2(imageY - y, imageX - x);
      if (pass < 2) {
        const rotate = Math.abs(wrap(angle - me.gun)) / r.turret;
        delay = rotate < 0.035 ? 0 : Math.ceil((rotate - 0.022) / g.cooldownStep) * g.cooldownStep;
        delay = Math.max(delay, me.cooldown || 0);
        const from = poseAt(g, movement.path, delay);
        x = from.x;
        y = from.y;
      }
    }
    if (a) {
      const second = b ? crossFace(mx, my, ex, ey, b) : {x: ex, y: ey};
      if (!second) return null;
      const first = crossFace(sx, sy, second.x, second.y, a);
      if (!first || norm(first.x - x, first.y - y) < muzzle + 8) return null;
      const dx = Math.cos(angle), dy = Math.sin(angle);
      const firstDistance = norm(first.x - x, first.y - y);
      const hit = ray(g, x, y, dx, dy, firstDistance + 0.8, g.shellRadius, false);
      if (Math.abs(hit.d - firstDistance) > 1.1) return null;
      if (b && norm(second.x - first.x, second.y - first.y) < 15) return null;
    }
    return {angle, length, delay, x, y, o, hops: b ? 2 : a ? 1 : 0};
  }

  function aimProposals(g, state, movement, opponents, routePlan, load) {
    const me = state.me;
    const proposals = [];
    const ranked = opponents.slice().sort((a, b) =>
      (a.distance - (a.visible ? 110 : 0) - (a === routePlan.focus ? 29 : 0))
      - (b.distance - (b.visible ? 110 : 0) - (b === routePlan.focus ? 29 : 0)));
    const aimCount = Math.min(load >= 10 ? 2 : 3, ranked.length);
    function add(candidate, bias) {
      if (!candidate) return;
      candidate.rank = bias - candidate.length * 0.082 - candidate.hops * 5 - candidate.delay * 19;
      for (let i = 0; i < proposals.length; i++) {
        if (proposals[i].o !== candidate.o || Math.abs(wrap(proposals[i].angle - candidate.angle)) > 0.013) continue;
        if (candidate.rank > proposals[i].rank) proposals[i] = candidate;
        return;
      }
      proposals.push(candidate);
    }
    for (let k = 0; k < aimCount; k++) {
      const o = ranked[k];
      forecast(g, o);
      const bias = o === routePlan.focus ? 3 : 0;
      add(imageAim(g, me, movement, o, o.paths[0], null, null), bias + (o.visible ? 8 : 0));
      if (Math.abs(o.omega) > 0.3) add(imageAim(g, me, movement, o, o.paths[1], null, null), bias + 4);
      if (o.distance > 75 && norm(o.vx, o.vy) > 22) {
        add(imageAim(g, me, movement, o, o.paths[2], null, null), bias + 1);
      }
      if (g.lock && g.lock.id === o.e.id) {
        const delay = Math.abs(wrap(g.lock.angle - me.gun)) / g.r.turret;
        const p = poseAt(g, movement.path, delay);
        add({angle: g.lock.angle, length: g.lock.length, delay, x: p.x, y: p.y, o, hops: g.lock.hops}, bias + 4);
      }
      if (k >= 2 || o.distance > 540 || g.r.bounces < 1) continue;
      if (load >= 10 && (o.visible || k > 0)) continue;
      const {first, last} = facesNear(g, me, o);
      for (const a of first) {
        add(imageAim(g, me, movement, o, o.paths[0], a, null), bias);
        if (norm(o.vx, o.vy) > 48 && a.side * ((a.w.vertical ? o.x : o.y) - a.p) > 0) {
          add(imageAim(g, me, movement, o, o.paths[2], a, null), bias - 4);
        }
        if (g.r.bounces < 2 || load >= 6 || k > 0) continue;
        for (const b of last) {
          if (a.w === b.w || (a.w.vertical === b.w.vertical && Math.abs(a.p - b.p) < 53)) continue;
          add(imageAim(g, me, movement, o, o.paths[0], a, b), bias - 3);
        }
      }
    }
    proposals.sort((a, b) => b.rank - a.rank);
    return proposals;
  }

  function shotParts(g, x, y, angle, delay, duration) {
    const dx = Math.cos(angle), dy = Math.sin(angle);
    const muzzle = g.r.radius + g.r.shell + 2;
    // 检查从车心到最长可能炮口位置的扫掠空间。
    if (ray(g, x, y, dx, dy, muzzle + 3.2, g.shellRadius, false).d < muzzle + 3.2) return [];
    return flight(g, x + dx * muzzle, y + dy * muzzle, dx, dy, g.r.shotSpeed,
      delay, delay + Math.min(duration, g.r.lifetime), 0, false);
  }

  function shotScore(g, parts, o, delay, maxFlight, checkRange) {
    const radius = g.r.radius + g.r.shell;
    if (checkRange || !o.paths) {
      let possible = false;
      const moveSpeed = norm(o.vx, o.vy);
      for (const s of parts) {
        if (s.at >= delay + maxFlight) break;
        const end = Math.min(s.end, delay + maxFlight);
        const d2 = relativeDistance2(s.x - o.x, s.y - o.y, s.vx * (end - s.at), s.vy * (end - s.at));
        const bound = radius + 9 + end * moveSpeed;
        if (d2 >= bound * bound) continue;
        possible = true;
        break;
      }
      if (!possible) return 0;
      forecast(g, o);
    }
    let value = 0;
    for (let mode = 0; mode < 3; mode++) {
      if (o.weights[mode] === 0) continue;
      const track = o.paths[mode];
      let good = 0;
      for (const s of parts) {
        if (s.at >= delay + maxFlight || s.at >= ENEMY_DT * ENEMY_STEPS) break;
        const stop = Math.min(s.end, delay + maxFlight, ENEMY_DT * ENEMY_STEPS);
        let at = s.at;
        while (at < stop - 0.00001) {
          const j = Math.min(ENEMY_STEPS - 1, Math.floor(at / ENEMY_DT + 1e-7));
          const to = Math.min(stop, (j + 1) * ENEMY_DT);
          const f = (at - j * ENEMY_DT) / ENEMY_DT;
          const vx = track[j * 2 + 2] - track[j * 2], vy = track[j * 2 + 3] - track[j * 2 + 1];
          const ex = track[j * 2] + vx * f, ey = track[j * 2 + 1] + vy * f;
          const x = s.x + s.vx * (at - s.at) - ex;
          const y = s.y + s.vy * (at - s.at) - ey;
          const dt = to - at;
          const dx = (s.vx - vx / ENEMY_DT) * dt, dy = (s.vy - vy / ENEMY_DT) * dt;
          const band = radius + 9;
          if (Math.abs(x) < band + Math.abs(dx) && Math.abs(y) < band + Math.abs(dy)) {
            const d2 = relativeDistance2(x, y, dx, dy);
            if (d2 < band * band) {
              const d = Math.sqrt(d2);
              const t = (at + to) * 0.5 - delay;
              const chance = clamp((radius + 5 - d) / (11 + t * 5 + s.hop * 4), 0, 1);
              const reliability = 1 / (1 + t * (0.48 + o.mobility * 0.75) + s.hop * 0.24 + (s.uncertain ? 0.65 : 0));
              good = Math.max(good, chance * reliability);
            }
          }
          at = to;
        }
      }
      value += good * o.weights[mode];
    }
    return value;
  }

  function safeShot(g, parts, path) {
    const radius = g.r.radius + g.r.shell;
    const hardWindow = g.dt * MOVE_STEPS;
    for (const s of parts) {
      if (s.hop === 0) continue;
      if (s.at >= hardWindow + 0.30) break;
      const reserve = s.hop >= 2 ? 0.86 : 0.36;
      if (s.at < reserve - 0.02) {
        // 快速回弹必须给当前位置留出余量，避免把生存押在下一回合的油门上。
        const t = Math.min(s.end, reserve) - s.at;
        const extra = radius + (s.uncertain ? 15 : s.hop >= 2 ? 7 : 9);
        if (relativeDistance2(s.x - path[0].x, s.y - path[0].y, s.vx * t, s.vy * t) < extra * extra) {
          return false;
        }
      }
      const start = Math.floor(s.at / g.dt);
      const end = Math.floor(Math.min(s.end, hardWindow + 0.30) / g.dt);
      for (let j = start; j <= end; j++) {
        const a = Math.max(s.at, j * g.dt), b = Math.min(s.end, (j + 1) * g.dt);
        if (b <= a) continue;
        const point = path[Math.min(j, MOVE_STEPS)];
        const next = path[Math.min(j + 1, MOVE_STEPS)];
        const f = (a - j * g.dt) / g.dt, n = (b - a) / g.dt;
        const dx = next.x - point.x, dy = next.y - point.y;
        const x = s.x + s.vx * (a - s.at) - point.x - dx * f;
        const y = s.y + s.vy * (a - s.at) - point.y - dy * f;
        const pad = a < 0.28 ? 10 : a < hardWindow ? 8 : -3;
        const threshold = radius + pad + (s.uncertain ? 4 : 0);
        if (relativeDistance2(x, y, s.vx * (b - a) - dx * n, s.vy * (b - a) - dy * n)
          < threshold * threshold) return false;
      }
    }
    return true;
  }

  function safeLaunch(g, parts, x, y, angle, path) {
    if (!parts.length || !safeShot(g, parts, path)) return false;
    if (parts.length < 2 || parts[0].end > 0.34) return true;
    const dx = Math.cos(angle), dy = Math.sin(angle), muzzle = g.r.radius + g.r.shell + 3.4;
    const next = path[1];
    const fromX = x + (next.x - x) / TURN_SAMPLES, fromY = y + (next.y - y) / TURN_SAMPLES;
    if (ray(g, fromX, fromY, dx, dy, muzzle, g.shellRadius, false).d < muzzle) return false;
    const alternate = flight(g, fromX + dx * muzzle, fromY + dy * muzzle, dx, dy, g.r.shotSpeed, 0, 1.1, 0, true);
    return safeShot(g, alternate, path);
  }

  function shooting(g, state, movement, opponents, routePlan, danger) {
    const me = state.me, focus = routePlan.focus;
    let aim = Math.atan2(focus.y + focus.vy * 0.21 - me.y, focus.x + focus.vx * 0.21 - me.x);
    let target = focus.e.id;
    if (me.cooldown > 0.42 || state.ammo <= 0) {
      if (g.lock && g.opponents.has(g.lock.id) && g.tick - g.lock.tick <= 6) {
        aim = g.lock.angle;
        target = g.lock.id;
      }
      return {aim, target, fire: false};
    }
    const proposals = aimProposals(g, state, movement, opponents, routePlan, danger.nearby);
    let best = -Infinity, chosen = null;
    const checks = danger.nearby >= 10 ? 5 : danger.nearby >= 6 ? 8 : 12;
    for (let i = 0; i < Math.min(checks, proposals.length); i++) {
      const c = proposals[i];
      const parts = shotParts(g, c.x, c.y, c.angle, c.delay, 2.04);
      if (parts.length === 0) continue;
      const value = shotScore(g, parts, c.o, c.delay, 2.04);
      if (value < 0.07) continue;
      const score = value - c.delay * 0.29 - c.hops * 0.036 + (c.o === focus ? 0.018 : 0);
      if (score > best) {
        best = score;
        chosen = c;
      }
    }
    if (chosen) {
      aim = chosen.angle;
      target = chosen.o.e.id;
      g.lock = {id: target, angle: aim, hops: chosen.hops, tick: g.tick, length: chosen.length};
    }
    if (me.cooldown > 0.0001) return {aim, target, fire: false};
    // 开火可能读取转动前或第一个物理帧转动后的炮管。两条轨迹都要安全。
    const now = shotParts(g, me.x, me.y, me.gun, 0, 2.04);
    if (!safeLaunch(g, now, me.x, me.y, me.gun, movement.path)) return {aim, target, fire: false};
    const step = wrap(aim - me.gun);
    const aligned = Math.abs(step) < 0.008;
    const afterAngle = turnToward(me.gun, aim, g.r.turret / g.r.hz);
    const after = aligned ? now : shotParts(g, me.x, me.y, afterAngle, 0, 2.04);
    const safeAfter = aligned || safeLaunch(g, after, me.x, me.y, afterAngle, movement.path);
    let hit = 0, hitBefore = 0, actualTarget = target, beforeTarget = target;
    for (const o of opponents) {
      if (o.distance > 660) continue;
      const p = shotScore(g, now, o, 0, 1.96, true);
      const q = aligned ? p : safeAfter ? shotScore(g, after, o, 0, 1.96, true) : 0;
      if (Math.min(p, q) > hit) {
        hit = Math.min(p, q);
        actualTarget = o.e.id;
      }
      if (p > hitBefore) {
        hitBefore = p;
        beforeTarget = o.e.id;
      }
    }
    if (!aligned && hitBefore > hit + 0.03 && hitBefore >= Math.max(0.27, best - 0.09)) {
      // 当前角度已有机会时先固定炮管，避免转动破坏射线。
      aim = me.gun;
      hit = hitBefore;
      actualTarget = beforeTarget;
    }
    const minimum = state.ammo === 1 ? 0.29 : 0.22;
    const threshold = chosen && Math.abs(wrap(aim - me.gun)) > 0.062
      ? Math.max(minimum, best - 0.17) : minimum;
    return {aim, target: hit >= threshold ? actualTarget : target, fire: hit >= threshold};
  }

  return state => {
    const me = state.me;
    if (!me || me.alive === false || !state.enemies.some(e => e.alive !== false)) return {};
    if (!game || state.time < game.lastTime || game.id !== me.id || game.map.seed !== state.map.seed) {
      game = init(state.map, state.rules, me.id);
    }
    const g = game, elapsed = g.lastTime < 0 ? 0 : state.time - g.lastTime;
    const opponents = enemyHistory(g, state, elapsed);
    g.lastTime = state.time;
    g.tick++;
    calibrateShells(g, state, elapsed);
    const goal = route(g, state, opponents);
    const danger = dangerTable(g, state, opponents);
    const move = movePlan(g, me, goal, opponents, danger);
    const attack = shooting(g, state, move, opponents, goal, danger);
    return {heading: move.command.heading, move: move.command.move, aim: attack.aim,
      fire: attack.fire, target: attack.target, waypoint: goal.waypoint};
  };
})();

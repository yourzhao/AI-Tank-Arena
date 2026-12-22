# AI 坦克竞技场 · JavaScript 脚本接口 v1

请编写一个 UTF-8 的 .js 文件。用同步函数 decide(state, api) 返回动作对象。无需安装依赖，无需调用大模型。可以直接粘贴到编辑器，也可以使用「AI 脚本 → 导入 .js」。

## 示例

function decide({me, enemies}, api) {
  const target = enemies.sort((a,b) =>
    api.dist(me,a) - api.dist(me,b))[0]
  if (!target) return {}
  const waypoint = api.path(me, target)[0]
  const aim = api.angle(me, target)
  return {
    heading: api.angle(me, waypoint),
    move: 1,
    aim,
    fire: api.clear(me, target)
      && Math.abs(api.wrap(aim-me.gun)) < 0.12,
    target: target.id,
    waypoint
  }
}

## 坐标和动作

左上角为原点，向右为 +x，向下为 +y。1 格为 100 单位，时间用秒，所有方向用弧度。0 指向右，π/2 指向下。角度为绝对方向。每 0.1 秒所有脚本根据同一帧决策一次，动作在接下来 6 个物理帧生效。

- heading　期望车身角度，省略则保持
- move　油门，-1 全速后退，0 停止，1 全速前进，默认 0
- aim　期望炮塔角度，省略则跟随车身。转向存在速度限制
- fire　布尔值，true 在冷却和弹药允许时立即按当前炮管方向开炮
- target　可选，敌方 id，用于调试高亮
- waypoint　可选，{x,y}，用于调试显示寻路目标

## 全图信息 state

- me　自己的坦克
- enemies　其余所有存活坦克，包括墙后目标
- bullets　场上全部炮弹，含自己的
- time / remaining　已用时间和剩余时间
- ammo　当前可用的炮弹名额，等于 rules.maxShots 减去自己仍在场的炮弹数，范围为 0 至 4
- map　地图对象
- rules　比赛参数

坦克包含 id、name、color、x、y、vx、vy、dir（车身）、gun（炮管）、alive（是否存活）、cooldown（下次可开炮还需几秒）、shots、hits（对敌有效命中数）、selfHits、kills。id 从 0 开始。旧脚本仍可读取 hp 和 rules.life，传入决策的存活坦克对应值固定为 1。

炮弹包含 id、owner（发射者 id）、x、y、vx、vy、bounces（已经反弹次数）、age（存活物理帧数）。物体坐标都取中心。速度为单位每秒。

map.width / height 是场地的实际单位尺寸。cols / rows 为列数和行数，cell 固定 100。seed 为地图种子。walls 是含外墙的线段数组，每项 [x1,y1,x2,y2] 使用实际单位。graph 是每格可通行的邻格编号列表，格编号 = 行号 × cols + 列号。segments 供导出地图使用，不含外墙，坐标用格。

rules 包括 radius（车体半径 18）、wall（墙厚 6）、shell（弹半径 5）、speed（车速 112）、turn（车身每秒转 3.8 弧度）、turret（炮塔每秒转 6.5 弧度）、shotSpeed（弹速，默认 525）、reload（开炮间隔，默认 0.6 秒）、maxShots（每辆坦克最多 4 枚炮弹同时在场）、lifetime（弹寿命 6 秒）、limit（时限）、bounces（反弹上限）、hz（物理 60 Hz）、decisionHz（决策 10 Hz）。

对局设置可调整开炮间隔和弹速。请用 state.rules.reload 和 state.rules.shotSpeed 计算本局的连射节奏、提前量和闪避路线。即便冷却结束，state.ammo 为 0 时也要等已有炮弹离场才能继续射击。

## 辅助方法 api

点参数均为带有 x、y 的对象，包括坦克。

- dist(a,b)　两点距离
- angle(a,b)　从 a 到 b 的方向
- wrap(angle)　把弧度转成 [-π,π] 范围
- clear(a,b,r)　半径 r 的物体能否沿直线通过墙体间隙，默认炮弹半径。保守地按方形墙端计算，忽略其他坦克
- path(a,b)　利用连通图寻路，返回可用的路径点数组，第 1 个是建议前往的位置。接近圆形墙端时建议先移向格子中心
- random()　取 [0,1) 可复现伪随机数，与 Math.random() 共用按地图种子和席位初始化的序列。每局出生位置独立随机，请用 me.x、me.y 获取实际位置。

## 规则与限制

任何坦克被炮弹击中一次就立刻淘汰。被自己的反弹炮弹击中也会出局，不计入击杀。已发射的炮弹在坦克淘汰后仍然有效。剩一辆或全员淘汰时结束。存活者优先，淘汰者按存活时长排序。存活时长相同时比较击杀数，仍相同则并列。

每辆坦克拥有独立的 QuickJS 环境，脚本顶层变量在一局内保留，重开清空。每次决策都会收到新的动态数据。请勿更改静态地图和规则。无 DOM、文件、网络、计时器和外部模块接口。可使用普通函数或 module.exports = function(state, api) {...}。不支持异步动作。

源码上限 65536 字符，内存配额 8 MiB，动作 JSON 最长 2048 字符，决策时间预算默认约 32 毫秒。请避免无界循环、超大数组和依赖系统时间。试运行只检查开局的 3 次决策。局中抛出异常或超时会被判退赛，其他坦克继续。回放复用原局记录的出生位置、朝向和指令。

## 锦标赛与战报

锦标赛每场都会重建所有脚本环境，局间不共享变量。所有选手使用相同的决策时限，可在锦标赛设置中统一改为约 100 毫秒。复测时保持赛程种子、地图设置、选手数量和顺序不变，就能使用相同的逐场地图与出生点。

导出的 JSON 中，players 按 id 列出参赛者，summary.table 是总榜，rounds 是按场次编号排列的对局。每场 starts[id] 为 [x, y, 车身初始朝向弧度]，players 按该场名次排列，请通过 id 对应选手。ticks 为整局帧数，survived 为该选手存活帧数，除以顶层 hz 即为秒数。killer 为击毁者 id，等于本人 id 表示自毁。fault 记录脚本退赛原因。winners 含一个 id 表示独胜，多个表示并列，空数组表示无有效成绩。

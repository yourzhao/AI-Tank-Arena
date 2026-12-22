// 可直接导入的最小示例。坐标原点在左上，角度为弧度。
function decide(state, api) {
  const {me, enemies} = state
  const target = enemies.sort((a,b) => api.dist(me,a) - api.dist(me,b))[0]
  if (!target) return {}
  const waypoint = api.path(me, target)[0]
  const aim = api.angle(me, target)
  return {
    heading: api.angle(me, waypoint),
    move: 1,
    aim,
    fire: api.clear(me, target) && Math.abs(api.wrap(aim-me.gun)) < 0.12,
    target: target.id,
    waypoint
  }
}

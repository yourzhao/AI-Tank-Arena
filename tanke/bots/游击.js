// 游击手：预判敌人位置，保持射程，优先躲避威胁最大的炮弹。
const range = 245
let flank = 1
function decide({me, enemies, bullets, rules, time}, api) {
  const {dist, clear, angle, wrap, path} = api
  const score = e => dist(me,e) + (clear(me,e) ? 0 : 540)
  const enemy = enemies.sort((a,b) => score(a)-score(b))[0]
  if (!enemy) return {}
  const d = dist(me, enemy)
  const delay = Math.min(0.7, d / rules.shotSpeed)
  let lead = {x: enemy.x + enemy.vx*delay, y: enemy.y + enemy.vy*delay}
  if (!clear(me,lead)) lead = enemy
  const aim = angle(me,lead)
  const visible = clear(me,lead)
  if (Math.floor(time*10+0.01) % 21 === 0) flank *= -1
  let waypoint = path(me,enemy)[0]
  let heading = angle(me,waypoint)
  if (visible && d < range+100) {
    const bearing = angle(me,enemy)
    const theta = bearing + flank * (d < range*0.6 ? 2.6 : 1.25)
    const to = {x:me.x+70*Math.cos(theta), y:me.y+70*Math.sin(theta)}
    if (clear(me,to,rules.radius-0.5)) {heading=theta;waypoint=to}
    else flank *= -1
  }
  let move = 0.89, soon = 0.65
  for (const b of bullets) {
    if (b.owner===me.id && !b.bounces) continue
    const x=me.x-b.x, y=me.y-b.y
    const t=(x*b.vx+y*b.vy)/(rules.shotSpeed**2)
    if(t<0 || t>=soon || Math.hypot(x-t*b.vx,y-t*b.vy)>40) continue
    soon=t
    heading=Math.atan2(b.vy,b.vx)+(b.vx*y-b.vy*x>0 ? 1 : -1)*Math.PI/2
    move=1
  }
  if(Math.abs(wrap(heading-me.dir))>Math.PI/2) {heading+=Math.PI;move*=-1}
  return {heading,move,aim,fire:visible && Math.abs(wrap(me.gun-aim))<0.15,
          target:enemy.id,waypoint}
}

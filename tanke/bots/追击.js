// 追击手：沿最短通道接近目标，优先攻击暴露的坦克。
const standoff = 105
function decide({me,enemies,rules,time}, api) {
  const {angle,dist,wrap,path,clear}=api
  const score=e=>dist(me,e)+(clear(me,e)?0:420)
  const target=enemies.sort((a,b)=>score(a)-score(b))[0]
  if(!target) return {}
  const d=dist(me,target), lead=Math.min(d/rules.shotSpeed,0.55)
  let point={x:target.x+target.vx*lead,y:target.y+target.vy*lead}
  if(!clear(me,point)) point=target
  const aim=angle(me,point)
  const canFire=clear(me,point)
  let waypoint=path(me,target)[0], heading=angle(me,waypoint), move=1
  if(canFire && d<standoff) {
    heading=angle(me,target)+(Math.floor(time)%2?0.45:-0.45)
    move=-0.9
  } else if(Math.abs(wrap(heading-me.dir))>1.2) move=0.15
  return {move,heading,aim,fire:canFire && Math.abs(wrap(aim-me.gun))<0.16,
          target:target.id,waypoint}
}

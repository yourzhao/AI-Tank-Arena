// 利用镜像点查找一次反弹路线。瞄准时也保持移动。
const reach = 770
function decide({me,enemies,rules,map,time}, api) {
  const {angle,dist,wrap,path,clear}=api
  const enemy=enemies.sort((a,b)=>dist(a,me)-dist(b,me))[0]
  if(!enemy) return {}
  const d=dist(me,enemy), k=Math.min(d/rules.shotSpeed,0.72)
  const lead={x:enemy.x+k*enemy.vx,y:enemy.y+k*enemy.vy}
  let point=clear(me,lead) ? lead : clear(me,enemy) ? enemy : null
  if(!point && rules.bounces) {
    let best=reach
    for(const [x,y,X,Y] of map.walls) {
      const vert=x===X, a=vert?'x':'y', b=vert?'y':'x'
      const wall=vert?x:y
      const hit=wall+Math.sign(me[a]-wall)*(rules.shell+rules.wall/2+0.2)
      if((me[a]-hit)*(enemy[a]-hit)<=0) continue
      const f=(hit-me[a])/(2*hit-enemy[a]-me[a])
      const side=me[b]+f*(enemy[b]-me[b])
      if(side<(vert?y:x)+4 || side>(vert?Y:X)-4) continue
      const p={[a]:hit,[b]:side}
      const len=dist(me,p)+dist(p,enemy)
      if(len<best && clear(me,p) && clear(enemy,p)) {point=p;best=len}
    }
  }
  const waypoint=path(me,enemy)[0]
  const heading=angle(me,waypoint)
  const aim=angle(me,point||enemy)
  let move=point ? (d<160 ? -0.7 : 0.45) : 1
  if(point && Math.floor(time*2)%4===1) move=-0.5
  return {heading,move,aim,fire:!!point && Math.abs(wrap(me.gun-aim))<0.12,
          target:enemy.id,waypoint}
}

import {test} from 'node:test'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {defaults,settings,generate,readMap,exportMap,spawns,randomSource} from '../src/map.js'
import {rules,step,observation,compare,createWorld,wallHit,forecast} from '../src/physics.js'
import {loadEngine,BotVM} from '../src/sandbox.js'
import {makeRoster} from '../src/roster.js'

const arena=generate(defaults)
const flat=readMap({cols:9,rows:6,seed:22,segments:[]})
function world(opts={},map=flat) {
  const w=createWorld(map,{...defaults,...opts},[{name:'A'},{name:'B'}])
  for(const [i,t] of w.tanks.entries()) Object.assign(t,{x:150+200*i,y:150,dir:i*Math.PI,gun:i*Math.PI})
  return w
}
const near=(a,b)=>assert.ok(Math.abs(a-b)<0.0001,a+' ≠ '+b)
function advance(w,n,a=[]) {
  for(let i=0;i<n;i++)step(w,a)
}
const engine=await loadEngine()
const vm=code=>new BotVM(engine,code,arena,defaults,0)
const demos=makeRoster(['游击','追击','反弹'].map(n=>readFileSync('bots/'+n+'.js','utf8')))

test('seeded generation, connected passages and safe spawns for 2 to 8 tanks',()=>{
  for(let seed=0;seed<65;seed++) {
    const options=seed?{...defaults,cols:7+seed%24,rows:5+seed%14,density:seed%2?100:seed,seed}:defaults
    const m=generate(options)
    assert.deepEqual(m,generate(options))
    assert.deepEqual(readMap(exportMap(m)),m)
    const seen=new Set([0])
    for(const i of seen)for(const j of m.graph[i])seen.add(j)
    assert.equal(seen.size,m.cols*m.rows)
    for(let n=2;n<=8;n++) {
      const pts=spawns(m,n,randomSource(seed*10+n))
      for (const [i,[px,py]] of pts.entries()) {
        for(const [x,y,X,Y] of m.walls) {
          const dx=px-Math.max(x,Math.min(px,X)),dy=py-Math.max(y,Math.min(py,Y))
          assert.ok(Math.hypot(dx,dy)>=rules.radius+rules.wall/2)
        }
        for(const [a,b] of pts.slice(0,i))assert.ok(Math.hypot(px-a,py-b)>=100)
      }
    }
  }
})
test('new games on identical maps reroll each tank while preserving the walls',()=>{
  for(const map of [arena,readMap(exportMap(arena)),flat]) {
    const layout=exportMap(map)
    const roster=demos.slice(0,5)
    const first=createWorld(map,defaults,roster)
    const second=createWorld(map,defaults,roster)
    for(let i=0;i<roster.length;i++)
      assert.notDeepEqual(first.starts[i].slice(0,2),second.starts[i].slice(0,2))
    assert.deepEqual(exportMap(map),layout)
    const original=structuredClone(first.tanks)
    advance(first,12,roster.map(()=>({move:1,heading:0})))
    const replay=createWorld(map,defaults,roster,first.starts)
    assert.deepEqual(replay.tanks,original)
  }
})
test('eight tanks on the smallest map always occupy distinct, spaced cells',()=>{
  const map=generate({...defaults,cols:7,rows:5,density:100})
  for(let i=0;i<500;i++) {
    const pts=spawns(map,8,randomSource(i))
    for(const [j,[x,y]] of pts.entries()) {
      for(const [a,b] of pts.slice(0,j)) assert.ok(Math.hypot(x-a,y-b)>=map.cell)
    }
  }
})
test('map validation rejects closed, skew and overlapping wall layouts',()=>{
  const make=segments=>readMap({cols:8,rows:6,segments})
  assert.throws(()=>make([[1,0,1,1],[0,1,1,1]]),/封闭/)
  assert.throws(()=>make([[2,1,3,2]]),/水平/)
  assert.throws(()=>make([[1,1,4,1],[2,1,4,1]]),/重叠/)
  assert.throws(()=>make([[1,-1,2,-1]]),/坐标/)
})
test('wall reflection is specular with finite radius and correct corner response',()=>{
  const p=forecast(flat,{x:50,y:70},-Math.PI/4,1,180)
  near(p[1].y,8);near(p[1].x,112)
  near(p[2].x-112,p[2].y-8)
  const q=forecast(flat,{x:150,y:150},-3*Math.PI/4,1,260)
  near(q[1].x,8);near(q[1].y,8);near(q[2].x,q[2].y)
  assert.ok(q[2].x>8)
  const cap=wallHit([[110,100,330,100]],106,0,0,1,180,8)
  near(cap.nx,-.5);near(cap.ny,-Math.sqrt(.75))
})
test('older saved maps get faster defaults and out-of-range speeds are rejected',()=>{
  const old={cols:11,rows:7,seed:42,density:65,limit:60,bounces:2}
  assert.deepEqual(settings(old),{...old,reload:0.6,shotSpeed:525})
  for(const reload of [0,0.25,3,NaN]) assert.throws(()=>settings({...old,reload}),/开炮间隔/)
  for(const shotSpeed of [0,120.5,901,NaN]) assert.throws(()=>settings({...old,shotSpeed}),/炮弹速度/)
})
test('both tanks get the configured shot speed and identical firing intervals',()=>{
  for(const opts of [defaults,{reload:1.1,shotSpeed:315},{reload:0.2,shotSpeed:900}]) {
    const w=world(opts)
    w.tanks[1].y=450
    const fire=[{fire:true},{fire:true}]
    step(w,fire)
    near(w.bullets[0].vx,opts.shotSpeed)
    near(w.bullets[1].vx,-opts.shotSpeed)
    near(w.bullets[0].x-150,opts.shotSpeed/rules.hz)
    const ticks=Math.round(opts.reload*rules.hz)
    advance(w,ticks-1,fire)
    assert.deepEqual(w.tanks.map(t=>t.shots),[1,1])
    step(w,fire)
    assert.deepEqual(w.tanks.map(t=>t.shots),[2,2])
    assert.deepEqual(w.events.filter(e=>e.kind==='shot').map(e=>e.tick),[1,1,1+ticks,1+ticks])
  }
})
test('custom speeds reach the bot and faster shooting still respects the shell cap',()=>{
  const w=world({reload:0.2,shotSpeed:200})
  w.tanks[1].y=450
  const bot=new BotVM(engine,'function decide(s){return {aim:s.rules.reload,heading:s.rules.shotSpeed,fire:s.ammo===4 && s.rules.maxShots===4}}',w.map,w.config,0)
  try {
    assert.deepEqual(bot.decide(observation(w,0)),{move:0,fire:true,aim:0.2,heading:200})
  } finally {bot.close()}
  advance(w,60,[{fire:true}])
  assert.equal(w.tanks[0].shots,4)
  assert.equal(w.bullets.length,4)
  assert.equal(observation(w,0).ammo,0)
  assert.equal(observation(w,1).ammo,4)
  w.bullets[0].age=rules.lifetime*rules.hz
  step(w,[])
  assert.equal(observation(w,0).ammo,1)
  step(w,[{fire:true}])
  assert.equal(w.tanks[0].shots,5)
  assert.equal(w.bullets.length,4)
})
test('the fastest projectile cannot tunnel through a wall on a bounce',()=>{
  const w=world({shotSpeed:900},readMap({...exportMap(flat),segments:[[2,1,2,2]]}))
  w.tanks[0].x=179
  step(w,[{fire:true}])
  assert.equal(w.events.filter(e=>e.kind==='bounce').length,1)
  assert.equal(w.tanks[0].alive,false)
  assert.equal(w.tanks[1].alive,true)
})
test('a single hit eliminates instantly even with a previously saved multi-hit setting',()=>{
  const saved={...defaults,life:9}
  assert.deepEqual(settings(saved),defaults)
  const w=world(saved)
  step(w,[{fire:true}])
  const ticksToHit=Math.ceil((200-rules.radius-rules.shell)*rules.hz/w.config.shotSpeed)
  advance(w,ticksToHit-2)
  assert.equal(w.tanks[1].alive,true)
  step(w,[])
  assert.equal(w.tanks[1].alive,false)
  assert.equal(w.tanks[1].died,w.tick)
  assert.equal(w.tanks[0].shots,1)
  assert.equal(w.tanks[0].kills,1)
  assert.equal(observation(w,0).enemies.length,0)
  assert.equal(w.over,'最后存活')
  assert.equal(w.events.filter(e=>e.kind==='out').length,1)
})
test('multiple simultaneous hits on one target grant one elimination',()=>{
  const w=world()
  step(w,[{fire:true}])
  w.bullets.push({...w.bullets[0],id:1})
  advance(w,40)
  assert.equal(w.tanks[0].kills,1)
  assert.equal(w.events.filter(e=>e.kind==='out').length,1)
})
test('early shells ignore shooter, the first returning hit eliminates the shooter',()=>{
  const w=world()
  w.tanks[0].gun=Math.PI
  step(w,[{aim:Math.PI,fire:true}])
  assert.equal(w.tanks[0].alive,true)
  advance(w,60)
  assert.equal(w.tanks[0].alive,false)
  assert.equal(w.over,'最后存活')
  assert.equal(w.events.filter(e=>e.kind==='bounce').length,1)
  assert.equal(w.tanks[0].selfHits,1)
  assert.equal(w.tanks[0].kills,0)
  assert.equal(w.tanks[0].hits,0)
  assert.equal(w.bullets.length,0)
})
test('a tank firing into an adjacent wall cannot shoot through it',()=>{
  const w=world({bounces:0},readMap({...exportMap(flat),segments:[[2,1,2,2]]}))
  w.tanks[0].x=179
  step(w,[{fire:true}])
  advance(w,90,[{move:1}])
  near(w.tanks[0].x,179)
  assert.equal(w.tanks[1].alive,true)
  assert.equal(w.bullets.length,0)
})
test('both tanks can move, aim and collide without overlapping',()=>{
  const w=world()
  advance(w,80,[{move:1,aim:Math.PI/2},{move:1}])
  near(w.tanks[1].x-w.tanks[0].x,36)
  near(w.tanks[0].dir,0);near(w.tanks[0].gun,Math.PI/2)
})
test('simultaneous lethal shots produce a tie and end playback',()=>{
  const w=world()
  step(w,[{fire:true},{fire:true}])
  advance(w,90)
  assert.equal(w.over,'全员淘汰')
  assert.equal(w.tanks[0].kills,1)
  assert.equal(compare(...w.tanks),0)
  const tick=w.tick
  step(w,[])
  assert.equal(w.tick,tick)
})
test('ranks distinguish surviving, defeated, timed out and disqualified bots',()=>{
  const w=world({limit:15})
  advance(w,900)
  assert.equal(w.over,'时间到')
  w.tanks[1].kills=2
  assert.ok(compare(...w.tanks)>0)
  const v=world()
  step(v,[{fault:'超时'},{}])
  assert.equal(v.over,'最后存活')
  assert.ok(compare(...v.tanks)>0)
})
test('old bot inputs still resolve without introducing health into the simulation',()=>{
  const w=world()
  const bot=vm('function decide(s){return {move:s.me.hp,aim:s.rules.life,heading:s.enemies[0].hp}}')
  assert.deepEqual(bot.decide(observation(w,0)),{move:1,aim:1,heading:1,fire:false})
  assert.ok(w.tanks.every(t=>!('hp' in t)))
  bot.close()
})
test('script runtime keeps state per bot, separates global objects and limits bad commands',()=>{
  const a=vm('let n=0; function decide(s){s.me.alive=false;return {aim:n++,move:9,fire:typeof window==="undefined"&&typeof fetch==="undefined"&&typeof require==="undefined"}}')
  const b=vm('module.exports=()=>({fire:typeof n==="undefined"})')
  const w=world(),s=observation(w,0)
  assert.deepEqual(a.decide(s),{aim:0,move:1,fire:true})
  assert.equal(a.decide(s).aim,1)
  assert.equal(w.tanks[0].alive,true)
  assert.equal(b.decide(s).fire,true)
  a.close();b.close()
  assert.throws(()=>vm('if ('),/SyntaxError/)
  assert.throws(()=>vm('const x=2'),/缺少/)
  const bad=vm('function decide(){return {move:Infinity}}')
  assert.throws(()=>bad.decide(s),/有限/)
  bad.close()
})
test('runaway decision times out, other VMs keep working',()=>{
  const bad=vm('function decide(){while(true){}}')
  assert.throws(()=>bad.decide({}),/超时|interrupted/)
  bad.close()
  const good=vm('export default function(){return {aim:1}}')
  assert.equal(good.decide({}).aim,1)
  good.close()
})
for(const [count,seed] of [[2,999],[5,1147],[8,43]]) {
  test(count+' local scripts complete a match and replay identically',()=>{
    const config={...defaults,seed},m=generate(config)
    const players=demos.slice(0,count)
    const w=createWorld(m,config,players,spawns(m,count,randomSource(seed)))
    const bots=players.map(({code},i)=>new BotVM(engine,code,m,config,i))
    const inputs=[]
    try {
      while(!w.over) {
        if(w.tick%6===0) inputs.push(bots.map((bot,i)=>w.tanks[i].alive?bot.decide(observation(w,i)):{}))
        step(w,inputs.at(-1))
        assert.ok(w.tick<=7200)
      }
    } finally {bots.forEach(bot=>bot.close())}
    assert.equal(w.events.filter(e=>e.kind==='hit').length,w.tanks.filter(t=>!t.alive).length)
    assert.ok(w.events.some(e=>e.kind==='hit'))
    const r=createWorld(m,config,players,w.starts)
    for(const a of inputs)advance(r,6,a)
    assert.deepEqual(r,w)
    for(const t of w.tanks)assert.ok(Number.isFinite(t.x)&&Number.isFinite(t.y))
  })
}
test('release HTML contains no external scripts, styles or module loads',()=>{
  const s=readFileSync('index.html','utf8')
  assert.doesNotMatch(s,/耐久|name="life"/)
  assert.doesNotMatch(s,/<script[^>]*\ssrc=|<link[^>]+stylesheet|\/\*APP\*\//i)
  assert.match(s,/WebAssembly/)
  assert.match(s,/createObjectURL/)
  const js=s.split('<script>')[1].split('</script>')[0]
  assert.doesNotThrow(()=>new Function(js))
})

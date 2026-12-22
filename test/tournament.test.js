import {test} from 'node:test'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {defaults,generate,readMap} from '../src/map.js'
import {rules,step} from '../src/physics.js'
import {loadEngine} from '../src/sandbox.js'
import {colors,makeRoster} from '../src/roster.js'
import {createPlan,roundWorld,standings,roundResult,reportJson,summaryCsv} from '../src/tournament.js'
import {Match} from '../src/match.js'
import {CupSession} from '../src/cup-session.js'

const engine=await loadEngine()
const roster=makeRoster(['游击','追击','反弹'].map(n=>readFileSync('bots/'+n+'.js','utf8')))
  .map((b,i)=>({...b,color:colors[i]}))
const setup={config:defaults,map:generate(defaults),roster:roster.slice(0,5)}
const options={count:100,seed:1204,parallel:2}

test('plans freeze the selected lineup and enforce tournament limits',()=>{
  const source=structuredClone(setup)
  const plan=createPlan(source,options)
  source.roster[0].code='changed'
  source.config.reload=2
  assert.equal(plan.roster[0].code,roster[0].code)
  assert.equal(plan.config.reload,defaults.reload)
  assert.equal(plan.budget,32)
  assert.equal(createPlan(source,{...options,count:1,budget:100}).parallel,1)
  for(const item of [{count:0},{count:1001},{count:1.5},{seed:1e9},{parallel:7},{budget:0}])
    assert.throws(()=>createPlan(source,{...options,...item}))
  assert.throws(()=>createPlan({...setup,roster:[roster[0]]},options))
})

test('the same schedule yields the same starts regardless of parallelism, including on imported maps',()=>{
  const a=createPlan(setup,options)
  const b=createPlan(setup,{...options,parallel:4})
  assert.deepEqual(roundWorld(a,19),roundWorld(b,19))
  assert.notDeepEqual(roundWorld(a,19).map.walls,roundWorld(a,20).map.walls)
  const map=readMap({...defaults,segments:[[2,2,3,2]]})
  const fixed=createPlan({...setup,map},{...options,fixed:true})
  const one=roundWorld(fixed,1),two=roundWorld(fixed,2)
  assert.deepEqual(one.map,map)
  assert.deepEqual(two.map,map)
  assert.notDeepEqual(one.starts,two.starts)
  assert.deepEqual(one.starts,roundWorld(a,1).starts)
})

test('sliced tournament simulation reproduces a full game and its exact recorded replay',()=>{
  const plan=createPlan({...setup,roster},options)
  const match=new Match(engine,plan,20)
  let data=match.advance(0)
  assert.equal(data.tick,rules.hz/rules.decisionHz)
  while(!data.round)data=match.advance(0)
  const repeated=new Match(engine,plan,20).advance(Infinity)
  assert.deepEqual(data,repeated)
  const playback=roundWorld(plan,20)
  for(const input of data.tape) for(let j=0;j<6;j++)step(playback,input)
  const killer=[]
  for(const e of playback.events)if(e.kind==='hit')killer[e.victim]=e.owner
  assert.deepEqual(roundResult(playback,20,killer),data.round)
  assert.ok(playback.over)
  assert.equal(data.round.players.length,8)
})

test('tied timeouts, suicides and script forfeits keep distinct statistics',()=>{
  const plan=createPlan({...setup,roster:roster.slice(0,4)},options)
  const w=roundWorld(plan,1)
  w.tick=7200;w.over='时间到'
  Object.assign(w.tanks[2],{alive:false,died:480,selfHits:1})
  Object.assign(w.tanks[3],{alive:false,died:620,fault:'error'})
  const a=roundResult(w,1,[null,null,2])
  assert.deepEqual(a.players.map(p=>p.rank),[1,1,3,null])
  assert.deepEqual(a.winners,[0,1])
  w.tanks[0].kills=1
  const b=roundResult(w,2,[null,null,2])
  const {draws,timeouts,table}=standings(plan,[a,b])
  assert.equal(draws,1)
  assert.equal(timeouts,2)
  assert.equal(table[0].winRate,0.5)
  assert.equal(table[0].avgKills,0.5)
  assert.equal(table[1].ties,1)
  assert.equal(table[1].avgRank,1.5)
  assert.equal(table[2].selfDestructRate,1)
  assert.equal(table[2].avgSeconds,8)
  assert.equal(table[3].faults,2)
  assert.equal(table[3].avgRank,4)
  assert.deepEqual(standings(plan,[a]).table.map(p=>p.rank),[1,1,3,4])
})

test('script exceptions are confined to one player and disqualification grants no wins',()=>{
  const bad={name:'bad',code:'function decide(){throw Error("bye")}'}
  const idle={name:'idle',code:'function decide(){return {}}'}
  for(const opponent of [bad,idle]) {
    const plan=createPlan({...setup,roster:[bad,opponent]},options)
    const {round}=new Match(engine,plan,1).advance(Infinity)
    assert.match(round.players.find(p=>p.id===0).fault,/bye/)
    assert.equal(round.ticks,1)
    assert.deepEqual(round.winners,opponent===idle?[1]:[])
    assert.equal(standings(plan,[round]).voids,opponent===idle?0:1)
  }
  const invalid=createPlan({...setup,roster:[{...bad,code:'if ('},idle]},options)
  assert.throws(()=>new Match(engine,invalid,1),/bad 初始化失败/)
})

test('exports quote spreadsheet cells, include map and seat details, omit scripts and sort concurrent results',()=>{
  const plan=createPlan(setup,{...options,fixed:true})
  plan.roster[0].name='=1,"A"'
  plan.roster[0].code+='\n// unique-code-marker'
  const rounds=[2,1].map(n=>new Match(engine,plan,n).advance(Infinity).round)
  const csv=summaryCsv(plan,rounds)
  assert.ok(csv.startsWith('\uFEFF'))
  assert.ok(csv.includes(`"'=1,""A"""`))
  const text=reportJson(plan,rounds),data=JSON.parse(text)
  assert.ok(!text.includes('unique-code-marker'))
  assert.equal(data.summary.completed,2)
  assert.deepEqual(data.rounds,[rounds[1],rounds[0]])
  assert.deepEqual(data.options.fixed.segments,setup.map.segments)
  assert.deepEqual(data.rounds[0].starts,roundWorld(plan,1).starts)
})

function delayed() {
  const pending=[]
  let closed=0
  const channel=()=>({
    send:request=>new Promise(resolve=>pending.push({...request,resolve})),
    close:()=>closed++
  })
  async function finish(i=0) {
    const [job]=pending.splice(i,1)
    job.resolve({round:{number:job.number},tape:[job.number]})
    await Promise.resolve()
  }
  return {pending,channel,finish,get closed(){return closed}}
}
test('pausing freezes an in-flight result and resuming never runs a round twice',async()=>{
  const d=delayed()
  const session=new CupSession({plan:createPlan(setup,{...options,count:3})},d.channel,()=>{})
  session.resume()
  session.pause()
  await d.finish(1)
  assert.equal(session.rounds.length,0)
  session.resume()
  assert.deepEqual(session.rounds,[{number:2}])
  assert.deepEqual(d.pending.map(p=>p.number),[1,3])
  await d.finish()
  await d.finish()
  assert.equal(session.status,'completed')
  assert.equal(d.closed,2)
  assert.deepEqual(session.rounds.map(r=>r.number),[2,1,3])
})

test('after reload only unfinished numbers are scheduled, and stopping ignores pending worker replies',async()=>{
  const d=delayed()
  const plan=createPlan(setup,{...options,count:4})
  const session=new CupSession({plan,rounds:[{number:2}],status:'running'},d.channel,()=>{})
  assert.equal(session.status,'paused')
  session.resume()
  assert.deepEqual(d.pending.map(p=>p.number),[1,3])
  await d.finish()
  session.end()
  await d.finish()
  await d.finish()
  session.resume()
  assert.equal(session.status,'stopped')
  assert.equal(d.closed,2)
  assert.deepEqual(session.rounds.map(r=>r.number),[2,1])
})

test('1000 scheduled games finish once each and only 10 action tapes are retained',async()=>{
  const plan=createPlan(setup,{...options,count:1000,parallel:4})
  const channel=()=>({send:async({number})=>({round:{number},tape:[number]}),close(){}})
  const {promise,resolve}=Promise.withResolvers()
  const session=new CupSession({plan},channel,()=>{if(session.finished)resolve()})
  session.resume()
  await promise
  assert.equal(session.status,'completed')
  assert.equal(new Set(session.rounds.map(r=>r.number)).size,1000)
  assert.deepEqual([...session.tapes.keys()],session.rounds.slice(-10).map(r=>r.number))
})

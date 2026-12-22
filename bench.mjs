import {defaults,generate} from './src/map.js'
import {rules,step,createWorld,observation} from './src/physics.js'
import {loadEngine,BotVM} from './src/sandbox.js'
import {readFileSync} from 'node:fs'
import {makeRoster} from './src/roster.js'
const engine=await loadEngine()
const roster=makeRoster(['游击','追击','反弹'].map(n=>readFileSync('bots/'+n+'.js','utf8')))
for(const [seed,count] of [[1147,5],[999,2],[43,8]]) {
  const config={...defaults,seed}
  const m=generate(config)
  const players=roster.slice(0,count)
  const w=createWorld(m,config,players)
  const bots=players.map(({code},id)=>new BotVM(engine,code,m,config,id))
  let cmd
  console.time('round')
  while(!w.over) {
    if(w.tick%(rules.hz/rules.decisionHz)===0) {
      cmd=bots.map((b,i)=>w.tanks[i].alive?b.decide(observation(w,i)):{})
    }
    step(w,cmd)
  }
  console.timeEnd('round')
  console.log(seed,w.tick/rules.hz,w.over,w.tanks.map(t=>[t.name,t.alive,t.kills,t.selfHits,t.shots]))
  bots.forEach(b=>b.close())
}

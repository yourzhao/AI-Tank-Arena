import {createServer} from 'node:http'
import {readFile} from 'node:fs/promises'
const server=createServer(async (req,res)=>{
  if(!['/','/index.html'].includes(req.url.split('?')[0])) {
    res.writeHead(404);res.end();return
  }
  try {
    const data=await readFile(new URL('./index.html',import.meta.url))
    res.writeHead(200,{'Content-Type':'text/html; charset=utf-8','Cache-Control':'no-store'})
    res.end(data)
  } catch {res.writeHead(500);res.end('Run npm run build first.')}
})
server.listen(Number(process.env.PORT||4173),'127.0.0.1',()=>{
  console.log('http://127.0.0.1:'+server.address().port+'/')
})

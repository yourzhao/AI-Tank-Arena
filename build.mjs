import {build} from 'esbuild'
import {readFile,writeFile} from 'node:fs/promises'
import {resolve,dirname} from 'node:path'

const read=path=>readFile(path,'utf8')
const base={bundle:true,platform:'browser',target:'es2021',write:false,charset:'utf8',minify:true,legalComments:'none'}
const worker=await build({...base,entryPoints:['src/worker.js'],external:['fs']})
const main=await build({...base,entryPoints:['src/main.js'],plugins:[{
  name:'inline-offline-assets',
  setup(b) {
    b.onResolve({filter:/^worker:arena$/},args=>({path:args.path,namespace:'inline'}))
    b.onLoad({filter:/.*/,namespace:'inline'},()=>({contents:worker.outputFiles[0].text,loader:'text'}))
    b.onResolve({filter:/\?text$/},args=>({path:resolve(dirname(args.importer),args.path.slice(0,-5)),namespace:'text'}))
    b.onLoad({filter:/.*/,namespace:'text'},async args=>({contents:await read(args.path),loader:'text'}))
  }
}]})
const license=await read('node_modules/@jitl/quickjs-singlefile-cjs-release-sync/LICENSE')
const css=await read('src/ui.css')
const html=(await read('src/ui.html')).replace('/*STYLE*/',()=>css)
  .replace('/*APP*/',()=>main.outputFiles[0].text.replace(/<\/script/ig,'<\\/script'))
  .replace('</body>',()=>'<!--\n'+license+'\n-->\n</body>')
await writeFile('index.html',html)
console.log('index.html · '+Math.round(Buffer.byteLength(html)/1024)+' KiB · offline')

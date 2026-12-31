// An explicit list of unnamed points. These entries supply no theorem or
// evidence of priority. They are kept outside the public import inventory.
import assert from 'node:assert/strict'
import { geometry } from './layout.mjs'
export function attach(graph, anonymous) {
  const {topics,connections,units}=anonymous
  const concepts=graph.concepts
  const edges=graph.charts[0].edges
  const groups={}, hidden={}, belongs={}
  const check=(id,owner,state)=>{
    assert(/^(?:[GR]\d{2}|M\d{3})$/.test(id))
    assert(['claude','gpt','lab'].includes(owner))
    assert(['candidate','review','working','internal'].includes(state))
  }
  for(const [id,g,owner,state] of units){
    check(id,owner,state)
    check(g,owner,state)
    assert(/^M/.test(id)&&/^G/.test(g)&&!hidden[id])
    belongs[id]=g
    hidden[id]={owner,state,symbol:id,scope:'Unnamed module',deps:[],defs:[],masked:true,group:g}
    groups[g]??={owner,state,symbol:g,scope:'Unnamed module group',deps:[],defs:[],masked:true,members:[]}
    const group=groups[g]
    group.members.push(id)
    assert(group.owner===owner)
    if(state==='working'||state==='review')group.state=state
  }
  let count=0
  for(const [id,g,,,deps] of units)for(const p of deps){
    assert((hidden[p]||graph.files[p]?.owner&&graph.files[p].owner!=='lib')&&p!==id&&!hidden[id].deps.includes(p))
    hidden[id].deps.push(p)
    count++
    const parent=belongs[p]||p
    if(parent!==g&&!groups[g].deps.includes(parent))groups[g].deps.push(parent)
  }
  for(const [k,owner,state,file] of topics){
    check(k,owner,state)
    assert(/^R/.test(k)&&!concepts[k]&&(!file||hidden[file]))
    concepts[k]={label:k,tag:'Unnamed topic',owner,state,file,masked:true,links:[],
      note:'Only the position, recorded assistance and current status are shown. No mathematical claim or priority statement accompanies this entry.'}
  }
  for(const [a,b] of connections){
    assert(concepts[a]&&concepts[b]&&(concepts[a].masked||concepts[b].masked))
    edges.push([a,b,'context','Direction of a recorded connection. Its mathematical content is withheld.'])
  }
  const modules=Object.keys(graph.files).length
  const direct=Object.values(graph.files).reduce((a,b)=>a+b.deps.length,0)
  const internal=Object.values(graph.files).filter(f=>f.owner!=='lib').length
  graph.inventory={modules,direct,internal,external:modules-internal,anonymous:units.length,
    relations:count,topics:topics.length,connections:connections.length}
  graph.collapsed={...graph.files,...groups}
  graph.expanded={...graph.files,...hidden}
  // Draw only the edges given here. External library names are omitted for
  // unnamed work, so some points are genuinely disconnected in this view.
  const layout=geometry({...graph,files:graph.collapsed})
  graph.positions=layout
  graph.overview=layout.code
  graph.detailed=geometry({...graph,files:graph.expanded}).code
  graph.files=graph.collapsed
  // Store each record once in the static page and share it at load time.
  delete graph.collapsed
  graph.expanded=hidden
  graph.labels={groups:Object.keys(groups).sort(),modules:Object.keys(hidden).sort()}
  return graph
}

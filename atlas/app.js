'use strict'
const get=id=>document.getElementById(id)
const e=x=>String(x??"").replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;").replaceAll("'","&#39;")
const d=JSON.parse(get('data').textContent)
const who={claude:"Claude",gpt:"GPT",lib:"mathlib",open:"Open question",lab:"Unassigned"}
const kinds={proof:"Proof",method:"Comparison",idea:"Question",context:"Undisclosed"}
const ui={
 "context":"Undisclosed connection",
 "masked":"Unnamed points",
 "expandUnits":"Expand groups",
 "groupUnits":"Fold groups",
  "status": [
    "Published",
    "Under review",
    "In progress",
    "Candidate",
    "External",
    "Unreleased"
  ],
  "legendTitle": "Colour shows status. Select to hide or restore a group.",
  "group": [
    "All",
    "1 hop",
    "2 hops",
    "All inputs",
    "Dependents"
  ],
  "research": "Research",
  "imports": "Lean imports",
  "paths": [
    "Within the current graph",
    "Only direct neighbours",
    "Direct neighbours and their neighbours",
    "Follow arrows backwards to all inputs",
    "Follow arrows forwards to all dependent modules"
  ],
  "lookup": [
    "Find a topic or contributor",
    "Find a module or declaration"
  ],
  "locate": "Find",
  "open": "Expand",
  "exit": "Collapse",
  "exitHint": "Enlarge the graph. Use Esc to return.",
  "keys": "Interactive three-dimensional graph. Arrow keys rotate, plus and minus zoom, F centres, R resets. The adjacent list also supports keyboard navigation.",
  "plus": "Zoom in",
  "minus": "Zoom out",
  "centre": "Centre on selection",
  "reset": "Reset",
  "imported": "Imports",
  "statusKey": "Status",
  "authorKey": "Source",
  "direct": "Direct import",
  "help": "Drag to rotate. Shift-drag to pan. Scroll or pinch to zoom. Drag a node to move it.",
  "captions": [
    "Near labels",
    "Key labels",
    "More labels"
  ],
  "tagToggle": "Show status",
  "none": "No match",
  "back": "← Back",
  "whole": "Full result",
  "trace": "Lean imports →",
  "source": "Lean source",
  "mathSource": "Pinned mathlib source",
  "mathNote": "Direct library entry. Imports inside mathlib are outside this graph.",
  "codeIn": "Direct imports",
  "codeOut": "Imported by",
  "thingsIn": "Incoming",
  "thingsOut": "Outgoing",
  "nodes": " nodes",
  "units": " modules",
  "edges": " edges",
  "empty": "No labelled declarations",
  "pin": "Spatial distance has no mathematical meaning.",
  "fallback": "Read the argument",
  "credits": "Shapes identify recorded AI assistance under the direction of zh3nggg.",
  "allHidden": "Keep one group visible",
  "codeDesc": " implementation modules and {n} direct mathlib entries. Each arrow goes from a dependency to the file importing it. This view does not trace uses of individual theorems.",
  "graphDesc": "Solid arrows mark uses in an argument. Dashes connect methods or comparisons. Dotted arrows lead to questions. Select a node to see the evidence.",
  "more": "How to read this map",
  "edgeSource": "Source",
  "codeCount": "Showing ",
  "inView": "Selected",
  "title": "TROIKA"
}
let mode, focusNode='', leanKey='', mapKey='main'
const defaultLean='ThreeBody.SitnikovSize.Local'
const locate=()=>d.graph.charts[0]
const spaceFoot=()=>'<a href="#index" class="indexLink">Text index ↓</a>'
const creditLink=()=>'<a href="#about">Read the key ↓</a>'
const spaceRoute=(k,code)=>code?'#lean/'+k:'#research/'+k
function reverseRoute(k,isCode){
  if(!isCode)return 'map/'+k
  const entries=Object.entries(d.graph.concepts)
  const topic=entries.find(([,n])=>n.file===k)||entries.find(([,n])=>n.extras?.includes(k)||folded[k]?.members?.includes(n.file))
  return 'map/'+(topic?.[0]||focusNode||'dimension')
}
const mapBtn=(k,v)=>`<button class="jump" data-route="map/${e(k)}">${e(v)} →</button>`
function links(items){
 return `<div class="links">${items.map(([t,u])=>`<a href="${e(u)}" target="_blank" rel="noopener noreferrer">${e(t)} ↗</a>`).join('')}</div>`
}
const graph=get('viewer')
let detail=false
const folded=d.graph.files
const detailed={...folded,...d.graph.expanded}
for(const key of d.graph.labels.groups)delete detailed[key]
const maskText=f=>f.members
 ? f.members.length+' unnamed modules are folded into this group. Expand the groups to inspect their internal connections. The group is marked in progress if any member is still being developed.'
 : 'Only an anonymous position in the module graph is shown. Library names and source identifiers are withheld. These links are outside the verified public import count.'
function inventoryText(code,q){
 if(!code)return ui.graphDesc+' '+q.topics+' additional unnamed points are shown with '+q.connections+' undisclosed connections.'
 return q.internal+' published modules, '+q.external+' mathlib entries and '+q.direct+' direct imports. Arrows run from an imported module to the importing file. '+q.anonymous+' unlisted modules use opaque IDs, folded by default. Their links are counted separately.'
}
function inventoryStats(code,visible,edges,data,grouped){
 const n=[...visible].filter(k=>data[k].masked).length
 const m=edges.filter(x=>x[2]==='context').length
 const word=code?(grouped?'groups':'unnamed'):'unnamed'
 return (visible.size-n)+(code?' modules':' nodes')+' · '+(edges.length-m)+(code?' imports':' links')+(n?'  +  '+n+' '+word:'')
}
function changeGrouping(chosen){
 const n=d.graph.files[chosen]
 detail=!detail
 navigate('lean/'+(n.masked?(detail?n.members[0]:n.group):chosen))
}
// Direct links saved before these releases still resolve. Only published targets occur here.
const releasedTopics={"R29":"tracking","R25":"twin"}
const releasedFiles={
  "M154": "TrackingJoint",
  "M158": "TwinPlane",
  "M159": "TwinLimit",
  "M160": "TrackingControl",
  "M161": "TrackingInverse",
  "M162": "TwinMixed",
  "M163": "TrackingLower",
  "M164": "TrackingObservation",
  "M165": "TrackingTheorem",
  "M167": "TrackingTarget",
  "M168": "TrackingFlights",
  "M169": "TwinProfile",
  "M170": "TrackingGaps",
  "M171": "TwinCarrier",
  "M172": "TrackingWords",
  "M173": "TrackingDimension",
  "M174": "TrackingAlphabet",
  "M175": "TwinLocal",
  "G12": "TwinTheorem",
  "G13": "TrackingTheorem"
}
function render(){
  let [route,key]=location.hash.slice(1).split('/')
  let resolved
  if(route==='research'&&Object.hasOwn(releasedTopics,key))resolved=releasedTopics[key]
  if(route==='lean'&&Object.hasOwn(releasedFiles,key))resolved='ThreeBody.SitnikovSize.'+releasedFiles[key]
  if(resolved&&Object.hasOwn(route==='lean'?folded:d.graph.concepts,resolved)){
    key=resolved
    try{history.replaceState(null,'','#'+route+'/'+resolved)}catch{}
  }
  if(['about','index'].includes(route)&&mode)return
  disposeSpace()
  mode=route==='lean'?'lean':'map'
  if(mode==='lean'){
    if(d.graph.labels.groups.includes(key))detail=false
    if(d.graph.labels.modules.includes(key))detail=true
    d.graph.files=detail?detailed:folded
    d.graph.positions.code=detail?d.graph.detailed:d.graph.overview
    leanKey=Object.hasOwn(d.graph.files,key)?key:defaultLean
  }
  else focusNode=Object.hasOwn(d.graph.concepts,key)?key:'dimension'
  document.title=(mode==='lean'?'Lean dependencies':'Research map')+' · TROIKA'
  space(graph)
}
function navigate(route){
  const [name,key]=route.split('/')
  const destination=spaceRoute(key||'dimension',name==='lean')
  if(location.hash===destination)render()
  else location.hash=destination
}
graph.addEventListener('click',ev=>{
 const a=ev.target.closest('[data-route]')
 if(a)navigate(a.dataset.route)
})
function openIndex(){
 const list=get('index').querySelector('details')
 if(list)list.open=true
 get('index').scrollIntoView({block:'start'})
}
window.addEventListener('hashchange',()=>{
  if(location.hash==='#index'){openIndex();return}
  if(location.hash==='#about')return
  render()
  if(graph.getBoundingClientRect().top<0)graph.scrollIntoView({block:'start'})
})
get('index').addEventListener('click',ev=>{
 const a=ev.target.closest('a[href^="#"]')
 if(a&&location.hash===a.getAttribute('href'))graph.scrollIntoView()
})
render()
if(location.hash==='#index')requestAnimationFrame(openIndex)

// Static README previews use the same positions and directed edges as the viewer.
export function preview(graph,kind) {
  const code=kind==='lean'
  const entries=code?graph.files:graph.concepts
  const positions=code?graph.positions.code:graph.positions.topics
  const focus=code?'ThreeBody.SitnikovSize.Local':'dimension'
  const title=code?'Lean dependencies':'Research map'
  const edges=code?Object.entries(entries).flatMap(([b,f])=>f.deps.map(a=>[a,b,'proof'])):graph.charts[0].edges
  const out=[]
  const ids=Object.keys(entries)
  const count=code?graph.inventory.internal+' modules  ·  '+graph.inventory.direct+' imports':(ids.length-graph.inventory.topics)+' topics  ·  '+graph.inventory.topics+' unnamed points'
  const near=new Set([focus,...edges.filter(([a,b])=>a===focus||b===focus).flatMap(([a,b])=>[a,b])])
  const p=Object.fromEntries(ids.map(k=>{
    const [x,y,z]=positions[k],f=6.9/(6.9-z)
    return [k,[x*f,y*f,f]]
  }))
  const bounds=[0,1].map(i=>[Math.min(...ids.map(k=>p[k][i])),Math.max(...ids.map(k=>p[k][i]))])
  const [[xmin,xmax],[ymin,ymax]]=bounds
  const line=(x,y,s,size=23,weight=500,fill='#d3e2e8')=>`<text x="${x}" y="${y}" font-family="Segoe UI,Arial,sans-serif" font-size="${size}" font-weight="${weight}" fill="${fill}">${s}</text>`
  const colours={published:'#54dfbc',candidate:'#e4aeff',reference:'#c0d0e0',working:'#68b9ff',review:'#ffbd5b',internal:'#f5a296'}
  const round=x=>Number(x.toFixed(1))
  const node=(k,x,y,r)=>{
    const {state,owner}=entries[k],c=colours[state]
    const path=(d,fill='none')=>`<path d="${d}" stroke="${c}" stroke-width="${code?2:3}" fill="${fill}"/>`
    if(owner==='claude')return path(`M${x} ${y-r}l${r} ${r}-${r} ${r}-${r}-${r}Z`,c)
    if(owner==='lab')return path(`M${x-r} ${y-r}h${r*2}v${r*2}h-${r*2}Z`)
    if(owner==='open')return path(`M${x} ${y-r}l${r} ${2*r}h-${2*r}Z`)
    if(owner==='lib')return path(`M${x-r} ${y}l${r/2} -${r}h${r}l${r/2} ${r}-${r/2} ${r}h-${r}Z`)
    return `<circle cx="${x}" cy="${y}" r="${r}" fill="${c}"/>`
  }
  for(const k of ids){
    const [a,b,f]=p[k]
    p[k]=[round(51+728*(a-xmin)/(xmax-xmin)), round(118+240*(b-ymin)/(ymax-ymin)),Math.round((k===focus?13:near.has(k)?code?7:10:code?4.5:7)*f)]
  }
  out.push(`<svg xmlns="http://www.w3.org/2000/svg" width="840" height="434" viewBox="0 0 840 434" role="img" aria-labelledby="tit desc">
  <title id="tit">TROIKA · ${title}</title><desc id="desc">${count}. Select to open the interactive three-dimensional view.</desc>
  <defs><radialGradient id="bg" cy="50%" r="80%"><stop stop-color="#193e4d"/><stop offset="1" stop-color="#0b202e"/></radialGradient></defs>
  <rect x="1" y="1" width="838" height="432" rx="24" fill="url(#bg)"/>
  ${line(31,53,title,39,650,'#fff')}${line(32,87,count,23,450,'#bcd5df')}
  <circle cx="783" cy="51" r="26" fill="#284c59"/><path d="M772 62l22-22m-20 0h20v20" fill="none" stroke="#dcfff4" stroke-width="3.5" stroke-linecap="round"/>`)
  const close=([a,b])=>a===focus||b===focus
  for(const edge of edges.sort((a,b)=>+close(a)-+close(b))){
    const [a,b,t]=edge,hot=close(edge)
    const [x,y,r]=p[a],[u,v,s]=p[b]
    const len=Math.hypot(u-x,v-y)
    if(len<r+s+6)continue
    const ux=(u-x)/len,uy=(v-y)/len,h=hot?10:code?4:7
    const ex=round(u-ux*(s+2)),ey=round(v-uy*(s+2))
    const col=hot?(a===focus?'#98e2fb':'#ffedcd'):'#93b7c8'
    const dash=t==='proof'?'':t==='context'?'stroke-dasharray="8 5 2 5"':t==='idea'?'stroke-dasharray="2 7"':'stroke-dasharray="9 7"'
    out.push(`<g opacity="${hot?1:code?.32:.69}"><path d="M${round(x+ux*r)} ${round(y+uy*r)}L${ex} ${ey}" stroke="${col}" stroke-width="${hot?3.8:code?1.4:2.6}" ${dash}/><path d="M${ex} ${ey}l${round(-h*ux+.46*h*uy)} ${round(-h*uy-.46*h*ux)}l${round(-.92*h*uy)} ${round(.92*h*ux)}Z" fill="${col}"/></g>`)
  }
  for(const k of ids.filter(k=>k!==focus).concat(focus)){
    const [x,y,r]=p[k]
    if(k===focus)out.push(`<circle cx="${x}" cy="${y}" r="${r+6}" fill="#082132" stroke="white" stroke-width="3"/>`)
    out.push(node(k,x,y,r))
  }
  out.push(`<path d="M31 382H809" stroke="#3b5967"/>${line(31,416,'◆  Claude     ●  GPT'.replace('     ','&#160;&#160;&#160;&#160;'),23,500,'#e1f4ef')}
   <rect x="414" y="400" width="15" height="15" rx="3" fill="${colours.published}"/>${line(440,416,'Published')}
   <rect x="610" y="400" width="15" height="15" rx="3" fill="${colours.internal}"/>${line(636,416,'Unreleased')}</svg>`)
  return out.join('\n')+'\n'
}

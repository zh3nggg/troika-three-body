// An interactive 3D graph. The camera, layout, adjacency and filters are separate.
// The host supplies labels, navigation and links. The renderer makes no requests.
let disposeSpace=()=>{}
let savedSpace=null
const spatialModes=['map','lean']
const stateKeys=['published','review','working','candidate','reference','internal']
const ink=['#58e2bb','#ffbd5b','#68b9ff','#ebafff','#b7c8d6','#f5a296']
const mark={claude:'◆',gpt:'●',lab:'□',lib:'⬡',open:'△'}
const statusLabel=st=>ui.status[stateKeys.indexOf(st)]
const colour=st=>ink[stateKeys.indexOf(st)]
const stateBadge=st=>`<span class="statePill ${st}">${e(statusLabel(st))}</span>`
const identity=k=>`<span class="provenance"><i aria-hidden="true">${mark[k]}</i> ${e(who[k])}</span>`
function space(c,remember=false){
 const isCode=mode==='lean'
 const {charts,concepts,files,positions}=d.graph
 const initial=charts.find(g=>g.id===mapKey)||charts[0]
 const data=isCode?files:concepts
 const layout=isCode?positions.code:positions.topics
 const label=k=>isCode?data[k].symbol:data[k].label
 const all=Object.keys(layout)
 const inv=d.graph.inventory
 const hasMasks=!!inv, grouped=!!inv&&!!data[d.graph.labels.groups[0]]
 const nonPublic=k=>data[k]?.masked
 let masks=true
 const arcs=isCode?all.flatMap(b=>data[b].deps.map(a=>[a,b,nonPublic(b)?'context':'proof',nonPublic(b)?ui.context:ui.direct])):charts.flatMap(v=>v.edges)
 let chosen=isCode?(Object.hasOwn(data,leanKey)?leanKey:defaultLean):(Object.hasOwn(data,focusNode)?focusNode:initial.focus)
 const history=[],touches=new Map()
 const graph=Object.fromEntries(all.map(k=>[k,new Set()]))
 for(const [a,b] of arcs){graph[a].add(b);graph[b].add(a)}
 const pointName=k=>isCode?k:label(k)
 const camera={yaw:0,pitch:0,magnify:1,tx:0,ty:0,centre:[0,0,0]}
 const pos=structuredClone(layout)
 const present=stateKeys.filter(s=>all.some(k=>data[k].state===s))
 const visible=new Set(present)
 let scope=0,labels=1,showState=false,hovered='',prev=null,boxes=[],hits=[],frame=0,alive=true,allKinds=new Set(['proof','method','idea','context'])
 if(remember&&savedSpace&&savedSpace.kind===mode){
   if(data[savedSpace.anchor])chosen=savedSpace.anchor
   Object.assign(camera,savedSpace.camera);scope=savedSpace.scope
   labels=savedSpace.labels;showState=savedSpace.showState
   for(const k in savedSpace.pos)if(pos[k])pos[k]=savedSpace.pos[k]
 }
 let width=0,height=0,ratio=1,startPinch=0
 const extButton=(t,v,attr='')=>`<button type="button" data-cmd="${v}" ${attr}>${t}</button>`
 const called=Object.values(files).filter(f=>f.owner!=='lib').length
 const autocomplete=all.slice().sort((a,b)=>pointName(a).localeCompare(pointName(b))).map(k=>`<option value="${e(pointName(k))}"></option>`).join('')
 const keyStates=isCode?present:stateKeys.filter((s,i)=>i<4||present.includes(s))
 const colourKey=keyStates.map(st=>{
   const n=all.filter(k=>data[k].state===st).length
   return `<button data-state="${st}" ${n?'':'disabled'} aria-pressed="${n>0}" style="--state:${colour(st)}">${e(statusLabel(st))} <small>${n}</small></button>`
 }).join('')
 const byline=Object.keys(mark).filter(t=>all.some(k=>data[k].owner===t)).map(k=>identity(k)).join('')
 const modes3=['all','one','two','up','down'].slice(0,isCode?5:3)
 const maskControls=hasMasks&&(isCode?inv.anonymous:inv.topics)?extButton(ui.masked,'masked','aria-pressed="true"')+(isCode?extButton(grouped?ui.expandUnits:ui.groupUnits,'grouping'):''):''
 const modeButtons=modes3.map((key,i)=>extButton(ui.group[i],key,`aria-pressed="${i===scope}" title="${e(ui.paths[i])}"`)).join('')
 const area=`<section class="cosmos" id="cosmos">
 <div class="spacebar"><div class="switcher"><button aria-pressed="${!isCode}" data-route="map/main">${ui.research}</button><button aria-pressed="${isCode}" data-route="lean/${e(isCode?chosen:concepts[chosen].file||defaultLean)}">${ui.imports}</button></div>
 <div class="locate"><input id="findNode" list="nodeNames" placeholder="${e(ui.lookup[+isCode])}" aria-label="${ui.locate}" autocomplete="off"><datalist id="nodeNames">${autocomplete}</datalist>${extButton(ui.locate,'find')}</div>
 ${extButton(ui.open,'expand',`aria-pressed="false" title="${e(ui.exitHint)}"`)}</div>
 <div class="spacegrid">
 <div class="sky"><div class="tools3"><div class="stats3" aria-live="polite"></div><div class="cluster">${modeButtons}</div></div>
 <div class="orbit"><canvas id="universe" tabindex="0" role="application" aria-label="${ui.keys}"></canvas>
 <div class="spaceops">${extButton('＋','inc',`aria-label="${ui.plus}" title="${ui.plus}"`)}${extButton('−','dec',`aria-label="${ui.minus}" title="${ui.minus}"`)}${extButton('◎','centre',`aria-label="${ui.centre}" title="${ui.centre}"`)}${extButton('↶','reset',`aria-label="${ui.reset}" title="${ui.reset}"`)}</div>
 <output class="readout" hidden></output></div>
 <div class="spacekey">
 <div class="colourKey" role="group" aria-label="${ui.legendTitle}" title="${ui.legendTitle}"><span class="keytitle">${ui.statusKey}</span>${colourKey}</div>
 <div class="shapeKey"><span class="keytitle">${ui.authorKey}</span>${byline}<span class="sep3"></span>
 ${(isCode?(hasMasks&&inv.anonymous?['proof','context']:['proof']):(hasMasks?['proof','method','idea','context']:['proof','method','idea'])).map(k=>`<button class="edge3 ${k}" data-kind="${k}" aria-pressed="true">${isCode&&k==='proof'?ui.imported:kinds[k]}</button>`).join('')}</div>
 </div></div>
 <section class="inspector" id="inspect" aria-label="${ui.inView}"></section>
 </div>
 <div class="help3"><span>${ui.help}</span>${maskControls}${extButton(ui.tagToggle,'states',`aria-pressed="${showState}"`)}${extButton(ui.captions[labels],'labels')}${extButton(ui.reset,'reset')}${spaceFoot(initial)}</div>
 <div class="explain3">${hasMasks?inventoryText(isCode,inv):(isCode?ui.codeCount+called+ui.codeDesc.replace('{n}',all.length-called):ui.graphDesc)} ${ui.pin} ${ui.credits} ${creditLink()}</div>
 </section>`
 c.innerHTML=area
 const host=get("cosmos"),canvas=get("universe"),ctx=canvas.getContext('2d')
 const inspector=get('inspect'),status=host.querySelector('.stats3'),input=get('findNode')
 const readout=host.querySelector('.readout')
 const enabled=k=>visible.has(data[k].state)&&(masks||!nonPublic(k))
 const passes=([a,b,t])=>enabled(a)&&enabled(b)&&allKinds.has(t)
 const incident=k=>arcs.filter(q=>(q[0]===k||q[1]===k)&&passes(q))
 function describe(){
   const f=data[chosen],related=incident(chosen)
   const jump=(k,ref,explain,url)=>`<div class="relation"><button data-entry="${e(k)}" class="adjacent"><strong><i class="glyph" style="color:${colour(data[k].state)}" aria-hidden="true">${mark[data[k].owner]}</i><span>${e(pointName(k))}</span></strong><span>${stateBadge(data[k].state)} ${identity(data[k].owner)} ${!isCode?`<b class="kindName">${e(kinds[ref])}</b>`:''}</span><span>${e(explain)}</span></button>${url?links([[ui.edgeSource,url]]):''}</div>`
   const rel=(inward,title)=>{
     const vals=related.filter(([a,b])=>(inward?b:a)===chosen)
     if(!vals.length)return ''
     return `<div class="around"><h4>${title}<span>${vals.length}</span></h4>`+vals.map(([a,b,t,msg,url])=>jump(inward?a:b,t,isCode?'':msg,url)).join('')+'</div>'
   }
   const other=isCode?Object.entries(concepts).filter(([,n])=>n.file===chosen||n.extras?.includes(chosen)||f.members?.includes(n.file)).map(([z])=>mapBtn(z,concepts[z].label)).join(""):''
   const doc=f.masked?[]:isCode?[[f.owner==='lib'?ui.mathSource:ui.source,f.path]]:f.links.length?f.links:f.file?[[ui.fallback,files[f.file].path]]:[]
   const text=isCode&&f.masked?maskText(f):isCode?f.owner==='lib'?ui.mathNote:f.defs.slice(0,7).join(' · ')||ui.empty:f.note
   const info=isCode?f.scope:f.tag
   const goBack=history.length?extButton(ui.back,'back'):''
   inspector.innerHTML=`<div class="row">${stateBadge(f.state)}${identity(f.owner)}${goBack}</div>
   <h2 tabindex="-1">${e(pointName(chosen))}</h2><div class="fidelity">${e(info)}</div><p>${e(text)}</p><div class="act">${f.item?`<button class="solid" data-select="${f.item}">${ui.whole} →</button>`:''}${!isCode&&f.file?`<button class="jump" data-route="lean/${e(f.file)}">${ui.trace}</button>`:''}${other}${isCode&&f.masked?extButton(grouped?ui.expandUnits:ui.groupUnits,'grouping','class="jump"'):''}</div>
   ${links(doc)}${rel(true,isCode&&!f.masked?ui.codeIn:ui.thingsIn)}${rel(false,isCode&&!f.masked?ui.codeOut:ui.thingsOut)}`
   inspector.scrollTop=0
   host.querySelectorAll('.cluster button').forEach((el,i)=>el.setAttribute('aria-pressed',String(i===scope)))
   host.querySelectorAll('[data-state]').forEach(el=>el.setAttribute('aria-pressed',String(visible.has(el.dataset.state))))
   host.querySelector('.switcher button:nth-child(2)').dataset.route="lean/"+(isCode?chosen:f.file||defaultLean)
   host.querySelector('.switcher button:first-child').dataset.route=reverseRoute(chosen,isCode)
 }
 function matrix(){
   const co=Math.cos(camera.yaw),so=Math.sin(camera.yaw),cp=Math.cos(camera.pitch),sp=Math.sin(camera.pitch)
   return [[co,0,so],[so*sp,cp,-sp*co],[-so*cp,sp,co*cp]]
 }
 function project(v,m){
   const [x,y,z]=v.map((q,j)=>q-camera.centre[j])
   const [a,b,c]=m.map(([h,i,j])=>h*x+i*y+j*z)
   const depth=6.9/Math.max(2.1,6.9-c),s=Math.min(width/3.65,height/2.5)*depth*camera.magnify
   return {x:width/2+camera.tx+a*s,y:height/2+camera.ty+b*s,z:c,s,depth}
 }
 function available(){
   if(scope===0)return new Set(all.filter(enabled))
   let set=new Set([chosen])
   const steps=scope<3?scope:all.length
   for(let j=0;j<steps;j++){
     let next=new Set(set)
     for(const [a,b,t] of arcs)if(passes([a,b,t])){
       if(scope!==3&&set.has(a))next.add(b)
       if(scope!==4&&set.has(b))next.add(a)
     }
     if(set.size===next.size)break
     set=next
   }
   return set
 }
 function paint(){
   if(!alive||!width||!height)return
   const m=matrix(),vis=available()
   const focus=hovered||chosen,near=new Set(incident(focus).flatMap(([a,b])=>[a,b]))
   const coords=Object.fromEntries([...vis].map(k=>{
     const q=project(pos[k],m)
     const rad=(isCode?3.2:width<580?4.7:5.7)+Math.min(3,Math.log2(graph[k].size+1)*.92)
     return [k,{...q,k,hot:k===focus,near:near.has(k),r:(k===focus||k===chosen?rad+3:rad)*Math.max(.75,Math.min(1.38,q.depth))}]
   }))
   hits=Object.values(coords).sort((a,b)=>a.z-b.z)
   const shown=arcs.filter(([a,b,t])=>vis.has(a)&&vis.has(b)&&allKinds.has(t))
   const counts=hasMasks?inventoryStats(isCode,vis,shown,data,grouped):vis.size+(isCode?ui.units:ui.nodes)+'  ·  '+shown.length+ui.edges
   if(status.textContent!==counts)status.textContent=counts
   readout.hidden=!hovered
   if(hovered){
     readout.textContent=pointName(hovered)+'   ·   '+statusLabel(data[hovered].state)+'   ·   '+who[data[hovered].owner]
     readout.style.borderLeftColor=colour(data[hovered].state)
   }
   ctx.setTransform(ratio,0,0,ratio,0,0)
   ctx.clearRect(0,0,width,height)
   function arrow(x,y,dx,dy,size,color){
     const n=Math.hypot(dx,dy)||1,ux=dx*size/n,uy=dy*size/n
     ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(x-ux+uy*.46,y-uy-ux*.46);ctx.lineTo(x-ux-uy*.46,y-uy+ux*.46);ctx.closePath();ctx.fillStyle=color;ctx.fill()
   }
   const layer=([a,b])=>a===focus||b===focus?1:0
   for(const edge of shown.sort((a,b)=>layer(a)-layer(b))){
     const [a,b,t]=edge,p=coords[a],q=coords[b],highlight=layer(edge)
     const dx=q.x-p.x,dy=q.y-p.y,l=Math.hypot(dx,dy)||1
     if(l<p.r+q.r+6)continue
     const bend=Math.min(18,l*.06),cx=(p.x+q.x)/2-dy/l*bend,cy=(p.y+q.y)/2+dx/l*bend
     const da=Math.hypot(cx-p.x,cy-p.y),db=Math.hypot(cx-q.x,cy-q.y)
     const x1=p.x+(p.r+2)*(cx-p.x)/da,y1=p.y+(p.r+2)*(cy-p.y)/da
     const x2=q.x+(q.r+3)*(cx-q.x)/db,y2=q.y+(q.r+3)*(cy-q.y)/db
     const shade=highlight?(a===focus?'#93e7fb':'#fff3cf'):(t==='context'?'#c3a9d8':t==='idea'?'#9caed0':'#97bbca')
     ctx.globalAlpha=highlight?.96:Math.min(.7,(isCode?.28:weak(.5))*(p.depth+q.depth)/2)
     ctx.lineWidth=highlight?2.45:isCode?.85:1.55;ctx.strokeStyle=shade
     ctx.setLineDash(t==='proof'?[]:t==='method'?[7,5]:t==='context'?[7,4,1.4,4]:[1.4,5]);ctx.lineCap='round'
     ctx.beginPath();ctx.moveTo(x1,y1);ctx.quadraticCurveTo(cx,cy,x2,y2);ctx.stroke();ctx.setLineDash([])
     const head=Math.min((l-p.r-q.r)*.35,highlight?10:isCode?5:7)
     arrow(x2,y2,x2-cx,y2-cy,head,shade)

   }
   function weak(a){return hovered?a*.49:a}
   for(const p of hits){
     const {x,y,k,r}=p,owner=data[k].owner,color=colour(data[k].state)
     if(x<-20||y<-20||x>width+20||y>height+20)continue
     ctx.globalAlpha=p.hot||p.near||k===chosen?1:Math.max(.42,Math.min(1,weak(.84)*p.depth))
     if(p.hot||k===chosen||p.near){
       ctx.fillStyle=color+'23';ctx.beginPath();ctx.arc(x,y,r+(p.hot||k===chosen?9:5),0,Math.PI*2);ctx.fill()
     }
     if(k===chosen||p.hot){ctx.strokeStyle='#fcfffc';ctx.lineWidth=1.6;ctx.beginPath();ctx.arc(x,y,r+4.4,0,Math.PI*2);ctx.stroke()}
     const grad=ctx.createRadialGradient(x-.32*r,y-.38*r,r*.12,x,y,r*1.1)
     grad.addColorStop(0,'#fbfff4');grad.addColorStop(.38,color);grad.addColorStop(1,color+'99')
     ctx.fillStyle=grad;ctx.strokeStyle=color;ctx.lineWidth=1.3;ctx.beginPath()
     if(owner==='claude'){ctx.moveTo(x,y-r*1.18);ctx.lineTo(x+r*1.08,y);ctx.lineTo(x,y+r*1.18);ctx.lineTo(x-r*1.08,y);ctx.closePath()}
     else if(owner==='lab')ctx.rect(x-r*.86,y-r*.86,r*1.72,r*1.72)
     else if(owner==='lib'||owner==='open'){
       const sides=owner==='lib'?6:3,rr=owner==='open'?r*1.29:r*1.04
       for(let j=0;j<sides;j++){
         const a=j*Math.PI*2/sides-Math.PI/2
         ctx[j?'lineTo':'moveTo'](x+rr*Math.cos(a),y+rr*Math.sin(a))
       }
       ctx.closePath()
     }else ctx.arc(x,y,r,0,Math.PI*2)
     if(owner!=='lab'&&owner!=='lib'&&owner!=='open')ctx.fill()
     else{ctx.fillStyle=color+'2f';ctx.fill();ctx.lineWidth=owner==='open'?2.4:1.75}
     ctx.stroke()
   }
   ctx.globalAlpha=1
   // Place readable labels in camera space. A hidden label is restored on hover or selection.
   boxes=[]
   const priority=p=>p.hot?6000:p.k===chosen?5000:p.near?2500:(data[p.k].item?800:0)+graph[p.k].size*10+p.z
   const candidates=hits.slice().sort((a,b)=>priority(b)-priority(a))
   for(const p of candidates){
     const {x,y,k,r}=p,important=p.hot||k===chosen||p.near
     if(x<0||y<0||x>width||y>height)continue
     if(!important&&labels===0)continue
     if(!important&&labels===1&&nonPublic(k)&&isCode&&!showState&&vis.size>18)continue
     if(!important&&labels===1&&isCode&&graph[k].size<4&&vis.size>38)continue
     const size=important?(width<570?12.5:14):width<580?11:isCode?11.8:13
     ctx.font=(important?'600 ':'500 ')+size+'px "Segoe UI","Microsoft YaHei UI",sans-serif'
     const caption=label(k)+(showState?' · '+statusLabel(data[k].state):''),w=Math.ceil(ctx.measureText(caption).width)+10,h=size+9,gap=r+(k===chosen||p.hot?9:5)
     const placements=[[x-w/2,y-gap-h],[x+gap,y-h/2],[x-w/2,y+gap],[x-gap-w,y-h/2],[x-gap-w+4,y-gap-h+2],[x+gap-4,y-gap-h+2]]
     let pick=null,best=Infinity
     for(const [u,v] of placements){
       if(u<3||v<4||u+w>width-3||v+h>height-2)continue
       if(u+w>width-(width<585?36:50)&&v<height/2+74&&v+h>height/2-74)continue
       if(u+w>width-80&&v+h>height-82&&width>520)continue
       const overlap=(x1,y1,x2,y2)=>x1<u+w+2&&u<x2+2&&y1<v+h+2&&v<y2+2
       let penalty=0
       for(const b of boxes)if(overlap(b.x,b.y,b.x+b.w,b.y+b.h))penalty+=140
       for(const other of hits)if(other.k!==k&&overlap(other.x-other.r,other.y-other.r,other.x+other.r,other.y+other.r))penalty+=80
       for(const [a,b] of shown){
          const q=coords[a],z=coords[b],vx=z.x-q.x,vy=z.y-q.y,l2=vx*vx+vy*vy||1
          const t=Math.max(0,Math.min(1,((u+w/2-q.x)*vx+(v+h/2-q.y)*vy)/l2))
          if(overlap(q.x+t*vx-1,q.y+t*vy-1,q.x+t*vx+1,q.y+t*vy+1))penalty+=a===focus||b===focus?9:2
       }
       if(penalty<best){best=penalty;pick={x:u,y:v,w,h,k}}
       if(!penalty)break
     }
     if(!pick&&(p.hot||k===chosen)&&w<=width-14){
       pick={x:Math.min(width-w-7,Math.max(7,x-w/2)),y:Math.min(height-h-6,Math.max(6,y<height/2?y+gap:y-gap-h)),w,h,k}
     }
     if(!pick||best>=80&&!p.hot&&k!==chosen)continue
     const {x:u,y:v}=pick
     boxes.push(pick)
     ctx.globalAlpha=important?1:weak(.96)
     ctx.fillStyle=p.hot||k===chosen?'#f0fcf8':'#102636ee'
     ctx.beginPath();ctx.roundRect(u,v,w,h,4);ctx.fill()
     ctx.fillStyle=p.hot||k===chosen?'#102b32':important?'#ffffff':'#e0e9ed'
     ctx.textBaseline='middle';ctx.fillText(caption,u+5,v+h/2+.5)
   }
   ctx.globalAlpha=1
   if(width>520){
     const x=width-41,y=height-40
     ctx.font='10px "Segoe UI"';ctx.textBaseline='middle'
     for(let j=0;j<3;j++){
       const col=['#89adca','#86d1bc','#deac83'][j],a=m[0][j],b=m[1][j]
       ctx.strokeStyle=ctx.fillStyle=col;ctx.lineWidth=1.2;ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(x+a*20,y+b*20);ctx.stroke()
       if(Math.hypot(a,b)>.36)ctx.fillText(['x','y','z'][j],x+a*26-2,y+b*26)
       else {ctx.beginPath();ctx.arc(x+a*20,y+b*20,2.7,0,Math.PI*2);ctx.fill()}
     }
   }
 }

 function redraw(){
   if(alive&&!frame)frame=requestAnimationFrame(()=>{frame=0;paint()})
 }
 function size(){
   width=canvas.clientWidth;height=canvas.clientHeight
   ratio=Math.min(2,window.devicePixelRatio||1)
   if(canvas.width!==Math.round(width*ratio)||canvas.height!==Math.round(height*ratio)){
     canvas.width=Math.round(width*ratio);canvas.height=Math.round(height*ratio)
   }
   redraw()
 }
 const observer=new ResizeObserver(()=>{const old=width;size();if(old&&Math.abs(width-old)>30)fit(false)})
 observer.observe(canvas)
 function fit(local=false){
   const list=Array.from(available())
   if(!list.length)return
   const c0=local?pos[chosen]:[0,1,2].map(j=>list.reduce((s,k)=>s+pos[k][j],0)/list.length)
   const m=matrix()
   Object.assign(camera,{centre:c0.slice(),tx:0,ty:0,magnify:1})
   const qs=list.map(k=>project(pos[k],m))
   const xs=qs.map(q=>q.x-width/2),ys=qs.map(q=>q.y-height/2)
   const midX=(Math.min(...xs)+Math.max(...xs))/2,midY=(Math.min(...ys)+Math.max(...ys))/2
   const xx=Math.max(.5,(Math.max(...xs)-Math.min(...xs))/2),yy=Math.max(.5,(Math.max(...ys)-Math.min(...ys))/2)
   camera.magnify=Math.max(.15,Math.min(7,(width*.5-Math.min(width*.13,66))/xx,(height*.5-39)/yy))
   camera.tx=-midX*camera.magnify;camera.ty=-midY*camera.magnify
   redraw()
 }
 function centre(){
   camera.centre=pos[chosen].slice()
   camera.tx=camera.ty=0
   redraw()
 }
 function choose(k,entry=true,move=false){
   if(!Object.hasOwn(data,k))return
   if(entry&&k!==chosen)history.push(chosen)
   chosen=k;hovered=''
   visible.add(data[k].state)
   if(nonPublic(k)&&!masks){masks=true;host.querySelector('[data-cmd=masked]')?.setAttribute('aria-pressed','true')}
   if(isCode)leanKey=chosen;else {focusNode=chosen;mapKey=locate(chosen)?.id||'main'}
   const route=spaceRoute(k,isCode,mapKey)
   try{window.history.replaceState(null,'',route)}catch{}
   if(scope)fit(false)
   else if(move){
     const q=project(pos[k],matrix())
     if(q.x<60||q.y<36||q.x>width-60||q.y>height-36)centre()
   }
   describe();redraw()
 }
 function zoom(mult,px=width/2,py=height/2){
   const s=camera.magnify,v=Math.max(.16,Math.min(24,s*mult))
   camera.tx=(camera.tx+width/2-px)*v/s+px-width/2
   camera.ty=(camera.ty+height/2-py)*v/s+py-height/2
   camera.magnify=v;redraw()
 }
 function position(ev){
   const b=canvas.getBoundingClientRect()
   return {x:ev.clientX-b.left,y:ev.clientY-b.top}
 }
 function hit(p){
   for(const a of hits.slice().reverse())if(Math.hypot(p.x-a.x,p.y-a.y)<a.r+5)return a.k
   for(const a of boxes)if(p.x>=a.x&&p.x<=a.x+a.w&&p.y>=a.y&&p.y<=a.y+a.h)return a.k
   return ''
 }
 function pinchDistance(){
   const [a,b]=Array.from(touches.values())
   return a&&b?Math.max(1,Math.hypot(a.x-b.x,a.y-b.y)):0
 }
 function rotate(x,y){camera.yaw+=x;camera.pitch+=y;redraw()}
 canvas.addEventListener('pointerdown',ev=>{
   if(ev.button!==0&&ev.button!==1&&ev.button!==2)return
   const p=position(ev)
   canvas.focus({preventScroll:true});canvas.setPointerCapture(ev.pointerId)
   touches.set(ev.pointerId,p)
   if(touches.size>=2){startPinch=pinchDistance();prev=null;return}
   prev={...p,key:hit(p),pan:ev.shiftKey||ev.button!==0,slip:0}
   canvas.style.cursor='grabbing'
 })
 canvas.addEventListener('pointermove',ev=>{
   const p=position(ev)
   if(touches.has(ev.pointerId))touches.set(ev.pointerId,p)
   if(touches.size>1){
     const n=pinchDistance()
     if(startPinch>0)zoom(n/startPinch)
     startPinch=n;return
   }
   if(!prev){
     if(touches.size)return
     const z=hit(p)
     if(z!==hovered){hovered=z;canvas.style.cursor=z?'pointer':'grab';redraw()}
     return
   }
   const dx=p.x-prev.x,dy=p.y-prev.y
   prev.x=p.x;prev.y=p.y;prev.slip+=Math.hypot(dx,dy)
   if(prev.slip<4)return
   if(prev.pan){camera.tx+=dx;camera.ty+=dy}
   else if(prev.key){
     const m=matrix(),v=pos[prev.key],s=project(v,m).s
     for(let i=0;i<3;i++)v[i]+=(dx*m[0][i]+dy*m[1][i])/s
   }else{hovered='';rotate(dx*.008,-dy*.008)}
   redraw()
 })
 function up(ev){
   touches.delete(ev.pointerId)
   if(ev.type==='pointerup'&&prev&&prev.slip<4&&prev.key)choose(prev.key)
   prev=null;canvas.style.cursor='grab'
   if(canvas.hasPointerCapture(ev.pointerId))canvas.releasePointerCapture(ev.pointerId)
 }
 canvas.addEventListener('pointerup',up)
 canvas.addEventListener('pointercancel',up)
 canvas.addEventListener('pointerleave',()=>{if(!prev){hovered='';redraw()}})
 canvas.addEventListener('contextmenu',ev=>ev.preventDefault())
 canvas.addEventListener('wheel',ev=>{ev.preventDefault();const p=position(ev);zoom(Math.exp(Math.max(-.35,Math.min(.35,-ev.deltaY*.0018))),p.x,p.y)},{passive:false})
 const controls=()=>{
   const q=input.value.trim().toLowerCase()
   if(!q)return
   const k=all.find(k=>pointName(k).toLowerCase()===q)||all.find(k=>[k,pointName(k),...(data[k].defs||[])].some(a=>a.toLowerCase().includes(q)))||all.find(k=>[who[data[k].owner],data[k].note||''].join(' ').toLowerCase().includes(q))
   if(!k){status.textContent=ui.none;return}
   input.value=pointName(k);choose(k,true,true)
 }
 input.addEventListener('keydown',ev=>{if(ev.key==='Enter')controls()})
 input.onchange=()=>{if(all.some(k=>pointName(k)===input.value))controls()}
 function reset(){
   Object.assign(camera,{yaw:0,pitch:0,magnify:1,tx:0,ty:0,centre:[0,0,0]})
   Object.assign(pos,structuredClone(layout));scope=0;hovered='';input.value=''
   allKinds=new Set(['proof','method','idea','context'])
   present.forEach(g=>visible.add(g))
   masks=true
   host.querySelector('[data-cmd=masked]')?.setAttribute('aria-pressed','true')
   showState=false;labels=1
   host.querySelector('[data-cmd=states]').setAttribute('aria-pressed','false')
   host.querySelector('[data-cmd=labels]').textContent=ui.captions[1]
   host.querySelectorAll('[data-kind]').forEach(x=>x.setAttribute('aria-pressed','true'))
   fit();describe()
 }
 function expand(toggle){
   host.classList.toggle('enlarged',toggle)
   document.body.classList.toggle('immersion',toggle)
   const b=host.querySelector('[data-cmd=expand]')
   b.setAttribute('aria-pressed',String(toggle))
   b.textContent=toggle?ui.exit:ui.open;size();fit(false)
 }
 host.addEventListener('click',ev=>{
   const btn=ev.target.closest('button')
   if(!btn)return
   const {cmd,entry,kind,state}=btn.dataset
   if(cmd==='grouping')return changeGrouping(chosen)
   if(cmd==='masked'){
     masks=!masks
     btn.setAttribute('aria-pressed',String(masks))
     if(!all.some(enabled))visible.add('published')
     if(!enabled(chosen))choose(all.find(enabled))
     hovered='';fit();describe();return
   }
   if(state){
     if(!masks&&!all.some(k=>!nonPublic(k)&&data[k].state===state)){
       masks=true;host.querySelector('[data-cmd=masked]').setAttribute('aria-pressed','true')
     }
     if(visible.has(state)){
       if(visible.size===1||!all.some(k=>enabled(k)&&data[k].state!==state)){status.textContent=ui.allHidden;return}
       visible.delete(state)
     }else visible.add(state)
     hovered=''
     if(!enabled(chosen))choose(all.find(enabled))
     fit(false);describe();return
   }
   if(cmd==='states'){showState=!showState;btn.setAttribute('aria-pressed',String(showState));redraw();return}
   if(entry)return choose(entry,true,true)
   if(kind){
     if(allKinds.has(kind))allKinds.delete(kind);else allKinds.add(kind)
     btn.setAttribute('aria-pressed',String(allKinds.has(kind)));describe();if(scope)fit(false);redraw();return
   }
   if(cmd==='reset')return reset()
   if(cmd==='back'&&history.length)return choose(history.pop(),false,true)
   if(cmd==='expand')return expand(!host.classList.contains('enlarged'))
   if(cmd==='inc'||cmd==='dec')return zoom(cmd==='inc'?1.35:1/1.35)
   if(cmd==='centre')return centre()
   if(cmd==='find')return controls()
   if(cmd==='labels'){labels=(labels+1)%3;btn.textContent=ui.captions[labels];redraw()}
   if(modes3.includes(cmd)){
     scope=modes3.indexOf(cmd)
     fit(false);describe()
   }
 })
 const esc=ev=>{if(ev.key==='Escape'&&host.classList.contains('enlarged'))expand(false)}
 document.addEventListener('keydown',esc)
 canvas.addEventListener('keydown',ev=>{
   const actions={ArrowUp:()=>rotate(0,.15),ArrowDown:()=>rotate(0,-.15),ArrowLeft:()=>rotate(-.15,0),ArrowRight:()=>rotate(.15,0),'+':()=>zoom(1.25),'=':()=>zoom(1.25),'-':()=>zoom(.8),'r':reset,'R':reset,'f':centre,'F':centre}
   if(Object.hasOwn(actions,ev.key)){ev.preventDefault();actions[ev.key]()}
 })
 function cleanup(){
   alive=false;observer.disconnect();cancelAnimationFrame(frame)
   document.removeEventListener('keydown',esc);document.body.classList.remove('immersion')
   savedSpace={kind:isCode?'lean':'map',anchor:chosen,pos,scope,labels,showState,camera:{...camera}}
 }
 disposeSpace=cleanup
 size()
 if(!remember||!savedSpace||savedSpace.kind!==mode)fit(false)
 describe();redraw()
}

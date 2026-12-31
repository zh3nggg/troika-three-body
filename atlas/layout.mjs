// Deterministic three-dimensional spring layout, independent of subject labels,
// authorship, date, verification grade and the order of the explainer panels.
function layout(ids,connections){
 let seed=1273719
 const rand=()=>((seed=Math.imul(seed,1664525)+1013904223>>>0)/4294967296)
 const n=ids.length,code=n>90
 const particles=ids.map(k=>({k,x:rand()*8-4,y:rand()*8-4,z:rand()*8-4,vx:0,vy:0,vz:0}))
 const at=Object.fromEntries(particles.map(p=>[p.k,p]))
 const edges=connections.map(([a,b])=>[at[a],at[b]])
 function adjust(p,q,r,mode){
   const x=p.x-q.x,y=p.y-q.y,z=p.z-q.z
   const d2=x*x+y*y+z*z+.012,d=Math.sqrt(d2)
   const f=mode?-r*(d-1.42)/d:r/(d*d2)
   p.vx+=x*f;p.vy+=y*f;p.vz+=z*f
   q.vx-=x*f;q.vy-=y*f;q.vz-=z*f
 }
 const steps=code?270:490
 for(let t=0;t<steps;t++){
   const h=.18*(1-.98*t/steps)
   for(let i=0;i<n;i++)for(let j=0;j<i;j++)adjust(particles[i],particles[j],.7,false)
   for(const [a,b] of edges)adjust(a,b,.77,true)
   for(const p of particles){
     const f=.032
     p.vx=(p.vx-p.x*f)*.68;p.vy=(p.vy-p.y*f)*.68;p.vz=(p.vz-p.z*f)*.68
     const m=h/Math.max(1,Math.hypot(p.vx,p.vy,p.vz))
     p.x+=p.vx*m;p.y+=p.vy*m;p.z+=p.vz*m
   }
 }
 // Pick an initial camera angle by minimizing projected collisions. All rotations
 // are rigid. No left-to-right ranking or artificial graph edges are introduced.
 let best=Infinity,chosen
 for(let t=0;t<(code?90:1350);t++){
   const u=rand()*6.28,v=rand()*6.28,w=rand()*6.28
   const co=Math.cos(u),so=Math.sin(u),cp=Math.cos(v),sp=Math.sin(v),ct=Math.cos(w),st=Math.sin(w)
   const p=particles.map(({x,y,z})=>{
     const x1=co*x+so*z,z1=-so*x+co*z,y2=cp*y-sp*z1,z2=sp*y+cp*z1
     return [ct*x1+st*y2,-st*x1+ct*y2,z2]
   })
   const span=j=>{
     const a=p.map(v=>v[j])
     return (Math.max(...a)-Math.min(...a))/2
   }
   const half=[0,1,2].map(span)
   const scale=Math.max(half[0]/1.83,half[1],half[2]*.55,.001)
   const view=p.map(([x,y,z])=>[x/scale/(1-z/(6.9*scale)),y/scale/(1-z/(6.9*scale))])
   let cost=0
   for(let i=0;i<n;i++)for(let j=0;j<i;j++){
     const x=view[i][0]-view[j][0],y=view[i][1]-view[j][1]
     const h=x*x+y*y
     cost+=1/(.0005+h)+1.2/(.001+x*x*.18+y*y)
     if(!code&&h<.027)cost+=600*(.027-h)/.027
     if(!code&&Math.abs(x)<.31&&Math.abs(y)<.073)cost+=190*(1-Math.abs(x)/.31)*(1-Math.abs(y)/.073)
   }
   if(!code){
     // Preserve headroom for labels in a wide viewport and reduce projection
     // crossings. Only the initial view is chosen here, never a new edge.
     const aspect=half[0]/half[1]
     cost+=12000*Math.abs(aspect-1.8)
     const idsOf=new Map(ids.map((k,i)=>[k,i]))
     const side=([x,y],[a,b],[u,v])=>(a-x)*(v-y)-(b-y)*(u-x)
     const segments=connections.map(([a,b])=>[view[idsOf.get(a)],view[idsOf.get(b)]])
     for(let i=0;i<segments.length;i++)for(let j=0;j<i;j++){
       const [p,q]=segments[i],[a,b]=segments[j]
       if(side(p,q,a)*side(p,q,b)<0&&side(a,b,p)*side(a,b,q)<0)cost+=31
     }
   }
   if(cost<best){best=cost;chosen=p.map(a=>a.map(x=>+(x/scale).toFixed(5)))}
 }
 // Soft screen clearance for the home view, keeping the depths and every
 // edge. The points continue to rotate freely in 3D after this small adjustment.
 const start=chosen.map(p=>p.slice())
 for(let step=0;step<75;step++){
   const preferred=code?(n>220?.071:.097):.185
   const view=chosen.map(([x,y,z])=>[x/(1-z/6.9),y/(1-z/6.9)])
   const impulse=chosen.map((p,i)=>[(start[i][0]-p[0])*.026,(start[i][1]-p[1])*.026])
   for(let i=0;i<n;i++)for(let j=0;j<i;j++){
     const x=(view[i][0]-view[j][0])/(code?1.12:1.55)
     const y=view[i][1]-view[j][1]
     const length=Math.hypot(x,y)||1e-8
     if(length>preferred)continue
     const f=(preferred-length)*.32/length
     impulse[i][0]+=x*f;impulse[i][1]+=y*f
     impulse[j][0]-=x*f;impulse[j][1]-=y*f
   }
   for(let i=0;i<n;i++)for(let k=0;k<2;k++)chosen[i][k]+=impulse[i][k]
 }
 return Object.fromEntries(ids.map((k,i)=>[k,chosen[i].map(v=>+v.toFixed(5))]))
}
export function geometry({concepts,charts,files}){
 const edges=charts.flatMap(g=>g.edges)
 const refs=Object.entries(files).flatMap(([k,v])=>v.deps.map(src=>[src,k]))
 return {topics:layout(Object.keys(concepts).sort(),edges),code:layout(Object.keys(files).sort(),refs)}
}

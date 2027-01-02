"""Two binaries with different masses in which the visible star moves identically."""
import numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
plt.rcParams.update({'svg.fonttype':'none','font.size':10,'svg.hashsalt':'troika'})
def run(M,x,v,T,n=6000):
    M=np.array(M,float);x=np.array(x,float);v=np.array(v,float);h=T/n;out=[x.copy()]
    def a(x):
        A=np.zeros_like(x)
        for i in range(len(M)):
            for j in range(len(M)):
                if i!=j:d=x[j]-x[i];A[i]+=M[j]*d/np.dot(d,d)**1.5
        return A
    for _ in range(n):
        k1,l1=v,a(x);k2,l2=v+h/2*l1,a(x+h/2*k1);k3,l3=v+h/2*l2,a(x+h/2*k2);k4,l4=v+h*l3,a(x+h*k3)
        x=x+h/6*(k1+2*k2+2*k3+k4);v=v+h/6*(l1+2*l2+2*l3+l4);out.append(x.copy())
    return np.array(out)
ink,blue,gold='#333333','#2a78d6','#c98500'
def family(M,x,v,l):
    M=np.array(M,float);x=np.array(x,float);v=np.array(v,float);N=M.copy();N[1:]*=l*l;N[0]=l**3*(M[0]+M[1])-N[1]
    X=x[0]+l*(x-x[0]);V=v[0]+l*(v-v[0]);return N,X,V
fig,ax=plt.subplots(figsize=(6.4,4.3))
M=(1,.8);x=[[0,0],[1,0]];v=[[0,-.5],[0,.625]];T=6.1;l=1.25
A=run(M,x,v,T);N,X,V=family(M,x,v,l);B=run(N,X,V,T);print('difference of the star paths',abs(A[:,0]-B[:,0]).max(),'masses',N)
ax.plot(*A[:,0].T,color=ink,lw=2.6);ax.plot(*A[:,1].T,color=blue,lw=1.5);ax.plot(*B[:,1].T,color=gold,lw=1.5,ls='--')
k=900;s=A[k,0];ax.plot(*s,'o',color=ink,ms=8);ax.plot(*A[k,1],'o',color=blue,ms=7);ax.plot(*B[k,1],'o',color=gold,ms=8)
xm=B[:,1,0].max()
ax.plot([s[0],B[k,1,0]],[s[1],B[k,1,1]],color='#999999',lw=.8,zorder=0)
ax.text(xm+.12,.45,'dark body, system 2\nmasses 2.27 (star), 1.25 (dark)',color=ink,va='center');ax.plot([xm+.04],[.45],'o',color=gold,ms=5)
ax.text(xm+.12,-.05,'dark body, system 1\nmasses 1 (star), 0.8 (dark)',color=ink,va='center');ax.plot([xm+.04],[-.05],'o',color=blue,ms=5)
ax.text(xm+.12,-.55,'visible star,\nthe same path in both',color=ink,va='center');ax.plot([xm+.04],[-.55],'o',color=ink,ms=5)
ax.set_aspect('equal');ax.axis('off');ax.set_xlim(B[:,1,0].min()-.95 if False else A[:,0,0].min()-.1,xm+1.75)
fig.tight_layout();fig.savefig('paths.svg',metadata={'Date':None})

# Search for further zeros of the first harmonic h1 (phase = mean anomaly) on the symmetry axes, equal masses.
import numpy as np
from multiprocessing import Pool
from portal_b import one,rhs
K=12; ell=2*np.pi*np.arange(K)/K; m=(1.,1.,1.)
def true(l,e):
    E=l+e*np.sin(l)
    for _ in range(60): E-=(E-e*np.sin(E)-l)/(1-e*np.cos(E))
    return 2*np.arctan2(np.sqrt(1+e)*np.sin(E/2),np.sqrt(1-e)*np.cos(E/2))
def run(P,L):
    D=np.array(P.map(one,[(s,q,true(l,e),e,w,m) for s,q,e,w in L for l in ell],chunksize=3)).reshape(-1,K)
    return D,np.fft.rfft(D,axis=1)/K
def tag(d): return "ALL ESCAPE" if d.min()>0 else "ALL CAPTURED" if d.max()<0 else "mixed"
if __name__=="__main__":
    rhs(0.,np.ones(8),1.,1.,1.); q=4.
    Es=[.05,.15,.25,.35,.45,.55,.65,.75,.85,.93]
    L=[(s,q,e,w) for s in(1,-1) for w in(0.,np.pi/2) for e in Es]
    with Pool(16) as P:
        D,F=run(P,L); br=[]
        for i,(s,_,e,w) in enumerate(L):
            print(f"{'pro' if s>0 else 'retro':5s} w={np.degrees(w):3.0f} e={e:.2f} 2Re h1={2*F[i,1].real:+.3e} 2Im h1={2*F[i,1].imag:+.1e} mean={F[i,0].real:+.2e} {tag(D[i])}",flush=True)
            if i and L[i-1][0]==s and L[i-1][3]==w and F[i-1,1].real*F[i,1].real<0: br.append((s,w,L[i-1][2],e,F[i-1,1].real,F[i,1].real))
        for s,w,a,b,fa,fb in br:
            for _ in range(4):
                c=a-fa*(b-a)/(fb-fa); D,F=run(P,[(s,q,c,w)]); f=F[0,1].real
                if f*fa>0: a,fa=c,f
                else: b,fb=c,f
            print(f"ZERO {'pro' if s>0 else 'retro'} w={np.degrees(w):.0f} e={c:.5f} h1={2*abs(F[0,1]):.1e} |h2|={2*abs(F[0,2]):.2e} mean={F[0,0].real:+.2e} {tag(D[0])}")

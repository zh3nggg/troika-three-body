from second_kind import *; from multiprocessing import Pool; import sys
def job(a):
    nm,kind,p,l,K,n=a
    if kind=="k": f=lambda t:l*ecc(p)(t)
    elif kind=="p": f=lambda t:l*np.exp(p[0]*np.exp((np.cos(t)-1)/p[1]**2))
    else: f=lambda t:l*np.exp(sum(p[2*j]*np.cos((j+1)*t)+p[2*j+1]*np.sin((j+1)*t) for j in range(6)))
    return (nm,K)+A(f,K,n)
if __name__=="__main__":
    rng=np.random.default_rng(7)
    L=[(f"Kepler e={e} x{l:g}","k",e,l,K,n) for e in(.8,.9,.97) for l in(1.,10.,100.) for K,n in((16,128),(32,256))] if sys.argv[1]=="k" else []
    if sys.argv[1]=="r":
        for h in(-3.,3.): 
            for w in(.3,.7): L+=[(f"peak {h} {w}","p",(h,w),l,16,128) for l in(.3,3.,30.)]
        for r in range(60):
            x=rng.normal(size=12)/np.repeat(range(1,7),2); L.append((f"random A={2+r%3}","r",x*(2+r%3)/abs(x).sum(),float(np.exp(rng.uniform(-2,4))),16,128))
    with Pool(9) as P: R=P.map(job,L,chunksize=1)
    if sys.argv[1]=="k": [print("%-18s K=%d ratio %.1e sign %+d shoot err %.0e"%r) for r in R]
    else:
        R.sort(key=lambda r:r[2]); print(len(R),"cases, signs",set(float(r[3]) for r in R)); [print("%-18s K=%d ratio %.1e sign %+d err %.0e"%r) for r in R[:6]]

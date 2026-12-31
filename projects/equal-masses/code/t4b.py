# test Theorem 6.2 of PC-4459 against direct 3-body integration (normalised: m0+m1=1, a=1)
import sys; sys.path.insert(0,'.')
import numpy as np, time, numba as nb
nb.set_num_threads(8)
from nbody import A,B
from nbody2 import scan
def pred(mu,m2,rp,e,alpha):
    M=1+m2; J=np.sqrt(2*rp/M); mu1=mu*(1-mu); gam=m2/(mu1*np.sqrt(M)); b=np.sqrt(1-e*e); eta=.5*np.log((1+b)/(1-b))
    aj=np.array([-mu,1-mu]); mj=np.array([1-mu,mu]); x=2*np.pi*(np.arange(4096)+.5)/4096; ph=1-np.cos(x)
    c=-aj*e*np.exp(-1j*alpha); y=2*c; tot=0
    pw=lambda z,s: np.exp(s*np.log(z+0j))
    for j in range(2):
        Y=y[j]
        # factor out: base = c_j(2-a_k/a_j phi)
        S=np.sqrt(2)/3*sum(mj[k]*np.mean(ph*pw(c[j],1.5)*np.maximum(2-aj[k]/aj[j]*ph,0)**1.5) for k in range(2))
        F=np.sqrt(2)*sum(mj[k]/aj[k]*(np.mean((2*ph-1)*pw(c[j],.5)*np.maximum(2-aj[k]/aj[j]*ph,0)**.5)-pw(c[j],.5)*np.sqrt(max(2-2*aj[k]/aj[j],0))) for k in range(2))
        tot+=mj[j]/pw(c[j],.5)*np.exp(J*Y-S/np.sqrt(M)+2*aj[j]*gam*F)
    P1=2/np.sqrt(M)*np.exp(eta+b)*tot
    return 2*m2*J*J**-2*np.exp(-M*J**3/3)*abs(P1), J
t0=time.time()
for (mu,m2) in ((.5,.5),(.3,1.)):
  m0,m1=1-mu,mu; M=1+m2; P=2*np.pi; spp=110; 
  for e in (.3,.6):
    for g in (0.,.8,np.pi/2):
      row=[]
      for rp in (5.,7.,9.,11.):
        ss=spp*(2 if e>.5 else 1); h=P/ss; nwin=8*ss; R0=300.
        D0=np.sqrt(R0/rp-1); ntot=int(2*np.sqrt(2*rp**3/M)*(D0+D0**3/3)/h)
        d,_,_=scan(rp,R0,1.,e,g,m0,m1,m2,16,h,nwin,ntot,A,B)
        amp=2*abs(np.fft.fft(mu*(1-mu)*d)[1]/16); pr,J=pred(mu,m2,rp,e,-g); row.append((amp,amp/pr))
      print(f'mu={mu} m2={m2} e={e} g={g:.2f}  amp:',' '.join('%.2e'%r[0] for r in row),' ratio 3body/Thm6.2:',' '.join('%.3f'%r[1] for r in row),f' t={time.time()-t0:.0f}',flush=True)

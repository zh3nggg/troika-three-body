import sys; sys.path.insert(0,'.')
src=open('t4b.py').read().split("t0=time.time()")[0]; exec(src)
t0=time.time()
for (mu,m2,e,g,spp) in ((.5,.5,.8,0.,900),(.5,.05,.8,0.,900),(.1,.05,.8,np.pi,900),(.1,.05,.9,np.pi,2200)):
  m0,m1=1-mu,mu; M=1+m2; row=[]
  for Mj in (8.,12.,16.,20.,24.):
    J=(3*Mj/M)**(1/3); rp=J*J*M/2; h=2*np.pi/spp; nwin=8*spp; R0=150.
    D0=np.sqrt(R0/rp-1); ntot=int(2*np.sqrt(2*rp**3/M)*(D0+D0**3/3)/h)
    d,_,err=scan(rp,R0,1.,e,g,m0,m1,m2,16,h,nwin,ntot,A,B)
    c=np.fft.fft(mu*(1-mu)*d)/16; pr,_=pred(mu,m2,rp,e,-g); row.append('J=%.2f %.3f'%(J,2*abs(c[1])/pr))
  print(f'mu={mu} m2={m2} e={e} g={g:.2f}: 3body/Thm6.2 ',row,f't={time.time()-t0:.0f}',flush=True)

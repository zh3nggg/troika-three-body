"""Velocity of a star with one planet of eccentricity e, imitated by N circular planets with periods P, P/2, ..., P/N.
Residual rms over signal rms, least and greatest value over the angle omega. Also a check of the formula for the amplitudes."""
import numpy as np
def v(e,w,m=4096):
    M=2*np.pi*np.arange(m)/m;E=M+e*np.sin(M)
    for _ in range(60):E-=(E-e*np.sin(E)-M)/(1-e*np.cos(E))
    b=np.sqrt(1-e*e);return (-np.sin(w)*np.sin(E)+b*np.cos(w)*np.cos(E))/(1-e*np.cos(E))*b   # K=1
ws=np.linspace(0,np.pi,13)
print('e    '+'  '.join('N=%d'%N for N in(1,2,3,4,6)))
for e in(.05,.1,.2,.3,.5):
    r=[]
    for N in(1,2,3,4,6):
        q=[]
        for w in ws:
            c=np.abs(np.fft.rfft(v(e,w)))**2;c[0]=0;q.append(np.sqrt(c[N+1:].sum()/c.sum()))
        r.append('%.1e-%.1e'%(min(q),max(q)))
    print(e,r, ' 9/8 e^2 = %.3f'%(9/8*e*e))
# check amplitude formula K=mu n a sin i/b with v = d/dt of X(cosE-e)+Y sinE, and v=K[cos(w+f)+e cos w]
e,w=.37,.8;M=np.linspace(0,6,7);E=M.copy()
for _ in range(80):E-=(E-e*np.sin(E)-M)/(1-e*np.cos(E))
f=2*np.arctan(np.sqrt((1+e)/(1-e))*np.tan(E/2));b=np.sqrt(1-e*e)
print('identity',abs((-np.sin(w)*np.sin(E)+b*np.cos(w)*np.cos(E))/(1-e*np.cos(E))*b-(np.cos(w+f)+e*np.cos(w))).max())

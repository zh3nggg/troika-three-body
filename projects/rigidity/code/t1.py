from core import *
import time
print("ghat check",ghat(1.),ghat(12.))
for g in (.3,1,3):
    e,m,d=eps(g,[1e-3,5e-4j,2e-4],5); print(g,np.round(e*1e3,5),m)
t=time.time()
for (n,X,h) in ((48,80,.03),(96,80,.03),(48,160,.03),(48,80,.015),(96,200,.015)):
    e,m,d=eps(1.,[.4,.2j,.1],8,n,X,h); print(n,X,h,np.round(e,6),"%.2f"%m,time.time()-t); t=time.time()

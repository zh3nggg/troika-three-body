from core import *
# second-order coefficient e_{2m}/A^2 for c=1+A cos(mt): Lemma 3 predicts O(w^{4/5})
for g in (1.,4.):
  for m in (1,2,3,4,5,6):
    A=np.zeros(m,complex);A[-1]=.02
    e,_,_=eps(g,A,2*m,128,160.,.015); w=2*m*g**.75
    print(g,m,"w=%.2f"%w,"ratio %.4f"%(abs(e[-1])/.02**2),"ratio/w^.8 %.4f"%(abs(e[-1])/.02**2/w**.8), "e_m/A %.5f"%(abs(e[m-1])/.02))

s=open('rigidity.md',encoding='utf8').read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:50]); s=s.replace(a,b)
r("for every c (transparent or not) and Z>0 there is","for every c (transparent or not) and every large Z there is")
r(" (Z large so that S^+ exists there; for smaller Z use Z large first)"," (S^+_c exists there for Z large, Theorem 6(a))")
r("Off the cut the only singularity in the relevant region is q=-1, with q+1 ~ (s-iT_0)^{4/5}.","Uniformisation: for Im q>0 put W=q+1, theta=arg W in (0,180); P=q'^2=8W^{1/2}-8W^{-1/2}-4G^2 has terms of argument theta/2, 180-theta/2, 180, so Im P>0, ds/dq=P^{-1/2} has positive real part and s(q) is injective on the half plane. Its boundary values are: q>q_min -> s>0; q from q_min to -1 -> i[0,T_0]; q<-1 -> a curve leaving iT_0 with direction between 90 and 135 deg. So the image contains the open first quadrant and q(s) is analytic there, with q+1 ~ (s-iT_0)^{4/5} at iT_0.")
r(" (I checked the absence of other singularities off the cut only through this trapping and numerically: rig/iso.py, G=.05,...,1.5, e^{wT_0(G)}ghat_G positive and increasing.)"," Numerical check: rig/iso.py, G=.05,...,1.5, w=.02,...,8: e^{wT_0(G)}ghat_G positive and increasing.")
r("a_1 ~ -2e c_0, a_1 != 0","a_1 ~ -e c_0, the other a_k are O(e^2)")
r("The second term is exactly","(Checked numerically at eps=0.3, rig/ex.py: along z'=S_z the acceleration equals V_z to 1e-12.) The second term is exactly")
t="""
| N | starts (a)/(b) | min |e|/|A|, (a) first N coeffs | typical local min (a) | min (b) k<=8 |
|---|---|---|---|---|
| 1 | 23/27 | 0.9998 | 1.000 | 0.9999 |
| 2 | 17/19 | 0.882 | 0.882 | 0.917 |
| 3 | 11/12 | 0.663 | 0.748 | 0.791 |
| 4 | 13/- | 0.592 | 0.646 | not finished |

The minimum DEcreases with N (1.00, 0.88, 0.66, 0.59) and I cannot extrapolate it. The lowest values for N=3,4 sit at the lower end g=0.03 of the range, the adiabatic regime, where Theorem 7(ii) applies as g->0. An N=6 run is reported below only if it finished. Start counts are small; the local minima were found repeatedly.
"""
r("SEARCH_TABLE",t)
r("The values are of order one, so there is no hint of a non-constant transparent c.","The values are of order one, so there is no hint of a non-constant transparent c for N<=4.")
open('rigidity.md','w',encoding='utf8').write(s)

s=open('rigidity.md',encoding='utf8').read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:50]); s=s.replace(a,b)
r("| 4 | 13/- | 0.592 | 0.646 | not finished |","| 4 | 13/17 | 0.592 | 0.646 | 0.600 |\n| 6 | 8/9 | 0.360 | 0.511 | 0.513 |")
r("The minimum DEcreases with N (1.00, 0.88, 0.66, 0.59) and I cannot extrapolate it. The lowest values for N=3,4 sit","The minimum DEcreases with N (1.00, 0.88, 0.66, 0.59, 0.36) and I cannot extrapolate it. The lowest values for N=3,4 (and N=6, test (b)) sit")
r(" An N=6 run is reported below only if it finished. Start counts are small; the local minima were found repeatedly."," Start counts are small. The N=6 minimum of (a), at g=7.4 with A dominated by the 6th harmonic, is not close to transparency: polishing it (rig/pol.py) stops at 0.35, and its 7th and 8th normalised coefficients are 57 and 159 (raw 2e-7 and 4e-8, far above the solver error). For g>~10 and N=6 the normalised coefficients of high order blow up and the search is uninformative there.")
r("transparent c for N<=4.","transparent c in this range.")
open('rigidity.md','w',encoding='utf8').write(s)

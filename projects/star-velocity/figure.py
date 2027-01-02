"""The path of the proof: up through a gap, across, and down to the end of the longest gap."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'svg.fonttype':'path'})
ink='#333333';cols={'j':'#2a78d6','i':'#eb6834','k':'#1baf7a'}
fig,ax=plt.subplots(figsize=(7.2,3.5))
tp=2*np.pi
S={'j':(0,tp,1.0),'i':(-1.0,2.93,1.0),'k':(-1.9,4.6,.55)}
for q,(a,b,h) in S.items():
    for x in(a,b):
        ax.plot([x,x],[0,h],color=cols[q],lw=2,solid_capstyle='butt');ax.plot(x,h,'o',color=cols[q],ms=8,mec='white',mew=1.5,zorder=4)
ax.axhline(0,color=ink,lw=1)
ts=.45
ax.annotate('',xy=(tp,1.07),xytext=(tp,1.5),arrowprops=dict(arrowstyle='->',color=ink,lw=1.6))
ax.plot([ts,ts,tp],[0,1.5,1.5],color=ink,lw=1.6)
ax.plot(ts,0,'o',color=ink,ms=6,zorder=5)
ax.text(ts,-.07,r'$t_*$',ha='center',va='top');ax.text(0,-.07,r'$T_j$',ha='center',va='top');ax.text(tp,-.07,r'$T_j+P_j$',ha='center',va='top')
ax.text(tp+.16,1.0,r'$c$',va='center',fontsize=12)
ax.text(tp+.16,.45,'planet $j$:\nsame height,\nlongest period',va='center',color=ink)
ax.text(2.93+.13,.72,'planet $i$: same height,\nshorter period',va='center',color=ink)
ax.text(4.6+.13,.25,'planet $k$:\nlower',va='center',color=ink)
ax.text(-2.55,1.75,r'Im $t$',ha='left',va='center');ax.text(8.5,.06,r'Re $t$',ha='right',va='bottom')
ax.set_xlim(-2.6,8.6);ax.set_ylim(-.25,1.85);ax.axis('off')
fig.savefig('path.svg',bbox_inches='tight')

# The velocity of a star has only one Keplerian decomposition

**Question.** The velocity of a star is written as a sum of Keplerian signals, one for each planet. Can two different sums agree exactly?

**Short answer.** No. Only signals with equal period, eccentricity and phase can merge.

**Status.** Theorems 1, 2 and 3 are **grade L**: proved in Lean 4 with mathlib, with the three standard axioms only. What is not formalised is listed under [Verification](#verification). The text was read by an independent AI referee and corrected. No human expert has reviewed it. Author [zh3nggg](https://github.com/zh3nggg), prepared with AI assistance (Claude).

**Abstract.** Most planets that were found by spectroscopy were found by writing the velocity of a star as a sum of Keplerian signals. Different sums can look alike. A famous case is a planet on an eccentric orbit, which resembles two planets on circular orbits with periods in the ratio 2:1. We prove that such resemblances are never exact. If two finite sets of Keplerian signals agree during an interval of time, however short, up to a polynomial in time, they are the same set, once signals with equal period, eccentricity and phase have been merged into one. The reason is that each eccentric orbit leaves a mark at complex times, and there is a path to this mark on which every other signal is regular. The proof is elementary, and the theorems are verified in Lean.

## The question

A planet pulls its star around. To first order in the masses, and as long as the planets do not disturb each other, the velocity of the star along the line of sight is

$$v(t)=\sum_iK_i\big[\cos(\omega_i+f_i(t))+e_i\cos\omega_i\big]+\text{a slow trend}, \tag{1}$$

where the true anomaly $f_i$ depends on the period $P_i$, the eccentricity $0\le e_i<1$ and a time of pericentre $T_i$. Observers fit (1) to data. The fit can be ambiguous. To first order in $e$ a single eccentric orbit has the signal of two circular orbits with periods $P$ and $P/2$ and amplitudes $K$ and $eK$, and about a third of the published eccentric solutions examined in [1] could not be told from such pairs. The same happens in astrometry [2].

Are there exact confusions? One can imagine that a clever set of planets produces exactly the velocity of another set. Then no instrument could ever decide. We show that this does not happen for signals, apart from one obvious case.

**Theorem 1.** Let two finite sets of signals with $K_i>0$ be given, and suppose that in each set no two signals have the same $P$, the same $e$ and the same $T$ up to a multiple of $P$. If the two velocities agree during some interval, up to a polynomial in $t$, then the sets are equal: there is a one-to-one correspondence that keeps $P$, $e$, $T$ up to a multiple of $P$, $K$, and $\omega$ up to a multiple of $2\pi$.

For a circular orbit $T$ has no meaning, and we put $T=0$ and let $\omega$ carry the phase. So two circular orbits of equal period always count as one signal.

So the number of signals is determined as well, and with it for each signal all that a velocity can give. From signals to planets there are the usual gaps. Masses stay uncertain by the factor $\sin i$, a planet whose orbit is seen face-on gives no signal, and planets can share a signal.

**The exception.** Signals with the same $P$, $e$ and $T$ do merge, into one signal with

$$Ke^{i\omega}=\sum_jK_je^{i\omega_j}. \tag{2}$$

If $e>0$, such planets run in step on orbits of the same shape and size. Two of them were noted as a special case in [3]. Pairs of planets with equal periods are discussed in [8,9]. Together they can look like one planet, and if the sum (2) vanishes they are invisible. Theorem 1 says that within the model (1) signals are never confused in another way.

Real planets attract each other, and then this confusion is in general only approximate. In special configurations it stays exact. In Lagrange's solution two planets and the star form an equilateral triangle, and each body follows a Kepler ellipse around the centre of mass. Two equal planets on opposite sides leave the star at rest, by symmetry, and so do regular rings of equal planets [7].

**In three dimensions.** If the whole motion of the star is known, and not only one component, more follows.

**Theorem 2.** Consider planets on orbits with $0<e_i<1$, no two of them with the same $P$, $e$ and $T$ up to a multiple of $P$. Let the mass of the star be known. In the model of independent planets, the motion of the star in space during any interval, up to a uniform motion, determines the mass of every planet and its place relative to the star at all times.

If the mass $M$ of the star is not known, different planets give the same motion. The size of an orbit grows as $M^{1/3}$, and the motion of the star fixes $m/M^{2/3}$ only. Period, eccentricity, phase and orientation are determined in any case.

## Marks at complex times

Let $n=2\pi/P$, $b=\sqrt{1-e^2}$, and let the eccentric anomaly $E$ solve Kepler's equation

$$E-e\sin E=n(t-T). \tag{3}$$

Since $v$ in (1) is the derivative of a displacement, we may compare displacements. A signal with amplitude $K$ is the derivative of

$$X(\cos E-e)+Y\sin E,\qquad X=\frac{Kb}{n}\sin\omega,\quad Y=\frac{Kb^2}{n}\cos\omega, \tag{4}$$

and $K>0$ means $(X,Y)\ne(0,0)$. The signals of both sets, those of the second with a minus sign, add up to a polynomial. Group them by $(P,e,T)$. Theorem 1 follows if in such a sum every group has zero amplitude: a signal without a partner in the other set would have $(X,Y)=0$, and partners have equal amplitudes. So it is enough to prove the following.

**Theorem 3.** Let finitely many $(n_i,e_i,T_i)$ belong to different groups, all with $0<e_i<1$, and let $X_i,Y_i$ be real. If $\sum_i(X_i\cos E_i+Y_i\sin E_i)$ equals an entire function of $t$ on some interval, then all $X_i$ and $Y_i$ vanish.

The entire function may contain any number of circular orbits and a polynomial. Once the eccentric orbits are gone, finitely many sines and cosines of different frequencies and a polynomial remain. Their sum is zero only if each amplitude is. To see this put $t=iy$ and let $y\to\infty$: the highest frequency wins.

Where does $E(t)$ fail to be analytic? The derivative of (3) is $1-e\cos E$. It vanishes at $E=2\pi k\pm i\eta$ with $\cosh\eta=1/e$. These points lie at the times

$$t=T+kP\pm ih,\qquad h=\frac{\sigma(e)}{n},\qquad \sigma(e)=\eta-e\sinh\eta . \tag{5}$$

The function $\sigma$ is positive and strictly decreasing, because $\sigma(e)$ is the maximum of $y-e\sinh y$ over $y\ge0$. So the height $h$, the period and the phase of these marks tell the group. Single marks of different groups can coincide. What matters is on which paths they are met.

**Lemma.** Let $0<e<1$. The map $z\mapsto z-e\sin z$ is injective on the half strip $0<\mathrm{Re}(z)<2\pi$, $\mathrm{Im}(z)>0$. Its image contains every $M$ with $\mathrm{Im}(M)>0$, except for points with $\mathrm{Re}(M)=0$ or $2\pi$ and $\mathrm{Im}(M)\le\sigma(e)$.

*Proof.* Write $z=x+iy$ and let $\xi=\mathrm{Re}(M)<\pi$. The case $\xi>\pi$ follows by reflection. For $\xi=\pi$ we have $x=\pi$, and the imaginary part $y+e\sinh y$ increases from $0$ to $\infty$. For $\xi<\pi$ we have $x<\pi$, and $x-e\sin x\cosh y=\xi$ determines $y>0$ as a function of $x$ on an interval that ends at $\pi$. Let $u+iv=1-e\cos z$, so $v=e\sin x\sinh y>0$. Along the curve the imaginary part of the map has the derivative $v+u^2/v>0$. So it is strictly increasing. It tends to $+\infty$ for $x\to\pi$, and at the left end to $0$ if $\xi>0$, to $\sigma$ if $\xi=0$ and to $-\infty$ if $\xi<0$. ∎

In terms of time: let a real time $t_\ast$ lie strictly between two successive pericentres. Call the interval between them the *gap*. At $t_\ast$ the derivative $dE/dt$ is positive, so just above the real axis $E$, reduced by a multiple of $2\pi$, lies in the half strip, and it is the inverse of the Lemma. Starting there, $E$ continues analytically to the whole upper half plane without two vertical cuts, which rise from the ends of the gap to the height $h$. Other marks (5) are not seen on this way.

![The path of the proof](path.svg)

The complex time plane. Each planet has two cuts, at the ends of its gap around $t_\ast$. At the point $c$ only planet $j$ is singular.

*Proof of Theorem 3.* The relation holds on the whole real line, as both sides are analytic there. Among all signals take those with the greatest height $h$, and among these let $j$ be the one with the longest period. Choose $t_\ast$ shortly after $T_j$, and not at a pericentre of any planet. Go straight up from $t_\ast$ until the height $h$ is passed. There all $E_i$ are analytic, and the relation holds in the half plane above. Now come down on the point

$$c=T_j+P_j+ih .$$

- It is the top of the right cut of $j$, and there $E_j\to2\pi+i\eta_j$.
- A planet with a lower height has its cuts below. It is regular at $c$.
- A planet with the same height and a shorter period has a shorter gap. If $t_\ast$ is close enough to $T_j$, this gap ends before $T_j+P_j$. The planet is regular at $c$.
- A planet with the same height and the same period has the same $e$, so its phase differs. Its gap does not end at $T_j+P_j$. It is regular at $c$.

So the derivative of the signal of $j$ stays bounded on the way to $c$. But this derivative is

$$n_j\cdot\frac{-X_j\sin E_j+Y_j\cos E_j}{1-e_j\cos E_j},$$

and the denominator tends to zero. Hence $-iX_j\sinh\eta_j+Y_j\cosh\eta_j=0$. Both amplitudes are real, so both vanish. Remove $j$ and repeat. ∎

Theorem 2 is obtained in the same way. Each coordinate of the star's displacement is a sum of terms (4), with $X$ and $Y$ equal to the mass times the coordinates of the two axes of the orbit. The semi-major axis follows from $n$ and the mass of the star by Kepler's third law, and the mass of the planet from the length of the axes.

## Exact and practical

The theorem says that the information is there. It does not say that it is easy to get. Let us imitate one eccentric orbit by $N$ circular ones, with the periods $P,P/2,\dots,P/N$. The best imitation takes over the first $N$ harmonics. What remains, as a fraction of the signal (root mean square, largest value over $\omega$), is

| $e$ | $N=1$ | $N=2$ | $N=3$ | $N=4$ | $N=6$ |
|---:|---:|---:|---:|---:|---:|
| 0.05 | 0.050 | 0.0028 | 0.00017 | 0.00001 | $4\cdot10^{-8}$ |
| 0.1 | 0.10 | 0.011 | 0.0013 | 0.00016 | $2.5\cdot10^{-6}$ |
| 0.2 | 0.20 | 0.045 | 0.010 | 0.0025 | 0.00016 |
| 0.3 | 0.30 | 0.099 | 0.035 | 0.012 | 0.0017 |
| 0.5 | 0.49 | 0.27 | 0.15 | 0.087 | 0.030 |

The column $N=2$ is the known confusion, studied with simulated and real data in [1,10,11]. Its remainder starts with $\tfrac98e^2$ for small $e$, as found in [4], where the signal-to-noise ratio needed to see it is given. With every further planet the remainder falls by a factor that tends to $\exp(-\sigma(e))$. The height (5) of the mark is at the same time the rate at which an imitation improves. No finite number of circular planets is enough, and that is the theorem in this special case. An infinite number would do.

The same warning applies to a short interval. The velocity during one night determines all signals in principle. In practice an analytic function is hopelessly uncertain far from the data.

Real planets attract each other. This changes the velocity in second order in the masses, and over many periods the changes grow. Theorem 1 is a statement about the model (1), which is the one in general use [5].

## Earlier work

That solutions of Kepler's equation are independent of each other is not a new idea. Jaoui and Kirby proved that distinct solutions of one such equation, $w-\sin w=z$, are algebraically independent over the rational functions [6]. Their proof rests on the theorem of Ax and Schanuel. It should extend to different periods and eccentricities without much trouble, and would then exclude polynomial relations between eccentric signals of different groups as well. (Circular signals do have such relations, as $\cos2nt=2\cos^2nt-1$.) We have not carried this out. The main theorem is thus close to known theory. The approach here gives less in this respect, needs only the inverse of one map, and allows every entire function on the other side. In a limited search we found no statement of uniqueness for (1). The papers on confusions that we consulted treat them by expansion in $e$ or by fits.

## Verification

All three theorems are proved in Lean 4 with mathlib, without `sorry` and with the three standard axioms only.

| Statement | Lean |
|---|---|
| Theorem 1, for the amplitudes $X,Y$ and the velocity as derivative of (4) | [`velocity_fixes`](../../lean/ThreeBody/StarVelocity/Velocity.lean#L166) |
| Theorem 2 | [`star_fixes_planets`](../../lean/ThreeBody/StarVelocity/Unique.lean#L111) |
| Theorem 3 | [`independent`](../../lean/ThreeBody/StarVelocity/Main.lean#L8) |
| The Lemma | [`K_inj`](../../lean/ThreeBody/StarVelocity/Inverse.lean#L72), [`K_surj`](../../lean/ThreeBody/StarVelocity/Exist.lean#L185) |

Theorem 2 is stated there in units with $GM=1$ for the star. The solution $E(t)$ of Kepler's equation is part of the data, and circular signals have $T=0$.

Not formalised are the step from planets to the displacement of the star, the formula (1) in terms of $K$, $\omega$ and $f$ with its translation into (4), the merging rule (2), and the section on practice: the table, which comes from [`chain.py`](chain.py), the expansion in $e$, the rate and the remark on infinitely many orbits.

## References

1. G. Anglada-Escudé, M. López-Morales, J. E. Chambers, *How eccentric orbital solutions can hide planetary systems in 2:1 resonant orbits*, Astrophys. J. **709**, 168 (2010), arXiv:0809.1275.
2. D. A. Yahalomi et al., *The astrometric resoeccentric degeneracy: eccentric single planets mimic 2:1 resonant planet pairs in astrometry*, arXiv:2512.02007.
3. A. Leleu et al., *Detection of co-orbital planets by combining transit and radial-velocity measurements*, Astron. Astrophys. (2017), arXiv:1702.08775.
4. D. Kipping, X.-Y. Wang, *The SNR of idealised radial velocity signals*, arXiv:2405.10776.
5. J. T. Wright, A. W. Howard, *Efficient fitting of multiplanet Keplerian models to radial velocity and astrometry data*, Astrophys. J. Suppl. **182**, 205 (2009), arXiv:0904.3725.
6. R. Jaoui, J. Kirby, *Integration in finite terms and exponentially algebraic functions*, arXiv:2510.26248, Corollary 5.13.
7. A. R. Dobrovolskis, *Radial velocities of stars with multiple co-orbital planets*, Astrophys. Space Sci. (2014), arXiv:1404.5377.
8. G. Laughlin, J. E. Chambers, *Extrasolar Trojans: the viability and detectability of planets in the 1:1 resonance*, Astron. J. **124**, 592 (2002), arXiv:astro-ph/0204091.
9. C. A. Giuppone, P. Benítez-Llambay, C. Beaugé, *Origin and detectability of co-orbital planets from radial velocity data*, Mon. Not. R. Astron. Soc. **421**, 356 (2012), arXiv:1112.0223.
10. J. H. Boisvert, B. E. Nelson, J. H. Steffen, *Systematic mischaracterization of exoplanetary system dynamical histories from a model degeneracy near mean-motion resonance*, Mon. Not. R. Astron. Soc. **480**, 2846 (2018), arXiv:1804.10143.
11. R. A. Wittenmyer et al., *Truly eccentric. II. When can two circular planets mimic a single eccentric orbit?*, Mon. Not. R. Astron. Soc. (2019), arXiv:1901.08472.

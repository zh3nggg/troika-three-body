import ThreeBody.SitnikovSize.RareFlightTube

/-!
Run the one-flight estimate backwards in absolute time. Only one
orbit must have the prescribed flight. The other orbit requires no
relative crossing or itinerary hypothesis.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour

def constant (S : System) := max 2 (max (exp (S.rate*(1+slabTime S))) (9*flowFactor S))

def gain (S : System) (T : ℝ) := constant S*(1+T)^2

lemma constant_ge (S : System) : 2 ≤ constant S := le_max_left _ _

lemma gain_ge (S : System) {T : ℝ} (ht : 0 ≤ T) : 2*(1+T) ≤ gain S T := by
  have hh : 1+T ≤ (1+T)^2 := by nlinarith only [ht,sq_nonneg T]
  exact mul_le_mul (constant_ge S) hh (by positivity) (by linarith only [constant_ge S])

lemma gain_long (S : System) {T : ℝ} (ht : 1 ≤ T) : flowFactor S*cost T ≤ gain S T := by
  have hu : cost T ≤ (3*T)^2 := by
    unfold cost
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [ht]) (by norm_num)
  have he : 9*flowFactor S ≤ constant S := (le_max_right _ _).trans (le_max_right _ _)
  have hf := zero_le_one.trans (flowFactor_ge S)
  unfold gain
  linarith only [mul_le_mul_of_nonneg_left hu hf,
    mul_le_mul_of_nonneg_right he (sq_nonneg (1+T)),hf,
    mul_nonneg hf (zero_le_one.trans ht)]

lemma gain_short (S : System) {T : ℝ} (ht : 0 ≤ T) (hu : T ≤ 1+slabTime S) :
    Real.exp (S.rate*T) ≤ gain S T := by
  have hh : Real.exp (S.rate*(1+slabTime S)) ≤ constant S :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu S.rate_pos.le)).trans hh).trans
    (le_mul_of_one_le_right (by linarith only [constant_ge S])
      (one_le_pow₀ (by linarith only [ht])))

variable {S : System} {d T : ℝ} {z v w u : ℝ → ℝ} {p q : Start}

lemma end_bound (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    (ht : 0 < T) (hz₀ : z 0 = 0) (hv₀ : 0 < v 0)
    (he : z T = 0) (hp : ∀ t ∈ Ioo 0 T, 0 < z t) (hv : v T < 0) :
    min 1 (sep z v w u T) ≤ min 1 (sep z v w u 0)*gain S T := by
  have h₀ : 0 ≤ sep z v w u 0 := dist_nonneg
  rcases le_or_gt 1 (sep z v w u 0) with h|h
  · rw [min_eq_left h,one_mul]
    exact (min_le_left _ _).trans (by linarith only [gain_ge S ht.le,ht])
  rw [min_eq_right h.le]
  rcases le_or_gt T (1+slabTime S) with hT|hT
  · have hh := S.dist_state_le d (z 0,v 0) (w 0,u 0) T
    rw [state_eq_of_motion hz T,state_eq_of_motion hw T,abs_of_pos ht] at hh
    exact (min_le_right _ _).trans (hh.trans (mul_le_mul_of_nonneg_left (gain_short S ht.le hT) h₀))
  have ht' : 1 ≤ T := by linarith only [hT,slabTime_pos S]
  have hu := mul_le_mul_of_nonneg_left (gain_long S ht') h₀
  rcases le_or_gt 1 (sep z v w u 0*(flowFactor S*cost T)) with hh|hh
  · exact (min_le_left _ _).trans (hh.trans hu)
  obtain ⟨P⟩ := split_flight hz hz₀ hv₀ (by linarith only [hT]) he hp hv
  exact (min_le_right _ _).trans ((P.end_sep hz hw ht' hh).trans hu)

lemma reversed (h : S.Symmetric) (hz : Motion S.c d z v) (T : ℝ) :
    Motion S.c (-(d+T)) (fun s => z (T-s)) (fun s => -v (T-s)) := by
  refine ⟨fun s => ((hz.dz (T-s)).comp_const_sub T s),fun s => ?_⟩
  refine ((hz.dv (T-s)).comp_const_sub T s).neg.congr_deriv ?_
  have he : S.c (-(d+T)+s) = S.c (d+(T-s)) := by
    rw [← h.even (d+(T-s))]
    congr 1
    ring
  rw [he]
  ring

lemma back_bound (h : S.Symmetric) (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    (ht : 0 < T) (hz₀ : z 0 = 0) (hv₀ : 0 < v 0)
    (he : z T = 0) (hp : ∀ t ∈ Ioo 0 T, 0 < z t) (hv : v T < 0) :
    min 1 (sep z v w u 0) ≤ min 1 (sep z v w u T)*gain S T := by
  have hh := end_bound (reversed h hz T) (reversed h hw T) ht
    (by simpa only [sub_zero] using he)
    (by simpa only [sub_zero,neg_pos] using hv)
    (by simpa only [sub_self] using hz₀)
    (fun s hs => hp (T-s) ⟨sub_pos.mpr hs.2,sub_lt_self T hs.1⟩)
    (by simpa only [sub_self,neg_lt_zero] using hv₀)
  simpa only [sep,sub_zero,sub_self,Prod.dist_eq,dist_neg_neg] using hh

def distance (S : System) (d : ℝ) (p q : Start) :=
  min 1 (dist (S.stateAt d p) (S.stateAt d q))

lemma one_back (h : S.Symmetric) (hp : Returns S.Z p) (q : Start) :
    distance S p.1.1 p q ≤ distance S (S.land p).1.1 p q * gain S (returnTime S.Z p) := by
  obtain ⟨ht,he,hp',hv⟩ := S.launch.spec hp
  have hh := back_bound h (S.motion p) (sync_motion S p q) ht
    (Z_zero S p) (S.launch.pos p) he hp' hv
  rw [land_date hp]
  change min 1 (dist (S.Z p (p.1.1-p.1.1),S.W p (p.1.1-p.1.1))
    (S.Z q (p.1.1-q.1.1),S.W q (p.1.1-q.1.1))) ≤
    min 1 (dist (S.Z p (p.1.1+returnTime S.Z p-p.1.1),S.W p (p.1.1+returnTime S.Z p-p.1.1))
      (S.Z q (p.1.1+returnTime S.Z p-q.1.1),S.W q (p.1.1+returnTime S.Z p-q.1.1))) * _
  simpa only [sep,sub_self,add_zero,add_sub_cancel_left,
    show p.1.1+returnTime S.Z p-q.1.1=p.1.1-q.1.1+returnTime S.Z p by ring] using hh

end ThreeBody.SitnikovSize.RareFlight

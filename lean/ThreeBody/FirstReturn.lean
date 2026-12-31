import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The first return time of a family of scalar motions

`Z p` starts at `0` with positive speed `W p 0` and never touches `0` with speed `0`.  Then the
set of parameters whose motion comes back is open, the return time is continuous on it, and the
return time tends to infinity at the parameters whose motion does not come back.
-/

open Set Filter Topology

namespace ThreeBody

/-- A family of scalar motions launched upwards from `0`, crossing `0` transversally. -/
structure Launch {Λ : Type*} [TopologicalSpace Λ] (Z W : Λ → ℝ → ℝ) : Prop where
  zero : ∀ p, Z p 0 = 0
  pos : ∀ p, 0 < W p 0
  deriv : ∀ p s, HasDerivAt (Z p) (W p s) s
  contZ : Continuous fun q : Λ × ℝ => Z q.1 q.2
  contW : Continuous fun q : Λ × ℝ => W q.1 q.2
  transversal : ∀ p s, Z p s = 0 → W p s ≠ 0

variable {Λ : Type*} {Z W : Λ → ℝ → ℝ} {p : Λ}

/-- The motion `p` comes back to `0`. -/
def Returns (Z : Λ → ℝ → ℝ) (p : Λ) : Prop := ∃ s, 0 < s ∧ Z p s ≤ 0

/-- The first time at which the motion `p` is back at `0`. -/
noncomputable def returnTime (Z : Λ → ℝ → ℝ) (p : Λ) : ℝ := sInf {s | 0 < s ∧ Z p s ≤ 0}

lemma returnTime_le {s : ℝ} (hs : 0 < s) (h : Z p s ≤ 0) : returnTime Z p ≤ s :=
  csInf_le ⟨0, fun _ hx => hx.1.le⟩ ⟨hs, h⟩

namespace Launch

variable [TopologicalSpace Λ]

lemma continuous_right (h : Launch Z W) (p : Λ) : Continuous (Z p) :=
  h.contZ.comp (by fun_prop : Continuous fun s : ℝ => (p, s))

lemma continuous_right' (h : Launch Z W) (p : Λ) : Continuous (W p) :=
  h.contW.comp (by fun_prop : Continuous fun s : ℝ => (p, s))

lemma strictMonoOn (h : Launch Z W) {a b : ℝ} (hW : ∀ s ∈ Icc a b, 0 < W p s) :
    StrictMonoOn (Z p) (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) (h.continuous_right p).continuousOn fun s hs => by
    rw [(h.deriv p s).deriv]; exact hW s (interior_subset hs)

lemma strictAntiOn (h : Launch Z W) {a b : ℝ} (hW : ∀ s ∈ Icc a b, W p s < 0) :
    StrictAntiOn (Z p) (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b) (h.continuous_right p).continuousOn fun s hs => by
    rw [(h.deriv p s).deriv]; exact hW s (interior_subset hs)

/-- The first moments of the motion are above `0`, uniformly near `p`. -/
lemma early (h : Launch Z W) (p : Λ) : ∃ ε > 0, ∀ᶠ q in 𝓝 p, ∀ s ∈ Ioc 0 ε, 0 < Z q s := by
  have h1 : ∀ᶠ q in 𝓝 (p, (0 : ℝ)), 0 < W q.1 q.2 :=
    h.contW.continuousAt.eventually (lt_mem_nhds (h.pos p))
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨A, hA, B, hB, hAB⟩ := h1
  obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff.mp hB
  refine ⟨ε / 2, by positivity, hA.mono fun q hq s hs => ?_⟩
  have hm : StrictMonoOn (Z q) (Icc 0 s) := h.strictMonoOn fun t ht => hAB hq (hεB (by
    rw [dist_zero_right, Real.norm_of_nonneg ht.1]; linarith [ht.2, hs.2]))
  simpa [h.zero] using hm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1

/-- Being above `0` during `(0, t]` is an open condition. -/
lemma eventually_pos (h : Launch Z W) {t : ℝ} (hp : ∀ s ∈ Ioc 0 t, 0 < Z p s) :
    ∀ᶠ q in 𝓝 p, ∀ s ∈ Ioc 0 t, 0 < Z q s := by
  obtain ⟨ε, hε, hev⟩ := h.early p
  have h2 : ∀ᶠ q in 𝓝 p, ∀ s ∈ Icc ε t, 0 < Z q s := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    exact h.contZ.continuousAt.eventually (lt_mem_nhds (hp s ⟨hε.trans_le hs.1, hs.2⟩))
  filter_upwards [hev, h2] with q hq1 hq2 s hs
  rcases le_total s ε with hsε | hsε
  · exact hq1 s ⟨hs.1, hsε⟩
  · exact hq2 s ⟨hsε, hs.2⟩

/-- What happens at the first return. -/
theorem spec (h : Launch Z W) (hp : Returns Z p) :
    0 < returnTime Z p ∧ Z p (returnTime Z p) = 0 ∧
      (∀ s ∈ Ioo 0 (returnTime Z p), 0 < Z p s) ∧ W p (returnTime Z p) < 0 := by
  obtain ⟨ε, hε, hev⟩ := h.early p
  have hε' := hev.self_of_nhds
  set τ := returnTime Z p with hτ
  have hS : {s | 0 < s ∧ Z p s ≤ 0} = Ici ε ∩ Z p ⁻¹' Iic 0 := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hcon
      exact absurd (hε' s ⟨h1, (not_le.mp hcon).le⟩) (not_lt.mpr h2)
    · rintro ⟨h1, h2⟩
      exact ⟨hε.trans_le h1, h2⟩
  have hclosed : IsClosed {s | 0 < s ∧ Z p s ≤ 0} := by
    rw [hS]; exact isClosed_Ici.inter (isClosed_Iic.preimage (h.continuous_right p))
  have hmem : τ ∈ {s | 0 < s ∧ Z p s ≤ 0} :=
    hclosed.csInf_mem hp ⟨0, fun _ hx => hx.1.le⟩
  have hbefore : ∀ s ∈ Ioo 0 τ, 0 < Z p s := fun s hs => by
    by_contra hcon
    exact absurd (returnTime_le hs.1 (not_lt.mp hcon)) (not_le.mpr hs.2)
  have hzero : Z p τ = 0 := by
    refine le_antisymm hmem.2 ?_
    refine ge_of_tendsto ((h.continuous_right p).continuousWithinAt (s := Iio τ) (x := τ)) ?_
    filter_upwards [Ioo_mem_nhdsLT hmem.1] with s hs using (hbefore s hs).le
  refine ⟨hmem.1, hzero, hbefore, ?_⟩
  by_contra hcon
  have hW : 0 < W p τ := lt_of_le_of_ne (not_lt.mp hcon) (h.transversal p τ hzero).symm
  have h1 := (h.continuous_right' p).continuousAt.eventually (lt_mem_nhds hW)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h1
  set s := max (τ / 2) (τ - δ / 2)
  have hs1 : s < τ := max_lt (by linarith [hmem.1]) (by linarith)
  have hs2 : 0 < s := lt_of_lt_of_le (by linarith [hmem.1]) (le_max_left _ _)
  have hm : StrictMonoOn (Z p) (Icc s τ) := h.strictMonoOn fun t ht => hball (by
    rw [Real.dist_eq, abs_lt]
    have := le_max_right (τ / 2) (τ - δ / 2)
    constructor <;> linarith [ht.1, ht.2])
  have h2 := hm ⟨le_rfl, hs1.le⟩ ⟨hs1.le, le_rfl⟩ hs1
  rw [hzero] at h2
  exact absurd (hbefore s ⟨hs2, hs1⟩) (not_lt.mpr h2.le)

/-- Nearby motions come back, and not much later. -/
theorem eventually_returnTime_lt (h : Launch Z W) (hp : Returns Z p) {t : ℝ}
    (ht : returnTime Z p < t) : ∀ᶠ q in 𝓝 p, Returns Z q ∧ returnTime Z q < t := by
  obtain ⟨h1, h2, -, h4⟩ := h.spec hp
  set τ := returnTime Z p
  have h5 := (h.continuous_right' p).continuousAt.eventually (gt_mem_nhds h4)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h5
  set s := min ((τ + t) / 2) (τ + δ / 2)
  have hs1 : τ < s := lt_min (by linarith) (by linarith)
  have hs2 : s < t := (min_le_left _ _).trans_lt (by linarith)
  have hm : StrictAntiOn (Z p) (Icc τ s) := h.strictAntiOn fun x hx => hball (by
    rw [Real.dist_eq, abs_lt]
    have := min_le_right ((τ + t) / 2) (τ + δ / 2)
    constructor <;> linarith [hx.1, hx.2])
  have h6 := hm ⟨le_rfl, hs1.le⟩ ⟨hs1.le, le_rfl⟩ hs1
  rw [h2] at h6
  have h7 : ∀ᶠ q in 𝓝 p, Z q s < 0 := by
    have hc : Continuous fun q => Z q s := h.contZ.comp (by fun_prop : Continuous fun q => (q, s))
    exact hc.continuousAt.eventually (gt_mem_nhds h6)
  filter_upwards [h7] with q hq
  have hs0 : 0 < s := h1.trans hs1
  exact ⟨⟨s, hs0, hq.le⟩, (returnTime_le hs0 hq.le).trans_lt hs2⟩

/-- Nearby motions do not come back much earlier. -/
theorem eventually_lt_returnTime (h : Launch Z W) {t : ℝ} (hp : ∀ s ∈ Ioc 0 t, 0 < Z p s) :
    ∀ᶠ q in 𝓝 p, Returns Z q → t < returnTime Z q := by
  filter_upwards [h.eventually_pos hp] with q hq hr
  obtain ⟨h1, h2, -, -⟩ := h.spec hr
  by_contra hcon
  exact absurd (hq _ ⟨h1, not_lt.mp hcon⟩) (by rw [h2]; exact lt_irrefl 0)

lemma isOpen_returns (h : Launch Z W) : IsOpen {p | Returns Z p} :=
  isOpen_iff_mem_nhds.mpr fun _ hp =>
    (h.eventually_returnTime_lt hp (lt_add_one _)).mono fun _ hq => hq.1

/-- The return time is continuous where it is defined. -/
theorem continuousAt_returnTime (h : Launch Z W) (hp : Returns Z p) :
    ContinuousAt (returnTime Z) p := by
  obtain ⟨h1, -, h3, -⟩ := h.spec hp
  have hret : ∀ᶠ q in 𝓝 p, Returns Z q := h.isOpen_returns.mem_nhds hp
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb =>
    (h.eventually_returnTime_lt hp hb).mono fun _ hq => hq.2⟩
  filter_upwards [hret, h.eventually_lt_returnTime (p := p) (t := a)
    fun s hs => h3 s ⟨hs.1, hs.2.trans_lt ha⟩] with q hq1 hq2 using hq2 hq1

end Launch

end ThreeBody

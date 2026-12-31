import ThreeBody.SitnikovBoundary.EscapeStatistics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximal oscillation of physical-time averages

Use the ordinary time integral in the inertial coordinate, without
reparametrisation by crossings. The same residual set works for all
finite saturation levels of both observables.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

open MeasureTheory

/-- Average with respect to the physical time variable. -/
def mean (f : ℝ → ℝ) (T : ℝ) : ℝ := (∫ t in (0 : ℝ)..T, f t) / T

/-- All subsequential limits at arbitrarily late real times. -/
def cluster (f : ℝ → ℝ) : Set ℝ :=
  {c | ∀ ε > 0, ∃ᶠ T in atTop, |f T - c| < ε}

lemma mean_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (mean f) (Ioi 0) := by
  have hc : Continuous fun b => ∫ t in (0 : ℝ)..b, f t :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  exact hc.continuousOn.div continuous_id.continuousOn fun t ht => ne_of_gt ht

lemma cluster_interval {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a b : ℝ}
    (ha : a ∈ cluster f) (hb : b ∈ cluster f) : Icc a b ⊆ cluster f := by
  intro c hc
  rcases hc.1.eq_or_lt with he | h₁
  · exact he ▸ ha
  rcases hc.2.eq_or_lt with he | h₂
  · exact he.symm ▸ hb
  intro ε hε
  refine frequently_atTop.mpr fun M => ?_
  obtain ⟨x, hx, hx'⟩ := frequently_atTop.mp (ha _ (sub_pos.mpr h₁)) (max M 1)
  obtain ⟨y, hy, hy'⟩ := frequently_atTop.mp (hb _ (sub_pos.mpr h₂)) x
  have hcx : f x < c := by linarith [(abs_lt.mp hx').2]
  have hcy : c < f y := by linarith [(abs_lt.mp hy').1]
  have hx0 : 0 < x := by linarith [(le_max_right M 1).trans hx]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hy
    (hf.mono (show Icc x y ⊆ Ioi 0 from fun _ h => hx0.trans_le h.1)) ⟨hcx.le, hcy.le⟩
  exact ⟨t, ((le_max_left _ _).trans hx).trans ht.1, by rwa [he, sub_self, abs_zero]⟩

lemma cluster_bounds {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (h : ∀ t, f t ∈ Icc a b) : cluster (mean f) ⊆ Icc a b := by
  intro c hc
  have hmean (T : ℝ) (hT : 0 < T) : mean f T ∈ Icc a b := by
    have hl := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (intervalIntegrable_const (c := a)) (hf.intervalIntegrable _ _) (fun t _ => (h t).1)
    have hu := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (hf.intervalIntegrable _ _) (intervalIntegrable_const (c := b)) (fun t _ => (h t).2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hl hu
    exact ⟨(le_div_iff₀ hT).mpr hl, (div_le_iff₀ hT).mpr hu⟩
  constructor
  · by_contra! h'
    obtain ⟨T, ht, ht'⟩ := ((hc _ (sub_pos.mpr h')).and_eventually (eventually_gt_atTop 0)).exists
    linarith [(hmean T ht').1, (abs_lt.mp ht).2]
  · by_contra! h'
    obtain ⟨T, ht, ht'⟩ := ((hc _ (sub_pos.mpr h')).and_eventually (eventually_gt_atTop 0)).exists
    linarith [(hmean T ht').2, (abs_lt.mp ht).1]

lemma mean_near_on_window {f : ℝ → ℝ} (hf : Continuous f) {B c ε x : ℝ}
    (hb : ∀ t, |f t| ≤ B) (hε : 0 < ε) (hx : 1 < x) (hsize : B + |c| < ε / 2 * x)
    (hw : ∀ t ∈ Icc x (x ^ 2), |f t - c| ≤ ε / 2) :
    |mean f (x ^ 2) - c| < ε := by
  have hx₀ : 0 < x := by linarith
  have hx₂ : x ≤ x ^ 2 := by nlinarith
  let u := fun t => f t - c
  have hu : Continuous u := hf.sub continuous_const
  have hhead : |∫ t in (0 : ℝ)..x, u t| ≤ (B + |c|) * x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := x) (f := u) (C := B + |c|) fun t _ =>
      (norm_sub_le _ _).trans (add_le_add_left (show ‖f t‖ ≤ B from hb t) _)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_pos hx₀] at h
  have htail : |∫ t in x..x^2, u t| ≤ ε / 2 * (x^2 - x) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x) (b := x^2) (f := u) (C := ε / 2) fun t ht => by
        rw [uIoc_of_le hx₂] at ht
        exact hw t (Ioc_subset_Icc_self ht)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx₂)] at h
  have htotal : |∫ t in (0 : ℝ)..x^2, u t| < ε * x ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hu.intervalIntegrable 0 x) (hu.intervalIntegrable x _)]
    refine (abs_add_le _ _).trans_lt ((add_le_add hhead htail).trans_lt ?_)
    nlinarith [mul_lt_mul_of_pos_right hsize hx₀]
  have he : mean f (x^2) - c = (∫ t in (0 : ℝ)..x^2, u t) / x^2 := by
    unfold mean u
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  rw [he, abs_div, abs_of_pos (sq_pos_of_pos hx₀)]
  exact (div_lt_iff₀ (sq_pos_of_pos hx₀)).mpr htotal

def squareEnd (n : ℕ) := (n : ℝ)^2

/-- A signal near c on arbitrarily late square windows forces c to be
a cluster value of the full time average starting at time zero. -/
lemma cluster_of_windows {f : ℝ → ℝ} (hf : Continuous f) {B c : ℝ} (hb : ∀ t, |f t| ≤ B)
    (hw : ∀ ε > 0, ∃ᶠ n : ℕ in atTop, ∀ t ∈ Icc (n : ℝ) (squareEnd n), |f t - c| ≤ ε) :
    c ∈ cluster (mean f) := by
  intro ε hε
  refine frequently_atTop.mpr fun T => ?_
  have hε' : 0 < ε / 2 := by positivity
  obtain ⟨n, hn, h1, h2, h3⟩ := ((hw _ hε').and_eventually
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((B + |c|)/(ε/2)))).and
        (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop T))))).exists
  have hsize : B + |c| < ε / 2 * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε').mp h2
  exact ⟨(n : ℝ)^2, by nlinarith, mean_near_on_window hf hb hε h1 hsize hn⟩

/-- A value approximated uniformly on the core, or at one of the two ends
as height diverges and velocity vanishes. -/
def regimeValue (C : ℝ) (φ : ℝ × ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, (∀ x ∈ core C, |φ x - c| ≤ ε) ∨
    ∃ R δ : ℝ, 0 < δ ∧ ((∀ x ∈ upperEnd R δ, |φ x - c| ≤ ε) ∨
                        (∀ x ∈ lowerEnd R δ, |φ x - c| ≤ ε))

def signalMean (u : ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℝ) :=
  mean (φ ∘ u)

def timeMean (S : System) (p : Start) (φ : ℝ × ℝ → ℝ) :=
  signalMean (trajectory S p) φ

variable {u : ℝ → ℝ × ℝ} (hu : Continuous u)

include hu in
lemma cluster_of_regime {C : ℝ} (h : signalRegimes u C univ squareEnd)
    {φ : ℝ × ℝ → ℝ} (hf : Continuous φ) {B c : ℝ} (hb : ∀ x, |φ x| ≤ B)
    (hv : regimeValue C φ c) : c ∈ cluster (signalMean u φ) := by
  refine cluster_of_windows (hf.comp hu) (fun t => hb _) fun ε hε => ?_
  have step {V : Set (ℝ × ℝ)} (hvis : signalVisits u V univ squareEnd)
      (hap : ∀ x ∈ V, |φ x - c| ≤ ε) :
      ∃ᶠ n : ℕ in atTop, ∀ t ∈ Icc (n : ℝ) (squareEnd n),
        |(φ ∘ u) t - c| ≤ ε :=
    hvis.mono fun _ hn t ht => hap _ (hn.2 _ ht)
  rcases hv ε hε with hc | ⟨R, δ, hδ, he | he⟩
  · exact step h.1 hc
  · exact step (h.2 R δ hδ).1 he
  · exact step (h.2 R δ hδ).2 he

include hu in
/-- Scalar observables attaining both ends of their range through these
regimes have every value in that range as a physical-time average limit. -/
theorem maximal_cluster {C : ℝ} (h : signalRegimes u C univ squareEnd)
    {φ : ℝ × ℝ → ℝ} (hf : Continuous φ) {a b : ℝ} (hr : ∀ x, φ x ∈ Icc a b)
    (ha : regimeValue C φ a) (hb : regimeValue C φ b) :
    cluster (signalMean u φ) = Icc a b := by
  have hc := hf.comp hu
  have hbound (x : ℝ × ℝ) : |φ x| ≤ max (-a) b := abs_le.mpr
    ⟨by linarith [(hr x).1, le_max_left (-a) b], (hr x).2.trans (le_max_right _ _)⟩
  exact subset_antisymm (cluster_bounds hc (fun _ => hr _))
    (cluster_interval (mean_continuous hc) (cluster_of_regime hu h hf hbound ha)
      (cluster_of_regime hu h hf hbound hb))

/-- Height divided by the saturation scale, clipped to [-1,1]. -/
def clippedHeight (D : ℝ) (x : ℝ × ℝ) : ℝ := max (-1) (min 1 (x.1 / D))

/-- Zero in the central band, one outside the enlarged band and linear
in the intervening unit of distance. The two signs are identified. -/
def farFromPlane (D : ℝ) (x : ℝ × ℝ) : ℝ := max 0 (min 1 (|x.1| - D))

include hu in
theorem signed_statistics {C : ℝ} (h : signalRegimes u C univ squareEnd) {D : ℝ} (hD : 0 < D) :
    cluster (signalMean u (clippedHeight D)) = Icc (-1) 1 := by
  refine maximal_cluster hu h (by unfold clippedHeight; fun_prop)
    (fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩) ?_ ?_
  · intro ε hε
    refine Or.inr ⟨D, 1, one_pos, Or.inr fun x hx => ?_⟩
    have hu : x.1 < -D := hx.1
    have hl : x.1 / D ≤ -1 := (div_le_iff₀ hD).mpr (by linarith)
    rw [clippedHeight, max_eq_left ((min_le_right _ _).trans hl), sub_self, abs_zero]
    exact hε.le
  · intro ε hε
    refine Or.inr ⟨D, 1, one_pos, Or.inl fun x hx => ?_⟩
    have hu : D < x.1 := hx.1
    have hl : 1 ≤ x.1 / D := (le_div_iff₀ hD).mpr (by linarith)
    rw [clippedHeight, min_eq_left hl, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), sub_self, abs_zero]
    exact hε.le

include hu in
theorem unsigned_statistics {C : ℝ} (h : signalRegimes u C univ squareEnd) {D : ℝ} (hD : C ≤ D) :
    cluster (signalMean u (farFromPlane D)) = Icc 0 1 := by
  refine maximal_cluster hu h (by unfold farFromPlane; fun_prop)
    (fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) ?_ ?_
  · intro ε hε
    refine Or.inl fun x hx => ?_
    have hl : |x.1| - D ≤ 0 := sub_nonpos.mpr ((abs_lt.mpr hx.1).le.trans hD)
    rw [farFromPlane, max_eq_left ((min_le_right _ _).trans hl), sub_self, abs_zero]
    exact hε.le
  · intro ε hε
    refine Or.inr ⟨D+1, 1, one_pos, Or.inl fun x hx => ?_⟩
    have hu : D+1 < x.1 := hx.1
    have hl : 1 ≤ |x.1| - D := by linarith [le_abs_self x.1]
    rw [farFromPlane, min_eq_left hl, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), sub_self, abs_zero]
    exact hε.le

/-- A single launch satisfies the conclusion at every scale simultaneously. -/
def historic (S : System) (C : ℝ) (p : Start) : Prop :=
  p ∈ S.oscillatory ∧
  (∀ D > 0, cluster (timeMean S p (clippedHeight D)) = Icc (-1) 1) ∧
  (∀ D ≥ C, cluster (timeMean S p (farFromPlane D)) = Icc 0 1)

variable (g : S.Gates) (H : S.Symmetric)

include g H in
/-- Maximal historic behaviour in physical time is residual and dense
relative to the full common boundary. -/
theorem residual_historic :
    ∃ C > 0, (∀ᶠ p : Edge S in residual (Edge S), historic S C p.1) ∧
      Dense {p : Edge S | historic S C p.1} := by
  obtain ⟨C, hC, h⟩ := residual_regimes g H
  have hr : ∀ᶠ p : Edge S in residual (Edge S), historic S C p.1 := by
    filter_upwards [h (A := fun _ : Unit => univ) (fun _ => Set.infinite_univ)
      (fun _ => squareEnd)] with p hp
    have hc : Continuous (trajectory S p.1) :=
      (continuous_trajectory S).comp (continuous_const.prodMk continuous_id)
    exact ⟨hp.1, fun _ hd => signed_statistics hc (hp.2 ()) hd,
      fun _ hd => unsigned_statistics hc (hp.2 ()) hd⟩
  let := baire_edge S
  exact ⟨C, hC, hr, dense_of_mem_residual hr⟩

end ThreeBody.Sitnikov.EscapeStrata

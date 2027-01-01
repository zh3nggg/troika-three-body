import ThreeBody.SitnikovSize.RareFlightZeros

/-!
Comparison between the regularized scale and the usual double
logarithm, including bounded shifts of the observation date. The
extended nonnegative real liminf also handles faster crossing rates.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking
open scoped ENNReal

def frequency (S : System) (d : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun T => ENNReal.ofReal ((count S d x T:ℝ)/Real.log (Real.log T))) atTop

def Low (S : System) (d : ℝ) (x : ℝ × ℝ) (l : ℝ) :=
  ∀ u : ℝ, l < u → ∃ᶠ T : ℝ in atTop, (count S d x T:ℝ) ≤ u * Real.log (Real.log T)

variable {S : System} {d a b u v l : ℝ} {x : ℝ × ℝ}

theorem frequency_le_iff (hl : 0 ≤ l) : frequency S d x ≤ ENNReal.ofReal l ↔ Low S d x l := by
  have hh : ∀ᶠ T : ℝ in atTop, 0 < Real.log (Real.log T) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_gt_atTop 0)
  rw [frequency,liminf_le_iff']
  constructor
  · intro hf u hu
    have hu' := hl.trans_lt hu
    exact ((hf _ ((ENNReal.ofReal_lt_ofReal_iff hu').mpr hu)).and_eventually hh).mono
      (fun _ he => (div_le_iff₀ he.2).mp ((ENNReal.ofReal_le_ofReal_iff hu'.le).mp he.1))
  · intro h y hy
    obtain ⟨u,hu,hu',huy⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
    have he : l < u := lt_of_not_ge (fun h => hu'.not_ge (ENNReal.ofReal_le_ofReal h))
    exact ((h u he).and_eventually hh).mono (fun _ ht =>
      (ENNReal.ofReal_le_ofReal ((div_le_iff₀ ht.2).mpr ht.1)).trans huy.le)

lemma gauge_vs_log (hu : 1 ≤ u) (hv : 0 ≤ v) (hh : 1 ≤ Real.log u) (he : v ≤ 2*u) :
    gauge v ≤ Real.log (Real.log u)+6 := by
  have hu₀ := zero_lt_one.trans_le hu
  have h₁ := Real.log_le_log (by positivity : 0 < v+1) (show v+1 ≤ 4*u by linarith only [hu,he])
  rw [Real.log_mul (by norm_num) hu₀.ne'] at h₁
  have h₂ : LogTrack.ell v + 1 ≤ 6*Real.log u := by
    unfold LogTrack.ell
    linarith only [h₁,hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have h₃ := Real.log_le_log (by linarith only [LogTrack.ell_ge hv] : 0 < LogTrack.ell v + 1) h₂
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hh).ne'] at h₃
  change 1 + Real.log (LogTrack.ell v + 1) ≤ _
  linarith only [h₃,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

lemma log_vs_gauge (hu : 1 ≤ u) (hv : 1 < v) (he : v ≤ 2*u) :
    Real.log (Real.log v) ≤ gauge u+1 := by
  have h₀ := zero_lt_one.trans_le hu
  have h₁ := Real.log_le_log (zero_lt_one.trans hv) he
  rw [Real.log_mul (by norm_num) h₀.ne'] at h₁
  have h₂ : Real.log v ≤ LogTrack.ell u+1 := by
    unfold LogTrack.ell
    linarith only [h₁,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      Real.log_le_log h₀ (show u ≤ u+1 by linarith)]
  have h₃ := Real.log_le_log (Real.log_pos hv) h₂
  change _ ≤ 1 + Real.log (LogTrack.ell u + 1) + 1
  linarith only [h₃]

lemma compare_gauges (a : ℝ) : ∀ᶠ T : ℝ in atTop,
    1 ≤ T ∧ gauge T ≤ Real.log (Real.log (a+T))+6 ∧
    Real.log (Real.log (a+T)) ≤ gauge T+1 := by
  have ht := tendsto_atTop_add_const_left _ a (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop a,eventually_ge_atTop (-2*a),
    ht.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with T hh hl hu h₀ h₁
  change 1 < a+T at h₀
  exact ⟨hh,gauge_vs_log h₀.le (zero_le_one.trans hh) h₁ (by linarith only [hu]),
    log_vs_gauge hh h₀ (by linarith only [hl])⟩

end ThreeBody.SitnikovSize.RareFlight

import ThreeBody.SitnikovMeasureStep
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Liouville's theorem for the Sitnikov equation

The evolution from one date to another preserves the area `dz dv` of the plane of states.  The
splitting scheme preserves the area exactly and converges to the evolution uniformly on compact
sets, and the area of a compact set is the limit of the areas of its thickenings.
-/

open Set Filter Topology Real MeasureTheory

namespace ThreeBody.Sitnikov

namespace System

variable (S : System)

/-- `n` steps of length `h`, the first one at the date `d`. -/
noncomputable def scheme (d h : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0 => id
  | n + 1 => S.step (d + n * h) h ∘ scheme d h n

lemma measurePreserving_scheme (d h : ℝ) (n : ℕ) :
    MeasurePreserving (S.scheme d h n) (volume : Measure (ℝ × ℝ)) volume := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (S.measurePreserving_step _ _).comp ih

lemma abs_scheme_speed_le (d h : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    |(S.scheme d h n x).2| ≤ |x.2| + 1 / S.m * (n * |h|) := by
  induction n with
  | zero => simp [scheme]
  | succ n ih =>
    have := S.abs_step_speed_le (d + n * h) h (S.scheme d h n x)
    have h1 : 1 / S.m * (((n + 1 : ℕ) : ℝ) * |h|) = 1 / S.m * (n * |h|) + 1 / S.m * |h| := by
      push_cast; ring
    have h2 : S.scheme d h (n + 1) x = S.step (d + n * h) h (S.scheme d h n x) := rfl
    rw [h1, h2]
    linarith

/-- **The global error of the scheme.** -/
lemma dist_scheme_le (d : ℝ) {h R : ℝ} (hh : |h| ≤ 1) {x : ℝ × ℝ} (n : ℕ)
    (hx : |x.2| + 1 / S.m * (n * |h|) ≤ R) :
    dist (S.scheme d h n x) (S.state d x (n * h)) ≤
      n * exp (S.rate * (n * |h|)) * (S.stepConst R * h ^ 2) := by
  have hm := S.m_pos
  induction n with
  | zero => simp [scheme]
  | succ n ih =>
    have h0 : 0 ≤ 1 / S.m * |h| := by positivity
    have h1 : 1 / S.m * (((n + 1 : ℕ) : ℝ) * |h|) = 1 / S.m * (n * |h|) + 1 / S.m * |h| := by
      push_cast; ring
    rw [h1] at hx
    have hx' : |x.2| + 1 / S.m * (n * |h|) ≤ R := by linarith
    have hR : 0 ≤ R := le_trans (by positivity) hx'
    set y := S.scheme d h n x with hy
    set x' := S.state d x (n * h) with hx'def
    have h2 : S.state d x (((n + 1 : ℕ) : ℝ) * h) = S.state (d + n * h) x' h := by
      rw [hx'def, ← S.state_add]; congr 1; push_cast; ring
    have h3 : S.scheme d h (n + 1) x = S.step (d + n * h) h y := rfl
    have h4 := S.dist_step_le (d + n * h) hh ((S.abs_scheme_speed_le d h n x).trans hx')
    have h5 := S.dist_state_le (d + n * h) y x' h
    have h6 : exp (S.rate * (n * |h|)) * exp (S.rate * |h|)
        = exp (S.rate * (((n + 1 : ℕ) : ℝ) * |h|)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have h7 : 1 ≤ exp (S.rate * (((n + 1 : ℕ) : ℝ) * |h|)) :=
      one_le_exp (by have := S.rate_pos; positivity)
    have hC : 0 ≤ S.stepConst R * h ^ 2 := mul_nonneg (S.stepConst_nonneg hR) (sq_nonneg _)
    rw [h2, h3]
    calc dist (S.step (d + n * h) h y) (S.state (d + n * h) x' h)
        ≤ dist (S.step (d + n * h) h y) (S.state (d + n * h) y h)
          + dist (S.state (d + n * h) y h) (S.state (d + n * h) x' h) := dist_triangle _ _ _
      _ ≤ S.stepConst R * h ^ 2 + (n * exp (S.rate * (n * |h|)) * (S.stepConst R * h ^ 2))
          * exp (S.rate * |h|) :=
          add_le_add h4 (h5.trans (mul_le_mul_of_nonneg_right (ih hx') (exp_pos _).le))
      _ = S.stepConst R * h ^ 2 + n * (exp (S.rate * (((n + 1 : ℕ) : ℝ) * |h|))
          * (S.stepConst R * h ^ 2)) := by rw [← h6]; ring
      _ ≤ exp (S.rate * (((n + 1 : ℕ) : ℝ) * |h|)) * (S.stepConst R * h ^ 2)
          + n * (exp (S.rate * (((n + 1 : ℕ) : ℝ) * |h|)) * (S.stepConst R * h ^ 2)) :=
          add_le_add (le_mul_of_one_le_left hC h7) le_rfl
      _ = _ := by push_cast; ring

/-- The evolution does not decrease the area of a compact set. -/
theorem volume_le_image_state (d s : ℝ) {C : Set (ℝ × ℝ)} (hC : IsCompact C) :
    volume C ≤ volume ((fun x => S.state d x s) '' C) := by
  have hm := S.m_pos
  obtain ⟨R₀, hR₀⟩ := hC.exists_bound_of_continuousOn (f := fun x : ℝ × ℝ => x.2)
    continuous_snd.continuousOn
  set Φ := fun x => S.state d x s with hΦ
  have hΦC : IsCompact (Φ '' C) := hC.image (S.continuous_state_left d s)
  set A : ℝ := exp (S.rate * |s|) * (S.stepConst (R₀ + 1 / S.m * |s|) * s ^ 2) with hA
  have h1 : Tendsto (fun N : ℕ => A / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat A
  have h2 := (tendsto_measure_cthickening_of_isCompact (μ := volume) hΦC).comp h1
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈|s|⌉₊] with N hN hNs
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNs' : |s| ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNs)
  have hh : |s / N| ≤ 1 := by
    rw [abs_div, abs_of_pos hN0]; exact (div_le_one hN0).mpr hNs'
  have hNh : (N : ℝ) * |s / N| = |s| := by
    rw [abs_div, abs_of_pos hN0]; field_simp
  have hNh' : (N : ℝ) * (s / N) = s := by field_simp
  have hsub : C ⊆ S.scheme d (s / N) N ⁻¹' Metric.cthickening (A / N) (Φ '' C) := by
    intro x hx
    refine Metric.mem_cthickening_of_dist_le _ (Φ x) _ _ (mem_image_of_mem _ hx) ?_
    have h3 := S.dist_scheme_le d hh (x := x) (R := R₀ + 1 / S.m * |s|) N (by
      rw [hNh]; have := hR₀ x hx; rw [Real.norm_eq_abs] at this; linarith)
    rw [hNh, hNh'] at h3
    refine h3.trans (le_of_eq ?_)
    rw [hA]; field_simp
  calc volume C ≤ volume (S.scheme d (s / N) N ⁻¹' Metric.cthickening (A / N) (Φ '' C)) :=
        measure_mono hsub
    _ = volume (Metric.cthickening (A / N) (Φ '' C)) :=
        (S.measurePreserving_scheme d (s / N) N).measure_preimage
          Metric.isClosed_cthickening.measurableSet.nullMeasurableSet

/-- **Liouville's theorem.**  The evolution from the date `d` to the date `d + s` preserves the
area of the plane of states. -/
theorem measurePreserving_state (d s : ℝ) :
    MeasurePreserving (fun x => S.state d x s) (volume : Measure (ℝ × ℝ)) volume := by
  have hc := S.continuous_state_left d s
  refine ⟨hc.measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hc.measurable hA]
  refine le_antisymm ?_ ?_
  · rw [(hc.measurable hA).measure_eq_iSup_isCompact]
    refine iSup₂_le fun C hCA => iSup_le fun hC => ?_
    exact (S.volume_le_image_state d s hC).trans (measure_mono (image_subset_iff.mpr hCA))
  · rw [hA.measure_eq_iSup_isCompact]
    refine iSup₂_le fun C hCA => iSup_le fun hC => ?_
    refine (S.volume_le_image_state (d + s) (-s) hC).trans (measure_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    show S.state d (S.state (d + s) x (-s)) s ∈ A
    rw [S.state_neg']; exact hCA hx

end System

end ThreeBody.Sitnikov

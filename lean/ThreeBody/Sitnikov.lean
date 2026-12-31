import ThreeBody.SitnikovCompare
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Sitnikov problem is not rigid, for every eccentricity `0 < e < 1`

Units: total mass of the primaries `1`, relative semi-major axis `1`, period `2π`, pericentre
at time `0`.  The parabolic launch speed at phase `π/2` is strictly smaller than at `-π/2`.
As the past parabolic curve is the mirror image of the future one under `t ↦ -t`, the two
curves are different.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

/-- `E` is the eccentric anomaly: it solves Kepler's equation. -/
structure Kepler (e : ℝ) (E : ℝ → ℝ) : Prop where
  pos : 0 < e
  lt_one : e < 1
  eq : ∀ t, E t - e * sin (E t) = t

/-- Squared distance of each primary from the centre of mass. -/
noncomputable def dist2 (e : ℝ) (E : ℝ → ℝ) (t : ℝ) : ℝ := ((1 - e * cos (E t)) / 2) ^ 2

lemma hasDerivAt_kepler (e x : ℝ) :
    HasDerivAt (fun x => x - e * sin x) (1 - e * cos x) x :=
  (hasDerivAt_id x).sub ((hasDerivAt_sin x).const_mul e)

lemma e_cos_lt_one {e : ℝ} (h0 : 0 < e) (h1 : e < 1) (x : ℝ) : 0 < 1 - e * cos x := by
  nlinarith [cos_le_one x, neg_one_le_cos x]

lemma strictMono_kepler {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    StrictMono fun x => x - e * sin x :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_kepler e x).deriv]; exact e_cos_lt_one h0 h1 x

/-- Kepler's equation has a solution. -/
theorem exists_kepler {e : ℝ} (h0 : 0 < e) (h1 : e < 1) : ∃ E, Kepler e E := by
  have hc : Continuous fun x => x - e * sin x := by fun_prop
  have hs : Function.Surjective fun x => x - e * sin x := by
    refine hc.surjective ?_ ?_
    · refine tendsto_atTop_mono (f := fun x : ℝ => x + (-1)) (fun x => ?_)
        (tendsto_atTop_add_const_right _ _ tendsto_id)
      nlinarith [sin_le_one x, neg_one_le_sin x]
    · refine tendsto_atBot_mono (f := fun x : ℝ => x + 1) (fun x => ?_)
        (tendsto_atBot_add_const_right _ _ tendsto_id)
      nlinarith [sin_le_one x, neg_one_le_sin x]
  choose E hE using hs
  exact ⟨E, h0, h1, hE⟩

namespace Kepler

variable {e : ℝ} {E : ℝ → ℝ}

lemma apply_eq (K : Kepler e E) {x t : ℝ} (h : x - e * sin x = t) : E t = x :=
  (strictMono_kepler K.pos K.lt_one).injective ((K.eq t).trans h.symm)

lemma strictMono (K : Kepler e E) : StrictMono E := by
  intro s t hst
  by_contra hcon
  have := (strictMono_kepler K.pos K.lt_one).monotone (not_lt.mp hcon)
  simp only [K.eq] at this
  linarith

lemma continuous (K : Kepler e E) : Continuous E :=
  K.strictMono.monotone.continuous_of_surjective fun _ => ⟨_, K.apply_eq rfl⟩

lemma hasDerivAt (K : Kepler e E) (t : ℝ) : HasDerivAt E (1 - e * cos (E t))⁻¹ t :=
  HasDerivAt.of_local_left_inverse K.continuous.continuousAt (hasDerivAt_kepler e (E t))
    (e_cos_lt_one K.pos K.lt_one _).ne' (Eventually.of_forall K.eq)

lemma apply_neg (K : Kepler e E) (t : ℝ) : E (-t) = -E t :=
  K.apply_eq (by rw [sin_neg]; linarith [K.eq t])

lemma apply_two_pi_sub (K : Kepler e E) (t : ℝ) : E (2 * π - t) = 2 * π - E t :=
  K.apply_eq (by rw [sin_two_pi_sub]; linarith [K.eq t])

lemma apply_zero (K : Kepler e E) : E 0 = 0 := K.apply_eq (by simp)

lemma apply_pi (K : Kepler e E) : E π = π := K.apply_eq (by simp)

lemma dist2_neg (K : Kepler e E) (t : ℝ) : dist2 e E (-t) = dist2 e E t := by
  simp only [dist2, K.apply_neg, cos_neg]

lemma dist2_two_pi_sub (K : Kepler e E) (t : ℝ) : dist2 e E (2 * π - t) = dist2 e E t := by
  simp only [dist2, K.apply_two_pi_sub, cos_two_pi_sub]

lemma hasDerivAt_dist2 (K : Kepler e E) (t : ℝ) :
    HasDerivAt (dist2 e E) (e / 2 * sin (E t)) t := by
  have h1 := (((((K.hasDerivAt t).cos).const_mul e).const_sub 1).div_const 2).pow 2
  refine h1.congr_deriv ?_
  have h2 := (e_cos_lt_one K.pos K.lt_one (E t)).ne'
  simp
  field_simp

lemma sin_nonneg (K : Kepler e E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) : 0 ≤ sin (E t) := by
  refine sin_nonneg_of_nonneg_of_le_pi ?_ ?_
  · rw [← K.apply_zero]; exact K.strictMono.monotone h0
  · rw [← K.apply_pi]; exact K.strictMono.monotone h1

lemma dist2_mono (K : Kepler e E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ π) :
    dist2 e E s ≤ dist2 e E t :=
  mono_of_deriv hst (fun x _ => (K.hasDerivAt_dist2 x).continuousAt.continuousWithinAt)
    (fun x _ => K.hasDerivAt_dist2 x) fun x hx =>
      mul_nonneg (by linarith [K.pos]) (K.sin_nonneg (hs.trans hx.1.le) (hx.2.le.trans ht))

lemma le_dist2 (K : Kepler e E) (t : ℝ) : ((1 - e) / 2) ^ 2 ≤ dist2 e E t := by
  have := K.pos; have := K.lt_one
  refine pow_le_pow_left₀ (by linarith) ?_ 2
  nlinarith [cos_le_one (E t)]

lemma dist2_le (K : Kepler e E) (t : ℝ) : dist2 e E t ≤ ((1 + e) / 2) ^ 2 := by
  have := K.pos
  refine pow_le_pow_left₀ (by linarith [e_cos_lt_one K.pos K.lt_one (E t)]) ?_ 2
  nlinarith [neg_one_le_cos (E t)]

/-- Up to a quarter period the eccentric anomaly stays below `2.36`. -/
lemma apply_quarter_le (K : Kepler e E) : E (π / 2) ≤ 2.36 := by
  have hπ1 : (3.1415 : ℝ) < π := pi_gt_d4
  have hπ2 : π < 3.1416 := pi_lt_d4
  by_contra hcon
  push Not at hcon
  have h1 := (strictMono_kepler K.pos K.lt_one) hcon
  simp only [K.eq] at h1
  have h2 : sin 2.36 < π - 2.36 := by
    rw [← sin_pi_sub]; exact sin_lt (by linarith)
  have h3 : 0 ≤ sin 2.36 := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
  have h4 : e * sin 2.36 ≤ sin 2.36 := by nlinarith [K.lt_one]
  linarith

lemma sin_ge (K : Kepler e E) {t : ℝ} (h0 : π / 2 - 1 / 3 ≤ t) (h1 : t ≤ π / 2) :
    0.66 ≤ sin (E t) := by
  have hπ1 : (3.1415 : ℝ) < π := pi_gt_d4
  have hπ2 : π < 3.1416 := pi_lt_d4
  have hu : E t ≤ 2.36 := (K.strictMono.monotone h1).trans K.apply_quarter_le
  have hl : t ≤ E t := by
    have h2 := K.sin_nonneg (t := t) (by linarith) (by linarith)
    have h3 := K.eq t
    nlinarith [K.pos]
  have h3 : sin (E t) = cos |π / 2 - E t| := by rw [cos_abs, cos_pi_div_two_sub]
  have h4 : cos (2.36 - π / 2) ≤ cos |π / 2 - E t| := by
    refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]; constructor <;> linarith
  have h5 : cos (2.36 - π / 2) = sin (π - 2.36) := by
    rw [← cos_pi_div_two_sub]; congr 1; ring
  have h6 : (π - 2.36) - (π - 2.36) ^ 3 / 6 < sin (π - 2.36) :=
    sin_gt_sub_cube (by linarith)
  have h7 : (π - 2.36) ^ 3 ≤ 0.7816 ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  rw [h3]
  norm_num at h7 h6 h4 h5 ⊢
  linarith

end Kepler

/-- **The Sitnikov problem is asymmetric for every eccentricity.** -/
theorem launch_speed_lt {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) {z₁ v₁ z₂ v₂ : ℝ → ℝ}
    (h₁ : Parabolic (fun s => dist2 e E (π / 2 + s)) z₁ v₁)
    (h₂ : Parabolic (fun s => dist2 e E (-(π / 2) + s)) z₂ v₂) : v₁ 0 < v₂ 0 := by
  have hπ1 : (3.1415 : ℝ) < π := pi_gt_d4
  have he0 := K.pos
  have he1 := K.lt_one
  have hMm : ((1 + e) / 2) ^ 2 - ((1 - e) / 2) ^ 2 = e := by ring
  refine compare h₁ h₂ (m := ((1 - e) / 2) ^ 2) (p := dist2 e E (π / 2 - 1 / 3))
    (q := dist2 e E (π / 2)) (M := ((1 + e) / 2) ^ 2) (by have : 0 < 1 - e := by linarith
                                                          positivity)
    (K.le_dist2 _) (K.dist2_mono (by linarith) (by linarith) (by linarith)) (K.dist2_le _)
    (by nlinarith) (by linarith) ?_ ?_ (fun s => K.le_dist2 _) (fun s => K.dist2_le _)
    (fun s => K.le_dist2 _) (fun s => K.dist2_le _) ?_ ?_ ?_
  · -- `q ≤ 0.77`
    have h1 := K.sin_ge (t := π / 2) (by linarith) le_rfl
    have h2 := sin_sq_add_cos_sq (E (π / 2))
    have h3 : cos (E (π / 2)) ^ 2 ≤ 0.7513 ^ 2 := by norm_num at h1 ⊢; nlinarith
    have h4 := abs_le.mp (abs_le_of_sq_le_sq h3 (by norm_num))
    have h5 : 1 - e * cos (E (π / 2)) ≤ 1.7513 := by
      norm_num at h4 ⊢; nlinarith [h4.1, h4.2]
    have h6 := (e_cos_lt_one he0 he1 (E (π / 2))).le
    calc dist2 e E (π / 2) ≤ (1.7513 / 2) ^ 2 := by
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ ≤ 0.77 := by norm_num
  · -- the gap
    rw [hMm]
    have key := mono_of_deriv (f := fun t => dist2 e E t - 0.33 * e * t)
      (f' := fun t => e / 2 * sin (E t) - 0.33 * e) (a := π / 2 - 1 / 3) (b := π / 2)
      (by linarith) ?_ ?_ ?_
    · norm_num at key ⊢; linarith
    · intro x _
      exact ((K.hasDerivAt_dist2 x).continuousAt.sub (by fun_prop)).continuousWithinAt
    · intro x _
      exact ((K.hasDerivAt_dist2 x).sub ((hasDerivAt_id x).const_mul (0.33 * e))).congr_deriv
        (by simp)
    · intro x hx
      have := K.sin_ge hx.1.le hx.2.le
      norm_num at this ⊢; nlinarith
  · -- far during `[0,π]`
    rintro s ⟨hs0, hs1⟩
    rcases le_total (π / 2 + s) π with h | h
    · exact K.dist2_mono (by linarith) (by linarith) h
    · rw [← K.dist2_two_pi_sub (π / 2 + s)]
      exact K.dist2_mono (by linarith) (by linarith) (by linarith)
  · -- near during `[0,π]`
    rintro s ⟨hs0, hs1⟩
    rcases le_total 0 (-(π / 2) + s) with h | h
    · exact K.dist2_mono h (by linarith) (by linarith)
    · rw [← K.dist2_neg]
      exact K.dist2_mono (by linarith) (by linarith) (by linarith)
  · rintro s ⟨hs0, hs1⟩
    rcases le_total 0 (-(π / 2) + s) with h | h
    · exact K.dist2_mono h (by linarith) (by linarith)
    · rw [← K.dist2_neg]
      exact K.dist2_mono (by linarith) (by linarith) (by linarith)

end ThreeBody.Sitnikov

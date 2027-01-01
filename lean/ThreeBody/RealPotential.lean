import ThreeBody.KSEstimate
import ThreeBody.HillRegion
import ThreeBody.NewtonThreeBody

/-!
# The concrete potential at real points
-/

open Matrix

namespace ThreeBody.KS

lemma hasDerivAt_ofLp {f : ℝ → Space} {f' : Space} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).ofLp) f'.ofLp t :=
  hasDerivAt_pi.mpr fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

lemma len_ofLp (v : Space) : len v.ofLp = ‖v‖ := by rw [len_eq_norm, WithLp.toLp_ofLp]

lemma dot_ofLp (v : Space) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  have h : 0 ≤ v.ofLp ⬝ᵥ v.ofLp := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← len_ofLp, len, Real.sq_sqrt h]

/-- The potential of the third body. -/
noncomputable def realV (g₁ β₁ g₂ β₂ : ℝ) (r x : Space) : ℝ :=
  -(g₁ / ‖r + β₁ • x‖ + g₂ / ‖r + β₂ • x‖)

lemma side_real (β : ℝ) (x r : Space) :
    side β (fun j => (x.ofLp j : ℂ), fun j => (r.ofLp j : ℂ))
      = fun j => (((r + β • x).ofLp j : ℝ) : ℂ) := by
  funext j; simp [side]

lemma inv_side_real (β : ℝ) (x r : Space) :
    inv (side β (fun j => (x.ofLp j : ℂ), fun j => (r.ofLp j : ℂ)))
      = ((1 / ‖r + β • x‖ : ℝ) : ℂ) := by
  rw [side_real, inv_real]
  exact congrArg (fun a : ℝ => ((1 / a : ℝ) : ℂ)) (len_ofLp (r + β • x))

lemma newtonV_real (g₁ β₁ g₂ β₂ : ℝ) (x r : Space) :
    newtonV g₁ β₁ g₂ β₂ (fun j => (x.ofLp j : ℂ), fun j => (r.ofLp j : ℂ))
      = ((realV g₁ β₁ g₂ β₂ r x : ℝ) : ℂ) := by
  rw [newtonV, inv_side_real, inv_side_real, realV]; push_cast; ring

lemma gradX_real (g₁ β₁ g₂ β₂ : ℝ) (x r : Space) :
    gradX g₁ β₁ g₂ β₂ (fun j => (x.ofLp j : ℂ), fun j => (r.ofLp j : ℂ))
      = fun j => ((((g₁ * β₁ / ‖r + β₁ • x‖ ^ 3) • (r + β₁ • x)
        + (g₂ * β₂ / ‖r + β₂ • x‖ ^ 3) • (r + β₂ • x)).ofLp j : ℝ) : ℂ) := by
  funext j
  rw [gradX, inv_side_real, inv_side_real, side_real, side_real]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  push_cast; ring

lemma gradR_real (g₁ β₁ g₂ β₂ : ℝ) (x r : Space) :
    gradR g₁ β₁ g₂ β₂ (fun j => (x.ofLp j : ℂ), fun j => (r.ofLp j : ℂ))
      = fun j => ((((g₁ / ‖r + β₁ • x‖ ^ 3) • (r + β₁ • x)
        + (g₂ / ‖r + β₂ • x‖ ^ 3) • (r + β₂ • x)).ofLp j : ℝ) : ℂ) := by
  funext j
  rw [gradR, inv_side_real, inv_side_real, side_real, side_real]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  push_cast; ring

lemma side_pos (β : ℝ) {x r : Space} (h : r + β • x ≠ 0) :
    0 < (side β (fun j => (x.ofLp j : ℂ), fun j => (r.ofLp j : ℂ))
      ⬝ᵥ side β (fun j => (x.ofLp j : ℂ), fun j => (r.ofLp j : ℂ))).re := by
  rw [side_real]
  have : ((fun j => (((r + β • x).ofLp j : ℝ) : ℂ)) ⬝ᵥ fun j => (((r + β • x).ofLp j : ℝ) : ℂ))
      = ((‖r + β • x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← dot_ofLp, dot3, dot3]; push_cast; ring
  rw [this, Complex.ofReal_re]
  exact pow_pos (norm_pos_iff.mpr h) 2

/-- The reciprocal distance changes little when the pair is small. -/
lemma inv_close {β X : ℝ} (hβ : |β| ≤ 1) {r x y : Space} (hr : 0 < ‖r‖) (hx : ‖x‖ ≤ X)
    (hy : ‖y‖ ≤ X) (hX : 2 * X ≤ ‖r‖) :
    |1 / ‖r + β • x‖ - 1 / ‖r + β • y‖| ≤ 8 * X / ‖r‖ ^ 2 := by
  have half {z : Space} (hz : ‖z‖ ≤ X) : ‖r‖ / 2 ≤ ‖r + β • z‖ := by
    have h1 := norm_sub_le (r + β • z) (β • z)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at h1
    have h2 := mul_le_mul hβ hz (norm_nonneg _) zero_le_one
    linarith
  have a := half hx
  have b := half hy
  have a0 : 0 < ‖r + β • x‖ := by linarith
  have b0 : 0 < ‖r + β • y‖ := by linarith
  have d : |‖r + β • y‖ - ‖r + β • x‖| ≤ 2 * X := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
    have h2 := mul_le_mul hβ (norm_sub_le y x) (norm_nonneg _) zero_le_one
    linarith
  have X0 : 0 ≤ X := (norm_nonneg x).trans hx
  rw [div_sub_div _ _ a0.ne' b0.ne', one_mul, mul_one, abs_div, abs_of_pos (mul_pos a0 b0),
    div_le_div_iff₀ (mul_pos a0 b0) (by positivity)]
  have m : ‖r‖ / 2 * (‖r‖ / 2) ≤ ‖r + β • x‖ * ‖r + β • y‖ :=
    mul_le_mul a b (by positivity) a0.le
  calc |‖r + β • y‖ - ‖r + β • x‖| * ‖r‖ ^ 2 ≤ 2 * X * ‖r‖ ^ 2 := by gcongr
    _ = 8 * X * (‖r‖ / 2 * (‖r‖ / 2)) := by ring
    _ ≤ _ := by gcongr

lemma realV_close {g₁ β₁ g₂ β₂ X : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (b1 : |β₁| ≤ 1) (b2 : |β₂| ≤ 1)
    {r x y : Space} (hr : 0 < ‖r‖) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X) (hX : 2 * X ≤ ‖r‖) :
    |realV g₁ β₁ g₂ β₂ r x - realV g₁ β₁ g₂ β₂ r y| ≤ (g₁ + g₂) * (8 * X / ‖r‖ ^ 2) := by
  have h1 := mul_le_mul_of_nonneg_left (inv_close b1 hr hx hy hX) hg₁
  have h2 := mul_le_mul_of_nonneg_left (inv_close b2 hr hx hy hX) hg₂
  rw [show realV g₁ β₁ g₂ β₂ r x - realV g₁ β₁ g₂ β₂ r y
    = -(g₁ * (1 / ‖r + β₁ • x‖ - 1 / ‖r + β₁ • y‖) + g₂ * (1 / ‖r + β₂ • x‖ - 1 / ‖r + β₂ • y‖)) by
      unfold realV; ring, abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hg₁, abs_of_nonneg hg₂]
  linarith

end ThreeBody.KS

import ThreeBody.NewtonPotential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differences of the reciprocal distance, and its Hessian
-/

open Matrix

namespace ThreeBody.KS

/-- Scaling. -/
lemma inv_smul {c : ℝ} (hc : 0 < c) (w : C3) : inv ((c : ℂ) • w) = (c : ℂ)⁻¹ * inv w := by
  have e : ((c : ℂ) • w) ⬝ᵥ ((c : ℂ) • w) = ((c ^ 2 : ℝ) : ℂ) * (w ⬝ᵥ w) := by
    rw [dot3, dot3]; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [inv, inv, e, Complex.ofReal_mul_cpow (sq_nonneg c)]
  congr 1
  rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (sq_nonneg c), Real.rpow_neg (sq_nonneg c), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hc.le, Complex.ofReal_inv]

/-- The complex neighbourhood of a real vector is convex, and there `inv` is Lipschitz. -/
lemma inv_sub_le {w₀ : Fin 3 → ℝ} {v w : C3} {ℓ : ℝ} (hℓ : 0 < ℓ) (h0 : w₀ ⬝ᵥ w₀ = ℓ ^ 2)
    (hv : ∀ i, ‖v i - w₀ i‖ ≤ ℓ / 16) (hw : ∀ i, ‖w i - w₀ i‖ ≤ ℓ / 16) :
    ‖inv w - inv v‖ ≤ 48 / ℓ ^ 2 * ‖w - v‖ := by
  set B : Set C3 := {w | ∀ i, ‖w i - w₀ i‖ ≤ ℓ / 16} with hB
  have conv : Convex ℝ B := by
    have : B = Metric.closedBall (fun i => (w₀ i : ℂ)) (ℓ / 16) := by
      ext x
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      simp only [hB, Set.mem_setOf_eq, dist_eq_norm]
    rw [this]; exact convex_closedBall _ _
  have near (x) (hx : x ∈ B) := near_real hℓ.le h0 hx
  refine conv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (f := inv) (fun x hx => ?_)
    (fun x hx => ?_) hv hw
  · obtain ⟨L, hL, -⟩ := hasFDerivAt_inv (lt_of_lt_of_le (by positivity) (near x hx).1)
    exact hL.differentiableAt
  · obtain ⟨n1, n2⟩ := near x hx
    obtain ⟨L, hL, eL⟩ := hasFDerivAt_inv (lt_of_lt_of_le (by positivity) n1)
    rw [hL.fderiv]
    refine L.opNorm_le_bound (by positivity) fun y => ?_
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_inv_le hℓ n1) 3
    have b (i) : ‖x i * y i‖ ≤ 2 * ℓ * ‖y‖ := by
      rw [norm_mul]; exact mul_le_mul (n2 i) (norm_le_pi_norm y i) (norm_nonneg _) (by positivity)
    have c : ‖x ⬝ᵥ y‖ ≤ 6 * ℓ * ‖y‖ := by
      rw [dot3]
      have h1 := norm_add_le (x 0 * y 0 + x 1 * y 1) (x 2 * y 2)
      have h2 := norm_add_le (x 0 * y 0) (x 1 * y 1)
      linarith [b 0, b 1, b 2]
    rw [eL, norm_neg, norm_mul, norm_pow]
    calc ‖inv x‖ ^ 3 * ‖x ⬝ᵥ y‖ ≤ (2 / ℓ) ^ 3 * (6 * ℓ * ‖y‖) := by gcongr
      _ = _ := by field_simp; ring

/-- Size of the gradient of `inv`. -/
lemma norm_grad_inv_le {w : C3} {ℓ : ℝ} (hℓ : 0 < ℓ) (h : ℓ ^ 2 / 4 ≤ (w ⬝ᵥ w).re)
    (h' : ∀ i, ‖w i‖ ≤ 2 * ℓ) (i : Fin 3) : ‖inv w ^ 3 * w i‖ ≤ 16 / ℓ ^ 2 := by
  rw [norm_mul, norm_pow]
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_inv_le hℓ h) 3
  calc ‖inv w‖ ^ 3 * ‖w i‖ ≤ (2 / ℓ) ^ 3 * (2 * ℓ) := by
        gcongr; exact h' i
    _ = _ := by field_simp; norm_num

/-- The second derivatives, as the derivative of the gradient. -/
lemma hasFDerivAt_grad_inv {w : C3} (h : 0 < (w ⬝ᵥ w).re) (i : Fin 3) :
    HasFDerivAt (fun w : C3 => inv w ^ 3 * w i)
      (∑ j, ((if i = j then inv w ^ 3 else 0) - 3 * inv w ^ 5 * (w i * w j))
        • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) w := by
  obtain ⟨L, hL, eL⟩ := hasFDerivAt_inv h
  refine ((hL.pow 3).mul (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt
    ).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [eL, dot3, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

end ThreeBody.KS

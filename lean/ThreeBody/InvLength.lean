import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The reciprocal of the distance on a complex domain
-/

open Matrix

open scoped ContDiff

namespace ThreeBody.KS

abbrev C3 := Fin 3 → ℂ

/-- `(w·w)^(-1/2)`. -/
noncomputable def inv (w : C3) : ℂ := (w ⬝ᵥ w) ^ (-(1 / 2) : ℂ)

lemma dot3 {R : Type*} [CommRing R] (v w : Fin 3 → R) :
    v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by simp [dotProduct, Fin.sum_univ_three]

lemma inv_sq {w : C3} (h : w ⬝ᵥ w ≠ 0) : inv w ^ 2 * (w ⬝ᵥ w) = 1 := by
  rw [inv, ← Complex.cpow_nat_mul]
  norm_num
  rw [Complex.cpow_neg_one, inv_mul_cancel₀ h]

/-- The derivative of `w·w`. -/
lemma hasFDerivAt_dot (w : C3) : ∃ L : C3 →L[ℂ] ℂ, HasFDerivAt (fun w : C3 => w ⬝ᵥ w) L w ∧
    ∀ v, L v = 2 * (w ⬝ᵥ v) := by
  have p (i : Fin 3) := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt
    (x := w)
  have h := (((p 0).mul (p 0)).add ((p 1).mul (p 1))).add ((p 2).mul (p 2))
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => dot3 v v), fun v => ?_⟩
  rw [dot3]; simp; ring

lemma hasFDerivAt_inv {w : C3} (h : 0 < (w ⬝ᵥ w).re) : ∃ L : C3 →L[ℂ] ℂ, HasFDerivAt inv L w ∧
    ∀ v, L v = -(inv w ^ 3 * (w ⬝ᵥ v)) := by
  obtain ⟨L, hL, eL⟩ := hasFDerivAt_dot w
  have h0 : w ⬝ᵥ w ≠ 0 := fun h' => by rw [h'] at h; simp at h
  have hs : w ⬝ᵥ w ∈ Complex.slitPlane := Or.inl h
  have h1 := (Complex.hasStrictDerivAt_cpow_const (c := (-(1 / 2) : ℂ)) hs).hasDerivAt.hasFDerivAt
  refine ⟨_, HasFDerivAt.comp (f := fun w : C3 => w ⬝ᵥ w) w h1 hL, fun v => ?_⟩
  have e : (w ⬝ᵥ w) ^ (-(1 / 2) - 1 : ℂ) = inv w ^ 3 := by
    rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
    have := inv_sq h0
    change inv w / (w ⬝ᵥ w) = _
    rw [div_eq_iff h0]; linear_combination (-inv w) * this
  change L v * (-(1 / 2) * (w ⬝ᵥ w) ^ (-(1 / 2) - 1 : ℂ)) = _
  rw [e, eL]; ring

lemma contDiffAt_inv {w : C3} (h : 0 < (w ⬝ᵥ w).re) : ContDiffAt ℂ ∞ inv w := by
  have hd : ContDiff ℂ ∞ fun w : C3 => w ⬝ᵥ w := by
    unfold dotProduct; fun_prop
  have h1 : ContDiffAt ℂ ∞ (fun z : ℂ => z ^ (-(1 / 2) : ℂ)) (w ⬝ᵥ w) :=
    (analyticAt_id.cpow analyticAt_const (Or.inl h)).contDiffAt
  exact ContDiffAt.comp (f := fun w : C3 => w ⬝ᵥ w) w h1 hd.contDiffAt

lemma norm_inv_le {w : C3} {ℓ : ℝ} (hℓ : 0 < ℓ) (h : ℓ ^ 2 / 4 ≤ (w ⬝ᵥ w).re) :
    ‖inv w‖ ≤ 2 / ℓ := by
  have h0 : w ⬝ᵥ w ≠ 0 := fun h' => by rw [h'] at h; simp at h; nlinarith
  have h1 := congrArg norm (inv_sq h0)
  rw [norm_mul, norm_pow, norm_one] at h1
  have h2 := h.trans (Complex.re_le_norm _)
  rw [le_div_iff₀ hℓ]
  have h3 : (‖inv w‖ * ℓ) ^ 2 ≤ 2 ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖inv w‖)
    nlinarith
  exact le_of_sq_le_sq h3 (by norm_num)

/-- At real points. -/
lemma inv_real {w : Fin 3 → ℝ} : inv (fun i => (w i : ℂ)) = ((1 / √(w ⬝ᵥ w) : ℝ) : ℂ) := by
  have e : (fun i => (w i : ℂ)) ⬝ᵥ (fun i => (w i : ℂ)) = ((w ⬝ᵥ w : ℝ) : ℂ) := by
    rw [dot3, dot3]; push_cast; ring
  have h0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  rw [inv, e, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow h0, Real.rpow_neg h0, ← Real.sqrt_eq_rpow, one_div]

/-- **A complex neighbourhood of a real vector of length `ℓ`.** -/
lemma near_real {w₀ : Fin 3 → ℝ} {w : C3} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h0 : w₀ ⬝ᵥ w₀ = ℓ ^ 2)
    (h : ∀ i, ‖w i - w₀ i‖ ≤ ℓ / 16) : ℓ ^ 2 / 4 ≤ (w ⬝ᵥ w).re ∧ ∀ i, ‖w i‖ ≤ 2 * ℓ := by
  rw [dot3] at h0
  have a (i : Fin 3) : |w₀ i| ≤ ℓ := by
    refine abs_le_of_sq_le_sq ?_ hℓ
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w₀ 0), sq_nonneg (w₀ 1), sq_nonneg (w₀ 2)]
  have key (i : Fin 3) : w₀ i * w₀ i - ℓ ^ 2 / 4 ≤ (w i * w i).re := by
    have h1 := (Complex.abs_re_le_norm _).trans (h i)
    have h2 := (Complex.abs_im_le_norm _).trans (h i)
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      at h1 h2
    rw [Complex.mul_re]
    have h3 : |(w i).re - w₀ i| * |w₀ i| ≤ ℓ / 16 * ℓ :=
      mul_le_mul h1 (a i) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h3
    have h4 := (abs_le.mp h3).1
    have h5 : (w i).im * (w i).im ≤ (ℓ / 16) ^ 2 := by
      rw [← abs_mul_abs_self, ← pow_two]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg ((w i).re - w₀ i)]
  refine ⟨?_, fun i => ?_⟩
  · rw [dot3, Complex.add_re, Complex.add_re]
    linarith [key 0, key 1, key 2]
  · have h1 := norm_add_le (w i - w₀ i) (w₀ i : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [h i, a i]

end ThreeBody.KS

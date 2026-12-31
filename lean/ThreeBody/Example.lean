import ThreeBody.FibredCollar
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The hypotheses are consistent: an explicit model

A twist of the unit disc whose angle blows up at the boundary, followed by a translation.
It satisfies every hypothesis of `ScatteringMap.oscillatory_boundary`.
-/

open Set Filter Topology MeasureTheory Metric

namespace ThreeBody.Example

/-- The twist angle. -/
noncomputable def ang (z : ℂ) : ℝ := (1 - ‖z‖ ^ 2)⁻¹

noncomputable def twist (z : ℂ) : ℂ := z * Complex.exp (ang z * Complex.I)

noncomputable def untwist (z : ℂ) : ℂ := z * Complex.exp (-(ang z * Complex.I))

lemma norm_twist (z : ℂ) : ‖twist z‖ = ‖z‖ := by
  rw [twist, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma norm_untwist (z : ℂ) : ‖untwist z‖ = ‖z‖ := by
  have : -((ang z : ℂ) * Complex.I) = ((-ang z : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [untwist, norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma untwist_twist (z : ℂ) : untwist (twist z) = z := by
  have h : ang (twist z) = ang z := by rw [ang, ang, norm_twist]
  rw [untwist, h, twist, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

lemma twist_untwist (z : ℂ) : twist (untwist z) = z := by
  have h : ang (untwist z) = ang z := by rw [ang, ang, norm_untwist]
  rw [twist, h, untwist, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

lemma one_sub_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  have h1 : ‖z‖ < 1 := by simpa using hz
  nlinarith [norm_nonneg z]

lemma continuousOn_ang : ContinuousOn ang (ball 0 1) := by
  have h : Continuous fun z : ℂ => 1 - ‖z‖ ^ 2 := by fun_prop
  exact h.continuousOn.inv₀ fun z hz => (one_sub_pos hz).ne'

/-- The derivative of the twist. -/
noncomputable def twist' (z : ℂ) : ℂ →L[ℝ] ℂ :=
  z • ((Complex.exp (ang z * Complex.I)) • (((-((1 - ‖z‖ ^ 2) ^ 2)⁻¹) •
    (-((2 : ℝ) • innerSL ℝ z))).smulRight Complex.I)) +
    (Complex.exp (ang z * Complex.I)) • ContinuousLinearMap.id ℝ ℂ

lemma hasFDerivAt_twist {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : HasFDerivAt twist (twist' z) z := by
  have h0 := (one_sub_pos hz).ne'
  have h1 : HasFDerivAt (fun w : ℂ => 1 - ‖w‖ ^ 2) (-((2 : ℝ) • innerSL ℝ z)) z :=
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1).congr_fderiv (by ext; simp; ring)
  have h2 : HasFDerivAt ang ((-((1 - ‖z‖ ^ 2) ^ 2)⁻¹) • (-((2 : ℝ) • innerSL ℝ z))) z := by
    exact (hasDerivAt_inv h0).comp_hasFDerivAt z h1
  have h3 : HasFDerivAt (fun w : ℂ => (ang w : ℂ) * Complex.I)
      (((-((1 - ‖z‖ ^ 2) ^ 2)⁻¹) • (-((2 : ℝ) • innerSL ℝ z))).smulRight Complex.I) z := by
    have := h2.smul_const Complex.I
    simpa [Complex.real_smul] using this
  exact (hasFDerivAt_id z).mul h3.cexp

lemma twist'_apply (z h : ℂ) : twist' z h = Complex.exp (ang z * Complex.I) *
    (h + ((2 * ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ * (z.re * h.re + z.im * h.im) : ℝ) : ℂ)
      * (Complex.I * z)) := by
  have h1 : (innerSL ℝ z) h = z.re * h.re + z.im * h.im := by
    simp [Complex.inner]; ring
  have h2 : twist' z h = z * (Complex.exp (ang z * Complex.I) *
      (((-((1 - ‖z‖ ^ 2) ^ 2)⁻¹) * (-(2 * (innerSL ℝ z) h)) : ℝ) • Complex.I))
      + Complex.exp (ang z * Complex.I) * h := rfl
  rw [h2, h1, Complex.real_smul]
  push_cast
  ring

lemma det_twist' (z : ℂ) : (twist' z).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    ContinuousLinearMap.coe_coe, twist'_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize hk : 2 * ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ = k
  have hpq : (Complex.exp (ang z * Complex.I)).re ^ 2 +
      (Complex.exp (ang z * Complex.I)).im ^ 2 = 1 := by
    have h1 := Complex.norm_exp_ofReal_mul_I (ang z)
    have h2 := Complex.sq_norm (Complex.exp (ang z * Complex.I))
    rw [h1, Complex.normSq_apply] at h2
    linarith
  generalize Complex.exp (ang z * Complex.I) = u at hpq ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination hpq

end ThreeBody.Example

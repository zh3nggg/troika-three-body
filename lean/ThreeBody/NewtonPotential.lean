import ThreeBody.InvLength

/-!
# The potential of the third body on a complex domain

`newtonV y = - g₁ / |r + β₁ x| - g₂ / |r + β₂ x|` for `y = (x, r)`.
-/

open Matrix

open scoped ContDiff

namespace ThreeBody.KS

/-- The vector from a member of the pair to the third body. -/
noncomputable def side (β : ℝ) (y : C3 × C3) : C3 := y.2 + (β : ℂ) • y.1

noncomputable def newtonV (g₁ β₁ g₂ β₂ : ℝ) (y : C3 × C3) : ℂ :=
  -(g₁ : ℂ) * inv (side β₁ y) + -(g₂ : ℂ) * inv (side β₂ y)

/-- The gradients. -/
noncomputable def gradX (g₁ β₁ g₂ β₂ : ℝ) (y : C3 × C3) : C3 :=
  (g₁ * β₁ * inv (side β₁ y) ^ 3 : ℂ) • side β₁ y + (g₂ * β₂ * inv (side β₂ y) ^ 3 : ℂ) • side β₂ y

noncomputable def gradR (g₁ β₁ g₂ β₂ : ℝ) (y : C3 × C3) : C3 :=
  (g₁ * inv (side β₁ y) ^ 3 : ℂ) • side β₁ y + (g₂ * inv (side β₂ y) ^ 3 : ℂ) • side β₂ y

noncomputable def sideL (β : ℝ) : C3 × C3 →L[ℂ] C3 :=
  ContinuousLinearMap.snd ℂ C3 C3 + (β : ℂ) • ContinuousLinearMap.fst ℂ C3 C3

lemma sideL_apply (β : ℝ) (y : C3 × C3) : sideL β y = side β y := rfl

lemma hasFDerivAt_side (β : ℝ) {y : C3 × C3} (h : 0 < (side β y ⬝ᵥ side β y).re) :
    ∃ L : C3 × C3 →L[ℂ] ℂ, HasFDerivAt (fun y => inv (side β y)) L y ∧
      ∀ v, L v = -(inv (side β y) ^ 3 * (side β y ⬝ᵥ side β v)) := by
  obtain ⟨L, hL, eL⟩ := hasFDerivAt_inv h
  exact ⟨_, HasFDerivAt.comp (f := side β) y hL (sideL β).hasFDerivAt, fun v => eL _⟩

lemma hasFDerivAt_newtonV {g₁ β₁ g₂ β₂ : ℝ} {y : C3 × C3}
    (h1 : 0 < (side β₁ y ⬝ᵥ side β₁ y).re) (h2 : 0 < (side β₂ y ⬝ᵥ side β₂ y).re) :
    ∃ L : C3 × C3 →L[ℂ] ℂ, HasFDerivAt (newtonV g₁ β₁ g₂ β₂) L y ∧
      ∀ v, L v = gradX g₁ β₁ g₂ β₂ y ⬝ᵥ v.1 + gradR g₁ β₁ g₂ β₂ y ⬝ᵥ v.2 := by
  obtain ⟨L1, hL1, e1⟩ := hasFDerivAt_side β₁ h1
  obtain ⟨L2, hL2, e2⟩ := hasFDerivAt_side β₂ h2
  refine ⟨_, (hL1.const_mul (-(g₁ : ℂ))).add (hL2.const_mul (-(g₂ : ℂ))), fun v => ?_⟩
  change -(g₁ : ℂ) * L1 v + -(g₂ : ℂ) * L2 v = _
  rw [e1, e2, gradX, gradR]
  generalize inv (side β₁ y) = a
  generalize inv (side β₂ y) = b
  simp only [side, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma contDiffAt_newtonV {g₁ β₁ g₂ β₂ : ℝ} {y : C3 × C3}
    (h1 : 0 < (side β₁ y ⬝ᵥ side β₁ y).re) (h2 : 0 < (side β₂ y ⬝ᵥ side β₂ y).re) :
    ContDiffAt ℂ ∞ (newtonV g₁ β₁ g₂ β₂) y :=
  (contDiffAt_const.mul (ContDiffAt.comp (f := side β₁) y (contDiffAt_inv h1)
      (sideL β₁).contDiff.contDiffAt)).add
    (contDiffAt_const.mul (ContDiffAt.comp (f := side β₂) y (contDiffAt_inv h2)
      (sideL β₂).contDiff.contDiffAt))

/-- Bounds at a distance of order `ℓ`. -/
lemma newtonV_bounds {g₁ β₁ g₂ β₂ : ℝ} {y : C3 × C3} {ℓ : ℝ} (hℓ : 0 < ℓ) (hg₁ : 0 ≤ g₁)
    (hg₂ : 0 ≤ g₂) (b1 : |β₁| ≤ 1) (b2 : |β₂| ≤ 1)
    (h1 : ℓ ^ 2 / 4 ≤ (side β₁ y ⬝ᵥ side β₁ y).re ∧ ∀ i, ‖side β₁ y i‖ ≤ 2 * ℓ)
    (h2 : ℓ ^ 2 / 4 ≤ (side β₂ y ⬝ᵥ side β₂ y).re ∧ ∀ i, ‖side β₂ y i‖ ≤ 2 * ℓ) :
    ‖newtonV g₁ β₁ g₂ β₂ y‖ ≤ 2 * (g₁ + g₂) / ℓ ∧
    (∀ i, ‖gradX g₁ β₁ g₂ β₂ y i‖ ≤ 16 * (g₁ + g₂) / ℓ ^ 2) ∧
    ∀ i, ‖gradR g₁ β₁ g₂ β₂ y i‖ ≤ 16 * (g₁ + g₂) / ℓ ^ 2 := by
  have n1 := norm_inv_le hℓ h1.1
  have n2 := norm_inv_le hℓ h2.1
  have cube {β : ℝ} (g : ℝ) (hg : 0 ≤ g) {i : Fin 3} (n : ‖inv (side β y)‖ ≤ 2 / ℓ)
      (w : ‖side β y i‖ ≤ 2 * ℓ) : g * ‖inv (side β y)‖ ^ 3 * ‖side β y i‖ ≤ 16 * g / ℓ ^ 2 := by
    have a := pow_le_pow_left₀ (norm_nonneg _) n 3
    calc g * ‖inv (side β y)‖ ^ 3 * ‖side β y i‖ ≤ g * (2 / ℓ) ^ 3 * (2 * ℓ) := by gcongr
      _ = _ := by field_simp; norm_num
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hg₁, Real.norm_of_nonneg hg₂]
    have a1 := mul_le_mul_of_nonneg_left n1 hg₁
    have a2 := mul_le_mul_of_nonneg_left n2 hg₂
    have e : 2 * (g₁ + g₂) / ℓ = g₁ * (2 / ℓ) + g₂ * (2 / ℓ) := by ring
    linarith
  · refine (norm_add_le _ _).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg hg₁, abs_of_nonneg hg₂]
    have a1 := cube g₁ hg₁ n1 (h1.2 i)
    have a2 := cube g₂ hg₂ n2 (h2.2 i)
    have c1 : g₁ * |β₁| * ‖inv (side β₁ y)‖ ^ 3 * ‖side β₁ y i‖
        ≤ g₁ * ‖inv (side β₁ y)‖ ^ 3 * ‖side β₁ y i‖ := by
      gcongr; exact mul_le_of_le_one_right hg₁ b1
    have c2 : g₂ * |β₂| * ‖inv (side β₂ y)‖ ^ 3 * ‖side β₂ y i‖
        ≤ g₂ * ‖inv (side β₂ y)‖ ^ 3 * ‖side β₂ y i‖ := by
      gcongr; exact mul_le_of_le_one_right hg₂ b2
    have e : 16 * (g₁ + g₂) / ℓ ^ 2 = 16 * g₁ / ℓ ^ 2 + 16 * g₂ / ℓ ^ 2 := by ring
    linarith
  · refine (norm_add_le _ _).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg hg₁, abs_of_nonneg hg₂]
    have a1 := cube g₁ hg₁ n1 (h1.2 i)
    have a2 := cube g₂ hg₂ n2 (h2.2 i)
    have e : 16 * (g₁ + g₂) / ℓ ^ 2 = 16 * g₁ / ℓ ^ 2 + 16 * g₂ / ℓ ^ 2 := by ring
    linarith

end ThreeBody.KS

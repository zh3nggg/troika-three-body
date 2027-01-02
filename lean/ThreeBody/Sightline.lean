import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Algebraic steps of "One velocity curve shows a tilted system of light planets, up to its mirror image". -/
namespace ThreeBody.Sightline

/-- Two orthonormal pairs `(b₁,b₂,x)`, `(c₁,c₂,y)` with the same components in a plane are equal or mirror images
in that plane. -/
theorem orientation {b₁ b₂ c₁ c₂ x y x' y' : ℝ}
    (hp : b₁ ^ 2 + b₂ ^ 2 + x ^ 2 = 1) (hq : c₁ ^ 2 + c₂ ^ 2 + y ^ 2 = 1) (h : b₁ * c₁ + b₂ * c₂ + x * y = 0)
    (hp' : b₁ ^ 2 + b₂ ^ 2 + x' ^ 2 = 1) (hq' : c₁ ^ 2 + c₂ ^ 2 + y' ^ 2 = 1)
    (h' : b₁ * c₁ + b₂ * c₂ + x' * y' = 0) : (x' = x ∧ y' = y) ∨ (x' = -x ∧ y' = -y) := by
  have e1 : x' ^ 2 = x ^ 2 := by linarith
  have e2 : y' ^ 2 = y ^ 2 := by linarith
  have e3 : x' * y' = x * y := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with rfl | rfl
  · by_cases hx : x' = 0
    · subst hx
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with rfl | rfl
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨by simp, rfl⟩
    · exact .inl ⟨rfl, mul_left_cancel₀ hx e3⟩
  · by_cases hx : x = 0
    · subst hx
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with rfl | rfl
      · exact .inl ⟨by simp, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, mul_left_cancel₀ hx (by linarith)⟩

/-- The direction of the line of sight and the strength give the masses: with `M = m₀^(1/3)`, equal visible
numbers `κ = μ s / M²`, equal inclinations and equal strength `1/(M s₁ s₂)` force equal masses. -/
theorem masses {M M' s₁ s₂ μ₁ μ₂ μ₁' μ₂' : ℝ} (hM : 0 < M) (hM' : 0 < M') (h₁ : 0 < s₁) (h₂ : 0 < s₂)
    (c : 1 / (M * (s₁ * s₂)) = 1 / (M' * (s₁ * s₂)))
    (k₁ : μ₁ * s₁ / M ^ 2 = μ₁' * s₁ / M' ^ 2) (k₂ : μ₂ * s₂ / M ^ 2 = μ₂' * s₂ / M' ^ 2) :
    M' = M ∧ μ₁' = μ₁ ∧ μ₂' = μ₂ := by
  have e : M' = M := by
    field_simp at c; linarith
  subst e
  refine ⟨rfl, ?_, ?_⟩
  · field_simp at k₁; linarith
  · field_simp at k₂; linarith

/-- A third orbit cannot be reflected alone: if the products of two orbits are unchanged when the components
`x y` of one of them normal to the reference plane change sign, one of the two orbits lies in that plane. -/
theorem no_single_reflection {x y x' y' c₁ c₂ c₃ c₄ : ℝ} (h₁ : c₁ + x * x' = c₁ + x * -x')
    (h₂ : c₂ + x * y' = c₂ + x * -y') (h₃ : c₃ + y * x' = c₃ + y * -x') (h₄ : c₄ + y * y' = c₄ + y * -y') :
    (x = 0 ∧ y = 0) ∨ (x' = 0 ∧ y' = 0) := by
  have a : x * x' = 0 := by linarith
  have b : x * y' = 0 := by linarith
  have c : y * x' = 0 := by linarith
  have d : y * y' = 0 := by linarith
  rcases mul_eq_zero.1 a with hx | hx <;> rcases mul_eq_zero.1 d with hy | hy <;>
    rcases mul_eq_zero.1 b with h | h <;> rcases mul_eq_zero.1 c with h' | h' <;> simp_all

end ThreeBody.Sightline

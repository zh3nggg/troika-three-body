import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Slow quantities along an outward excursion

The analytic heart of the excursion lemma.  During an outward excursion the attraction is at
least `κ / R²`.  Then every quantity whose rate of change is `O(R^{-2-a})` changes by at most
`O(V R^{-a})` over the whole rest of the excursion, however long it lasts.
-/

open Set Real

namespace ThreeBody

/-- Outward motion on `[s,t]` under an attraction of at least `κ / R²`. -/
structure Outward (R V A : ℝ → ℝ) (κ s t : ℝ) : Prop where
  le : s ≤ t
  dR : ∀ x ∈ Icc s t, HasDerivAt R (V x) x
  dV : ∀ x ∈ Icc s t, HasDerivAt V (A x) x
  pos : ∀ x ∈ Icc s t, 0 < R x
  out : ∀ x ∈ Icc s t, 0 ≤ V x
  pull : ∀ x ∈ Icc s t, A x ≤ -(κ / R x ^ 2)

namespace Outward

variable {R V A : ℝ → ℝ} {κ s t : ℝ}

lemma monotone_of_deriv {f f' : ℝ → ℝ} (hst : s ≤ t)
    (hf : ∀ x ∈ Icc s t, HasDerivAt f (f' x) x) (h : ∀ x ∈ Icc s t, 0 ≤ f' x) : f s ≤ f t := by
  have key := monotoneOn_of_deriv_nonneg (convex_Icc s t)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact h x (interior_subset hx))
  exact key ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

/-- The distance increases. -/
lemma R_mono (O : Outward R V A κ s t) {x : ℝ} (hx : x ∈ Icc s t) : R s ≤ R x :=
  monotone_of_deriv hx.1 (fun y hy => O.dR y ⟨hy.1, hy.2.trans hx.2⟩)
    fun y hy => O.out y ⟨hy.1, hy.2.trans hx.2⟩

/-- **Slow variation.**  If `|f'| ≤ C / R^(a+2)`, then `f` changes by at most
`(C / κ) · V(s) / R(s)^a` during the excursion. -/
theorem slow_variation (O : Outward R V A κ s t) (hκ : 0 < κ) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc s t, HasDerivAt f (f' x) x) {C : ℝ} (hC : 0 ≤ C) (a : ℕ)
    (hb : ∀ x ∈ Icc s t, |f' x| ≤ C / R x ^ (a + 2)) :
    |f t - f s| ≤ C / κ * (V s / R s ^ a) := by
  -- the comparison function `V / R^a` decreases at least at the rate `κ / R^(a+2)`
  have hd : ∀ x ∈ Icc s t, HasDerivAt (fun y => V y / R y ^ a)
      ((A x * R x ^ a - V x * (a * R x ^ (a - 1) * V x)) / (R x ^ a) ^ 2) x := fun x hx =>
    (O.dV x hx).fun_div ((O.dR x hx).fun_pow a) (pow_pos (O.pos x hx) a).ne'
  have hrate : ∀ x ∈ Icc s t,
      (A x * R x ^ a - V x * (a * R x ^ (a - 1) * V x)) / (R x ^ a) ^ 2 ≤
        -(κ / R x ^ (a + 2)) := by
    intro x hx
    have hR := O.pos x hx
    have hRa : 0 < R x ^ a := pow_pos hR a
    have h1 : A x * R x ^ a ≤ -(κ / R x ^ 2) * R x ^ a :=
      mul_le_mul_of_nonneg_right (O.pull x hx) hRa.le
    have h2 : 0 ≤ V x * (a * R x ^ (a - 1) * V x) := by
      have := O.out x hx; positivity
    rw [div_le_iff₀ (by positivity)]
    calc A x * R x ^ a - V x * (a * R x ^ (a - 1) * V x) ≤ -(κ / R x ^ 2) * R x ^ a := by
          linarith
      _ = -(κ / R x ^ (a + 2)) * (R x ^ a) ^ 2 := by
          field_simp; ring
  have hend : 0 ≤ V t / R t ^ a :=
    div_nonneg (O.out t ⟨O.le, le_rfl⟩) (pow_pos (O.pos t ⟨O.le, le_rfl⟩) a).le
  have key : ∀ σ : ℝ, |σ| = 1 → σ * (f t - f s) ≤ C / κ * (V s / R s ^ a) := by
    intro σ hσ
    have hm := monotone_of_deriv (f := fun y => -(C / κ * (V y / R y ^ a)) - σ * f y) O.le
      (fun x hx => (((hd x hx).const_mul (C / κ)).neg).sub ((hf x hx).const_mul σ)) ?_
    · have : 0 ≤ C / κ * (V t / R t ^ a) := by positivity
      linarith
    · intro x hx
      have h1 : σ * f' x ≤ C / R x ^ (a + 2) := by
        calc σ * f' x ≤ |σ * f' x| := le_abs_self _
          _ = |f' x| := by rw [abs_mul, hσ, one_mul]
          _ ≤ _ := hb x hx
      have h2 : C / κ * ((A x * R x ^ a - V x * (a * R x ^ (a - 1) * V x)) / (R x ^ a) ^ 2) ≤
          C / κ * -(κ / R x ^ (a + 2)) :=
        mul_le_mul_of_nonneg_left (hrate x hx) (by positivity)
      have h3 : C / κ * -(κ / R x ^ (a + 2)) = -(C / R x ^ (a + 2)) := by
        field_simp
      linarith
  rw [abs_le]
  constructor
  · have := key (-1) (by simp); linarith
  · have := key 1 (by simp); linarith

/-- Near a parabolic orbit the speed is `O(R^{-1/2})`: an energy that is at most `C / R`
bounds the radial speed. -/
lemma speed_le {R V μ k C h : ℝ} (hR : 0 < R) (hμ : 0 < μ) (hh : h ≤ C / R)
    (hen : μ / 2 * V ^ 2 ≤ h + k / R) : V ≤ √(2 * (C + k) / μ) / √R := by
  have h1 : V ^ 2 ≤ 2 * (C + k) / μ / R := by
    have h2 : μ / 2 * V ^ 2 ≤ (C + k) / R := by rw [add_div]; linarith
    rw [div_div, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hR] at h2
    linarith
  rw [← sqrt_div' _ hR.le]
  exact le_sqrt_of_sq_le h1

end Outward

end ThreeBody

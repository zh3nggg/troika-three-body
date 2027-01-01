import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# The transformation of Kustaanheimo and Stiefel

In quaternions `ks u = u i ū`.  Everything is written with polynomials in the coordinates, so that
the identities hold over every commutative ring; they will be used over `ℝ` and over `ℂ`.

* `bil u v = Im (v i ū)`, the polar form, so that `ks u = bil u u`;
* `gauge u v = Re (v i ū)`, the bilinear relation; `rot u = u i` generates the fibres;
* `lift p u = - p u i`, the transpose of `v ↦ bil u v`.

The dynamical part is in `KSMotion`: if `x` solves `m x'' = F` away from the origin, then the lift of `(x, m x')`
solves the regularised equations.
-/

open Matrix

namespace ThreeBody.KS

section Algebra

variable {R : Type*} [CommRing R]

/-- The polar form of the KS map. -/
def bil (u v : Fin 4 → R) : Fin 3 → R :=
  ![u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3,
    u 0 * v 3 + u 3 * v 0 + u 1 * v 2 + u 2 * v 1,
    u 1 * v 3 + u 3 * v 1 - u 0 * v 2 - u 2 * v 0]

/-- The KS map. -/
def ks (u : Fin 4 → R) : Fin 3 → R := bil u u

/-- The bilinear relation. -/
def gauge (u v : Fin 4 → R) : R := u 1 * v 0 - u 0 * v 1 + u 2 * v 3 - u 3 * v 2

/-- The generator of the fibres. -/
def rot (u : Fin 4 → R) : Fin 4 → R := ![-u 1, u 0, u 3, -u 2]

/-- The transpose of `v ↦ bil u v`. -/
def lift (p : Fin 3 → R) (u : Fin 4 → R) : Fin 4 → R :=
  ![p 0 * u 0 + p 1 * u 3 - p 2 * u 2, p 0 * u 1 + p 1 * u 2 + p 2 * u 3,
    -(p 0 * u 2) + p 1 * u 1 - p 2 * u 0, -(p 0 * u 3) + p 1 * u 0 + p 2 * u 1]

local macro "coords" : tactic =>
  `(tactic| (simp [bil, ks, gauge, rot, lift, dotProduct, Fin.sum_univ_succ] <;> ring))

local macro "coords_ext" : tactic =>
  `(tactic| (ext i; fin_cases i <;> simp [bil, ks, gauge, rot, lift, dotProduct, Fin.sum_univ_succ]
    <;> ring))

variable (u v w : Fin 4 → R) (p q : Fin 3 → R)

/-- `|ks u| = |u|²`. -/
theorem ks_dot_ks : ks u ⬝ᵥ ks u = (u ⬝ᵥ u) ^ 2 := by coords

/-- The identity of Lagrange: `|Im|² + Re² = |u|²|v|²`. -/
theorem bil_dot_bil : bil u v ⬝ᵥ bil u v + gauge u v ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by coords

theorem bil_comm : bil u v = bil v u := by coords_ext

theorem gauge_eq_rot : gauge u v = -(rot u ⬝ᵥ v) := by coords

/-- `lift` is the transpose of `bil`. -/
theorem lift_dot : lift p u ⬝ᵥ v = p ⬝ᵥ bil u v := by coords

theorem lift_dot_lift : lift p u ⬝ᵥ lift p u = (p ⬝ᵥ p) * (u ⬝ᵥ u) := by coords

theorem bil_lift : bil u (lift p u) = (u ⬝ᵥ u) • p := by coords_ext

theorem gauge_lift : gauge u (lift p u) = 0 := by coords

theorem lift_lift : lift p (lift p u) = (p ⬝ᵥ p) • u := by coords_ext

theorem lift_ks : lift (ks u) u = (u ⬝ᵥ u) • u := by coords_ext

/-- A vector is the lift of its projection if the bilinear relation holds. -/
theorem lift_bil : lift (bil u v) u = (u ⬝ᵥ u) • v + gauge u v • rot u := by coords_ext

/-- The bilinear relation is the only obstruction to commuting momenta. -/
theorem gauge_lift_right : gauge u (lift p v) + gauge v (lift p u) = 0 := by coords

theorem lift_add_left : lift (p + q) u = lift p u + lift q u := by coords_ext

theorem lift_smul_left (c : R) : lift (c • p) u = c • lift p u := by coords_ext

theorem lift_smul_right (c : R) : lift p (c • u) = c • lift p u := by coords_ext

theorem ks_eq_bil : ks u = bil u u := rfl

end Algebra

/-- The KS map is onto. -/
theorem ks_surjective (x : Fin 3 → ℝ) : ∃ u, ks u = x := by
  set r := √(x ⬝ᵥ x) with hr
  have hd : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_succ]; ring
  have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [hr, Real.sq_sqrt (by rw [hd]; positivity), hd]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hle : 0 ≤ r + x 0 := by
    nlinarith [abs_le_of_sq_le_sq (show x 0 ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]) hr0]
  rcases hle.eq_or_lt with h | h
  · have h0 : x 0 = -r := by linarith
    have h12 : x 1 ^ 2 + x 2 ^ 2 = 0 := by rw [h0] at hr2; linarith
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    refine ⟨![0, 0, √r, 0], ?_⟩
    ext i; fin_cases i <;> simp [ks, bil, h0, h1, h2, Real.mul_self_sqrt hr0]
  · set s := √((r + x 0) / 2) with hs
    have hs2 : s ^ 2 = (r + x 0) / 2 := Real.sq_sqrt (by positivity)
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
    refine ⟨![s, 0, -(x 2 / (2 * s)), x 1 / (2 * s)], ?_⟩
    ext i; fin_cases i
    · simp [ks, bil]; field_simp; nlinarith
    · simp [ks, bil]; field_simp; ring
    · simp [ks, bil]; field_simp; ring

end ThreeBody.KS

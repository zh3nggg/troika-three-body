import ThreeBody.SitnikovTwoSided
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The statement in terms of Newton's equations in space

Three bodies of masses `1/2, 1/2, 0` in `ℝ³`, gravitational constant `1`.  For every
eccentricity `0 < e < 1` there is a solution in which the two massive bodies describe Kepler
ellipses of eccentricity `e` and the third body is unbounded but passes through the centre of
mass at arbitrarily late times.
-/

open Set Filter Topology Real

namespace ThreeBody

/-- Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Newton's equations for bodies of masses `m i`, positions `q i` and velocities `v i`
(gravitational constant `1`).  The bodies never collide. -/
structure NBody {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℝ) (q v : ι → ℝ → Space) :
    Prop where
  velocity : ∀ i t, HasDerivAt (q i) (v i t) t
  newton : ∀ i t, HasDerivAt (v i)
    (∑ j ∈ Finset.univ.erase i, (m j / ‖q j t - q i t‖ ^ 3) • (q j t - q i t)) t
  apart : ∀ i j t, i ≠ j → q i t ≠ q j t

lemma hasDerivAt_space {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun t => (!₂[a t, b t, c t] : Space)) !₂[a', b', c'] t := by
  have h1 : HasDerivAt (fun t => ![a t, b t, c t]) ![a', b', c'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt).comp_hasDerivAt t h1

lemma norm_space (a b c : ℝ) : ‖(!₂[a, b, c] : Space)‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]

namespace Sitnikov

open Sitnikov

variable {e : ℝ} {E : ℝ → ℝ}

/-- First coordinate of the relative position of the primaries. -/
noncomputable def keplerX (e : ℝ) (E : ℝ → ℝ) (t : ℝ) : ℝ := cos (E t) - e

/-- Second coordinate of the relative position of the primaries. -/
noncomputable def keplerY (e : ℝ) (E : ℝ → ℝ) (t : ℝ) : ℝ := √(1 - e ^ 2) * sin (E t)

namespace Kepler

lemma radius_sq (K : Kepler e E) (t : ℝ) :
    keplerX e E t ^ 2 + keplerY e E t ^ 2 = (1 - e * cos (E t)) ^ 2 := by
  have h1 : 0 ≤ 1 - e ^ 2 := by nlinarith [K.pos, K.lt_one]
  rw [keplerX, keplerY, mul_pow, sq_sqrt h1]
  nlinarith [sin_sq_add_cos_sq (E t)]

/-- Speed of the first coordinate. -/
lemma deriv_X (K : Kepler e E) (t : ℝ) :
    HasDerivAt (keplerX e E) (-sin (E t) / (1 - e * cos (E t))) t := by
  refine ((K.hasDerivAt t).cos.sub_const e).congr_deriv ?_
  ring

lemma deriv_Y (K : Kepler e E) (t : ℝ) :
    HasDerivAt (keplerY e E) (√(1 - e ^ 2) * cos (E t) / (1 - e * cos (E t))) t := by
  refine ((K.hasDerivAt t).sin.const_mul √(1 - e ^ 2)).congr_deriv ?_
  ring

lemma deriv_radius (K : Kepler e E) (t : ℝ) :
    HasDerivAt (fun t => 1 - e * cos (E t)) (e * sin (E t) / (1 - e * cos (E t))) t := by
  refine (((K.hasDerivAt t).cos.const_mul e).const_sub 1).congr_deriv ?_
  ring

lemma deriv2_X (K : Kepler e E) (t : ℝ) :
    HasDerivAt (fun t => -sin (E t) / (1 - e * cos (E t)))
      (-keplerX e E t / (1 - e * cos (E t)) ^ 3) t := by
  have hr := (e_cos_lt_one K.pos K.lt_one (E t)).ne'
  refine ((K.hasDerivAt t).sin.neg.div (K.deriv_radius t) hr).congr_deriv ?_
  have h1 : -keplerX e E t = -cos (E t) * (1 - e * cos (E t)) + e * sin (E t) ^ 2 := by
    rw [keplerX]; linear_combination (-e) * sin_sq_add_cos_sq (E t)
  rw [h1]; simp only [Pi.neg_apply]; field_simp; ring

lemma deriv2_Y (K : Kepler e E) (t : ℝ) :
    HasDerivAt (fun t => √(1 - e ^ 2) * cos (E t) / (1 - e * cos (E t)))
      (-keplerY e E t / (1 - e * cos (E t)) ^ 3) t := by
  have hr := (e_cos_lt_one K.pos K.lt_one (E t)).ne'
  refine (((K.hasDerivAt t).cos.const_mul √(1 - e ^ 2)).div (K.deriv_radius t) hr).congr_deriv ?_
  rw [keplerY]; field_simp; ring

end Kepler

/-- Positions of the three bodies. -/
noncomputable def bodies (e : ℝ) (E z : ℝ → ℝ) : Fin 3 → ℝ → Space :=
  ![fun t => !₂[keplerX e E t / 2, keplerY e E t / 2, 0],
    fun t => !₂[-keplerX e E t / 2, -keplerY e E t / 2, 0],
    fun t => !₂[0, 0, z t]]

/-- Velocities of the three bodies. -/
noncomputable def velocities (e : ℝ) (E v : ℝ → ℝ) : Fin 3 → ℝ → Space :=
  ![fun t => !₂[-sin (E t) / (1 - e * cos (E t)) / 2,
      √(1 - e ^ 2) * cos (E t) / (1 - e * cos (E t)) / 2, 0],
    fun t => !₂[-(-sin (E t) / (1 - e * cos (E t))) / 2,
      -(√(1 - e ^ 2) * cos (E t) / (1 - e * cos (E t))) / 2, 0],
    fun t => !₂[0, 0, v t]]

/-- A motion on the axis is a solution of Newton's equations with masses `1/2, 1/2, 0`. -/
theorem nbody_of_motion (K : Kepler e E) {z v : ℝ → ℝ} (h : Motion (dist2 e E) 0 z v) :
    NBody ![1 / 2, 1 / 2, 0] (bodies e E z) (velocities e E v) := by
  have hr (t : ℝ) : 0 < 1 - e * cos (E t) := e_cos_lt_one K.pos K.lt_one (E t)
  have hsub (a b c a' b' c' : ℝ) : (!₂[a, b, c] : Space) - !₂[a', b', c']
      = !₂[a - a', b - b', c - c'] := by ext i; fin_cases i <;> simp
  have hsmul (k a b c : ℝ) : k • (!₂[a, b, c] : Space) = !₂[k * a, k * b, k * c] := by
    ext i; fin_cases i <;> simp
  have hadd (a b c a' b' c' : ℝ) : (!₂[a, b, c] : Space) + !₂[a', b', c']
      = !₂[a + a', b + b', c + c'] := by ext i; fin_cases i <;> simp
  -- distances
  have hd01 (t : ℝ) : √((keplerX e E t) ^ 2 + (keplerY e E t) ^ 2 + 0 ^ 2)
      = 1 - e * cos (E t) := by
    rw [zero_pow two_ne_zero, add_zero, K.radius_sq, sqrt_sq (hr t).le]
  have hd2 (t : ℝ) : (keplerX e E t / 2) ^ 2 + (keplerY e E t / 2) ^ 2 = dist2 e E t := by
    have := K.radius_sq t
    rw [dist2]; linear_combination this / 4
  have hpos (t : ℝ) : 0 < z t ^ 2 + dist2 e E t := by
    have h1 := K.le_dist2 t
    have h2 : 0 < ((1 - e) / 2) ^ 2 := by have : 0 < 1 - e := sub_pos.mpr K.lt_one
                                          positivity
    nlinarith [sq_nonneg (z t)]
  have hcube (t : ℝ) : √(z t ^ 2 + dist2 e E t) ^ 3
      = (z t ^ 2 + dist2 e E t) * √(z t ^ 2 + dist2 e E t) := by
    rw [pow_succ, sq_sqrt (hpos t).le]
  -- positions and masses
  have b0 (t : ℝ) : bodies e E z 0 t = !₂[keplerX e E t / 2, keplerY e E t / 2, 0] := rfl
  have b1 (t : ℝ) : bodies e E z 1 t = !₂[-keplerX e E t / 2, -keplerY e E t / 2, 0] := rfl
  have b2 (t : ℝ) : bodies e E z 2 t = !₂[0, 0, z t] := rfl
  have m0 : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 0 = 1 / 2 := rfl
  have m1 : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 1 = 1 / 2 := rfl
  have m2 : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have n10 (t : ℝ) : ‖bodies e E z 1 t - bodies e E z 0 t‖ = 1 - e * cos (E t) := by
    rw [b0, b1, hsub, norm_space, ← hd01 t]; congr 1; ring
  have n01 (t : ℝ) : ‖bodies e E z 0 t - bodies e E z 1 t‖ = 1 - e * cos (E t) := by
    rw [norm_sub_rev, n10]
  have n02 (t : ℝ) : ‖bodies e E z 0 t - bodies e E z 2 t‖ = √(z t ^ 2 + dist2 e E t) := by
    rw [b0, b2, hsub, norm_space, ← hd2 t]; congr 1; ring
  have n12 (t : ℝ) : ‖bodies e E z 1 t - bodies e E z 2 t‖ = √(z t ^ 2 + dist2 e E t) := by
    rw [b1, b2, hsub, norm_space, ← hd2 t]; congr 1; ring
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have v0 (t : ℝ) : HasDerivAt (bodies e E z 0) (velocities e E v 0 t) t :=
    hasDerivAt_space ((K.deriv_X t).div_const 2) ((K.deriv_Y t).div_const 2) (hasDerivAt_const t 0)
  have v1 (t : ℝ) : HasDerivAt (bodies e E z 1) (velocities e E v 1 t) t :=
    hasDerivAt_space ((K.deriv_X t).neg.div_const 2) ((K.deriv_Y t).neg.div_const 2)
      (hasDerivAt_const t 0)
  have v2 (t : ℝ) : HasDerivAt (bodies e E z 2) (velocities e E v 2 t) t :=
    hasDerivAt_space (hasDerivAt_const t 0) (hasDerivAt_const t 0) (h.dz t)
  have w0 (t : ℝ) : HasDerivAt (velocities e E v 0) (∑ j ∈ Finset.univ.erase 0,
      ((![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) j / ‖bodies e E z j t - bodies e E z 0 t‖ ^ 3) •
        (bodies e E z j t - bodies e E z 0 t)) t := by
    refine (hasDerivAt_space ((K.deriv2_X t).div_const 2) ((K.deriv2_Y t).div_const 2)
      (hasDerivAt_const t 0)).congr_deriv ?_
    have h4 := (hr t).ne'
    rw [e0, Finset.sum_pair (by decide), n10, m1, m2, zero_div, zero_smul, add_zero, b0, b1,
      hsub, hsmul]
    ext i; fin_cases i <;> simp <;> field_simp <;> ring
  have w1 (t : ℝ) : HasDerivAt (velocities e E v 1) (∑ j ∈ Finset.univ.erase 1,
      ((![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) j / ‖bodies e E z j t - bodies e E z 1 t‖ ^ 3) •
        (bodies e E z j t - bodies e E z 1 t)) t := by
    refine (hasDerivAt_space ((K.deriv2_X t).neg.div_const 2) ((K.deriv2_Y t).neg.div_const 2)
      (hasDerivAt_const t 0)).congr_deriv ?_
    have h4 := (hr t).ne'
    rw [e1, Finset.sum_pair (by decide), n01, m0, m2, zero_div, zero_smul, add_zero, b0, b1,
      hsub, hsmul]
    ext i; fin_cases i <;> simp <;> field_simp <;> ring
  have w2 (t : ℝ) : HasDerivAt (velocities e E v 2) (∑ j ∈ Finset.univ.erase 2,
      ((![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) j / ‖bodies e E z j t - bodies e E z 2 t‖ ^ 3) •
        (bodies e E z j t - bodies e E z 2 t)) t := by
    refine (hasDerivAt_space (hasDerivAt_const t 0) (hasDerivAt_const t 0) (h.dv t)).congr_deriv ?_
    have h5 := (hpos t).ne'
    have h6 := (sqrt_pos.mpr (hpos t)).ne'
    rw [e2, Finset.sum_pair (by decide), n02, n12, m0, m1, b0, b1, b2, hsub, hsub, hsmul, hsmul,
      hadd, hcube, zero_add]
    ext i; fin_cases i <;> simp <;> field_simp <;> ring
  have a01 (t : ℝ) : bodies e E z 0 t ≠ bodies e E z 1 t := fun heq =>
    (hr t).ne' (by rw [← n01 t, heq, sub_self, norm_zero])
  have a02 (t : ℝ) : bodies e E z 0 t ≠ bodies e E z 2 t := fun heq =>
    (sqrt_pos.mpr (hpos t)).ne' (by rw [← n02 t, heq, sub_self, norm_zero])
  have a12 (t : ℝ) : bodies e E z 1 t ≠ bodies e E z 2 t := fun heq =>
    (sqrt_pos.mpr (hpos t)).ne' (by rw [← n12 t, heq, sub_self, norm_zero])
  refine ⟨fun i t => ?_, fun i t => ?_, fun i j t hij => ?_⟩
  · fin_cases i
    exacts [v0 t, v1 t, v2 t]
  · fin_cases i
    exacts [w0 t, w1 t, w2 t]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, a01 t, a02 t, (a01 t).symm, absurd rfl hij, a12 t, (a02 t).symm,
      (a12 t).symm, absurd rfl hij]

end Sitnikov

/-- **Oscillatory motions exist for every eccentricity.**  For every `0 < e < 1` Newton's
equations with masses `1/2, 1/2, 0` have a solution, defined for all times, in which the
distance of the primaries is that of a Kepler ellipse of eccentricity `e`, and the third body is
unbounded and passes through the centre of mass infinitely often, both at arbitrarily late and
at arbitrarily early times. -/
theorem sitnikov_oscillatory {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∃ (q v : Fin 3 → ℝ → Space) (E : ℝ → ℝ), NBody ![1 / 2, 1 / 2, 0] q v ∧
      (∀ t, E t - e * sin (E t) = t ∧ ‖q 0 t - q 1 t‖ = 1 - e * cos (E t)) ∧
      (∀ R T, ∃ t, T ≤ t ∧ R < ‖q 2 t‖) ∧ (∀ T, ∃ t, T ≤ t ∧ q 2 t = 0) ∧
      (∀ R T, ∃ t, t ≤ T ∧ R < ‖q 2 t‖) ∧ ∀ T, ∃ t, t ≤ T ∧ q 2 t = 0 := by
  obtain ⟨E, z, v, K, hM, h2, h3, h4, h5⟩ := Sitnikov.exists_oscillatory_two_sided h0 h1
  have hnorm (t : ℝ) : ‖Sitnikov.bodies e E z 2 t‖ = |z t| := by
    show ‖(!₂[0, 0, z t] : Space)‖ = |z t|
    rw [norm_space]; simp [sqrt_sq_eq_abs]
  have hzero {t : ℝ} (hz : z t = 0) : Sitnikov.bodies e E z 2 t = 0 := by
    rw [← norm_eq_zero, hnorm, hz, abs_zero]
  refine ⟨Sitnikov.bodies e E z, Sitnikov.velocities e E v, E, Sitnikov.nbody_of_motion K hM,
    fun t => ⟨K.eq t, ?_⟩, fun R T => ?_, fun T => ?_, fun R T => ?_, fun T => ?_⟩
  · have hr := (Sitnikov.e_cos_lt_one K.pos K.lt_one (E t)).le
    have h2 : Sitnikov.bodies e E z 0 t - Sitnikov.bodies e E z 1 t
        = !₂[Sitnikov.keplerX e E t, Sitnikov.keplerY e E t, 0] := by
      ext i; fin_cases i <;> simp [Sitnikov.bodies] <;> ring
    rw [h2, norm_space, zero_pow two_ne_zero, add_zero, K.radius_sq, sqrt_sq hr]
  · obtain ⟨t, ht, hR⟩ := h2 R T
    exact ⟨t, ht, by rwa [hnorm]⟩
  · obtain ⟨t, ht, hz⟩ := h3 T
    exact ⟨t, ht, hzero hz⟩
  · obtain ⟨t, ht, hR⟩ := h4 R T
    exact ⟨t, ht, by rwa [hnorm]⟩
  · obtain ⟨t, ht, hz⟩ := h5 T
    exact ⟨t, ht, hzero hz⟩

end ThreeBody

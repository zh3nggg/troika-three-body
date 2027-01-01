import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The closest pair stays the closest pair

Three bodies of arbitrary positive masses move under Newton's law in the barycentric frame, with
energy `h < 0` and angular momentum `J`.  Let `P = m₀ m₁ + m₀ m₂ + m₁ m₂` and let `M` be the total
mass.  If `J² |h| > 2 P³ / M`, then a pair that is strictly closest at one time is strictly closest
at all times: there is no exchange of partners, ever.

Proof (Hill, Sundman).  When the shortest side `s` is attained twice, the third side is at most
`2 s`.  Then the moment of inertia is at most `4 s² P / M`, the potential at most `P / s`, and
Sundman's inequality bounds `J² |h|` by `2 P³ / M`.  The angular momentum enters through a
skew-symmetric contraction `A`, so that the argument holds in every dimension.
-/

open Set Filter Topology Real

open scoped RealInnerProductSpace

namespace ThreeBody.Hill

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Newton's equations for three bodies without collisions, in the barycentric frame. -/
structure Motion (m₀ m₁ m₂ : ℝ) (q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → V) : Prop where
  dq₀ : ∀ t, HasDerivAt q₀ (v₀ t) t
  dq₁ : ∀ t, HasDerivAt q₁ (v₁ t) t
  dq₂ : ∀ t, HasDerivAt q₂ (v₂ t) t
  dv₀ : ∀ t, HasDerivAt v₀ ((m₁ / ‖q₁ t - q₀ t‖ ^ 3) • (q₁ t - q₀ t)
    + (m₂ / ‖q₂ t - q₀ t‖ ^ 3) • (q₂ t - q₀ t)) t
  dv₁ : ∀ t, HasDerivAt v₁ ((m₀ / ‖q₁ t - q₀ t‖ ^ 3) • (q₀ t - q₁ t)
    + (m₂ / ‖q₂ t - q₁ t‖ ^ 3) • (q₂ t - q₁ t)) t
  dv₂ : ∀ t, HasDerivAt v₂ ((m₀ / ‖q₂ t - q₀ t‖ ^ 3) • (q₀ t - q₂ t)
    + (m₁ / ‖q₂ t - q₁ t‖ ^ 3) • (q₁ t - q₂ t)) t
  ne₀₁ : ∀ t, q₁ t - q₀ t ≠ 0
  ne₀₂ : ∀ t, q₂ t - q₀ t ≠ 0
  ne₁₂ : ∀ t, q₂ t - q₁ t ≠ 0
  centre : ∀ t, m₀ • q₀ t + m₁ • q₁ t + m₂ • q₂ t = 0

lemma hasDerivAt_inv_norm {f : ℝ → V} {f' : V} {t : ℝ} (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun t => 1 / ‖f t‖) (-(⟪f t, f'⟫ / ‖f t‖ ^ 3)) t := by
  have hn : 0 < ‖f t‖ := norm_pos_iff.mpr h0
  have h1 : HasDerivAt (fun t => √(‖f t‖ ^ 2)) _ t := hf.norm_sq.sqrt (by positivity)
  have h2 : (fun t => √(‖f t‖ ^ 2)) = fun t => ‖f t‖ := by
    funext s; exact sqrt_sq (norm_nonneg _)
  rw [h2, sqrt_sq hn.le] at h1
  have h3 := h1.inv hn.ne'
  simp only [one_div]
  refine h3.congr_deriv ?_
  field_simp

section

variable {m₀ m₁ m₂ : ℝ} {q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → V}

/-- Energy. -/
noncomputable def energy (m₀ m₁ m₂ : ℝ) (q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → V) (t : ℝ) : ℝ :=
  (m₀ * ‖v₀ t‖ ^ 2 + m₁ * ‖v₁ t‖ ^ 2 + m₂ * ‖v₂ t‖ ^ 2) / 2
    - (m₀ * m₁ * (1 / ‖q₁ t - q₀ t‖) + m₀ * m₂ * (1 / ‖q₂ t - q₀ t‖)
      + m₁ * m₂ * (1 / ‖q₂ t - q₁ t‖))

/-- The angular momentum contracted with `A`. -/
noncomputable def spin (A : V →L[ℝ] V) (m₀ m₁ m₂ : ℝ) (q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → V) (t : ℝ) : ℝ :=
  m₀ * ⟪A (q₀ t), v₀ t⟫ + m₁ * ⟪A (q₁ t), v₁ t⟫ + m₂ * ⟪A (q₂ t), v₂ t⟫

namespace Motion

variable (H : Motion m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂)
include H

theorem energy_const (s t : ℝ) :
    energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ s = energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t := by
  have h (t : ℝ) : HasDerivAt (energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂) 0 t := by
    have e0 := ((H.dv₀ t).norm_sq).const_mul m₀
    have e1 := ((H.dv₁ t).norm_sq).const_mul m₁
    have e2 := ((H.dv₂ t).norm_sq).const_mul m₂
    have u01 := (hasDerivAt_inv_norm ((H.dq₁ t).sub (H.dq₀ t)) (H.ne₀₁ t)).const_mul (m₀ * m₁)
    have u02 := (hasDerivAt_inv_norm ((H.dq₂ t).sub (H.dq₀ t)) (H.ne₀₂ t)).const_mul (m₀ * m₂)
    have u12 := (hasDerivAt_inv_norm ((H.dq₂ t).sub (H.dq₁ t)) (H.ne₁₂ t)).const_mul (m₁ * m₂)
    refine ((((e0.add e1).add e2).div_const 2).sub ((u01.add u02).add u12)).congr_deriv ?_
    simp only [Pi.sub_apply, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_comm (v₀ t), real_inner_comm (v₁ t), real_inner_comm (v₂ t)]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s t

theorem spin_const {A : V →L[ℝ] V} (hA : ∀ x, ⟪A x, x⟫ = 0) (s t : ℝ) :
    spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ s = spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t := by
  have skew (x y : V) : ⟪A x, y⟫ = -⟪A y, x⟫ := by
    have := hA (x + y)
    simp only [map_add, inner_add_left, inner_add_right, hA] at this
    linarith
  have h (t : ℝ) : HasDerivAt (spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂) 0 t := by
    have d (q : ℝ → V) (v : V) (hq : HasDerivAt q v t) : HasDerivAt (fun t => A (q t)) (A v) t :=
      A.hasFDerivAt.comp_hasDerivAt t hq
    have e0 := ((d _ _ (H.dq₀ t)).inner ℝ (H.dv₀ t)).const_mul m₀
    have e1 := ((d _ _ (H.dq₁ t)).inner ℝ (H.dv₁ t)).const_mul m₁
    have e2 := ((d _ _ (H.dq₂ t)).inner ℝ (H.dv₂ t)).const_mul m₂
    refine ((e0.add e1).add e2).congr_deriv ?_
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hA]
    rw [skew (q₁ t) (q₀ t), skew (q₂ t) (q₀ t), skew (q₂ t) (q₁ t)]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s t

/-- Lagrange's identity: the moment of inertia in terms of the mutual distances. -/
lemma inertia (t : ℝ) : (m₀ + m₁ + m₂) * (m₀ * ‖q₀ t‖ ^ 2 + m₁ * ‖q₁ t‖ ^ 2 + m₂ * ‖q₂ t‖ ^ 2)
    = m₀ * m₁ * ‖q₁ t - q₀ t‖ ^ 2 + m₀ * m₂ * ‖q₂ t - q₀ t‖ ^ 2
      + m₁ * m₂ * ‖q₂ t - q₁ t‖ ^ 2 := by
  have h : ‖m₀ • q₀ t + m₁ • q₁ t + m₂ • q₂ t‖ ^ 2 = 0 := by rw [H.centre t]; simp
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right] at h ⊢
  rw [real_inner_comm (q₀ t) (q₁ t), real_inner_comm (q₀ t) (q₂ t),
    real_inner_comm (q₁ t) (q₂ t)] at h ⊢
  linear_combination h

omit H in
/-- Sundman's inequality. -/
lemma sundman {A : V →L[ℝ] V} (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂)
    (t : ℝ) : spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t ^ 2
      ≤ (m₀ * ‖q₀ t‖ ^ 2 + m₁ * ‖q₁ t‖ ^ 2 + m₂ * ‖q₂ t‖ ^ 2)
        * (m₀ * ‖v₀ t‖ ^ 2 + m₁ * ‖v₁ t‖ ^ 2 + m₂ * ‖v₂ t‖ ^ 2) := by
  have b (x y : V) : |⟪A x, y⟫| ≤ ‖x‖ * ‖y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _))
  have h3 : |spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t|
      ≤ m₀ * (‖q₀ t‖ * ‖v₀ t‖) + m₁ * (‖q₁ t‖ * ‖v₁ t‖) + m₂ * (‖q₂ t‖ * ‖v₂ t‖) := by
    have a0 := abs_le.mp (b (q₀ t) (v₀ t))
    have a1 := abs_le.mp (b (q₁ t) (v₁ t))
    have a2 := abs_le.mp (b (q₂ t) (v₂ t))
    unfold spin
    rw [abs_le]; constructor <;> nlinarith
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans ?_
  nlinarith [mul_nonneg (mul_pos h0 h1).le (sq_nonneg (‖q₀ t‖ * ‖v₁ t‖ - ‖q₁ t‖ * ‖v₀ t‖)),
    mul_nonneg (mul_pos h0 h2).le (sq_nonneg (‖q₀ t‖ * ‖v₂ t‖ - ‖q₂ t‖ * ‖v₀ t‖)),
    mul_nonneg (mul_pos h1 h2).le (sq_nonneg (‖q₁ t‖ * ‖v₂ t‖ - ‖q₂ t‖ * ‖v₁ t‖))]

/-- If no pair is strictly closest to the exclusion of both others, `J² |h|` is not large. -/
lemma bound_of_tie {A : V →L[ℝ] V} (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (h0 : 0 < m₀) (h1 : 0 < m₁)
    (h2 : 0 < m₂) {t s : ℝ} (hh : energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t < 0) (hs : 0 < s)
    (a : s ≤ ‖q₁ t - q₀ t‖) (a' : ‖q₁ t - q₀ t‖ ≤ 2 * s) (b : s ≤ ‖q₂ t - q₀ t‖)
    (b' : ‖q₂ t - q₀ t‖ ≤ 2 * s) (c : s ≤ ‖q₂ t - q₁ t‖) (c' : ‖q₂ t - q₁ t‖ ≤ 2 * s) :
    spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t ^ 2 * -energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t
      * (m₀ + m₁ + m₂) ≤ 2 * (m₀ * m₁ + m₀ * m₂ + m₁ * m₂) ^ 3 := by
  have hS := sundman (q₀ := q₀) (q₁ := q₁) (q₂ := q₂) (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) hA h0 h1 h2 t
  have hI := H.inertia t
  set J := spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t
  set h := energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t with hdef
  set I := m₀ * ‖q₀ t‖ ^ 2 + m₁ * ‖q₁ t‖ ^ 2 + m₂ * ‖q₂ t‖ ^ 2
  set W := m₀ * ‖v₀ t‖ ^ 2 + m₁ * ‖v₁ t‖ ^ 2 + m₂ * ‖v₂ t‖ ^ 2
  have hW : 0 ≤ W := by positivity
  set P := m₀ * m₁ + m₀ * m₂ + m₁ * m₂
  have p01 := mul_pos h0 h1
  have p02 := mul_pos h0 h2
  have p12 := mul_pos h1 h2
  have hP : 0 < P := by positivity
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  have sq (x : ℝ) (h1 : s ≤ x) (h2 : x ≤ 2 * s) : x ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  have inv (x : ℝ) (h1 : s ≤ x) : 1 / x ≤ 1 / s := one_div_le_one_div_of_le hs h1
  have hI' : (m₀ + m₁ + m₂) * I ≤ 4 * s ^ 2 * P := by
    rw [hI]
    have := mul_le_mul_of_nonneg_left (sq _ a a') p01.le
    have := mul_le_mul_of_nonneg_left (sq _ b b') p02.le
    have := mul_le_mul_of_nonneg_left (sq _ c c') p12.le
    simp only [P]; linarith
  have hW' : W * s ≤ 2 * (h * s + P) := by
    have e1 : W / 2 = h + (m₀ * m₁ * (1 / ‖q₁ t - q₀ t‖) + m₀ * m₂ * (1 / ‖q₂ t - q₀ t‖)
        + m₁ * m₂ * (1 / ‖q₂ t - q₁ t‖)) := by rw [hdef]; unfold energy; ring
    have := mul_le_mul_of_nonneg_left (inv _ a) p01.le
    have := mul_le_mul_of_nonneg_left (inv _ b) p02.le
    have := mul_le_mul_of_nonneg_left (inv _ c) p12.le
    have e2 : W / 2 ≤ h + P * (1 / s) := by simp only [P]; linarith
    have e3 := mul_le_mul_of_nonneg_right e2 hs.le
    have e4 : (h + P * (1 / s)) * s = h * s + P := by field_simp
    linarith
  have k1 : J ^ 2 * (m₀ + m₁ + m₂) ≤ 4 * s ^ 2 * P * W := by
    calc J ^ 2 * (m₀ + m₁ + m₂) ≤ I * W * (m₀ + m₁ + m₂) := mul_le_mul_of_nonneg_right hS hM.le
      _ = (m₀ + m₁ + m₂) * I * W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hI' hW
  have k2 : 4 * s ^ 2 * P * W ≤ 8 * P * s * (h * s + P) := by
    have := mul_le_mul_of_nonneg_left hW' (by positivity : 0 ≤ 4 * s * P)
    linarith
  have k3 := mul_le_mul_of_nonneg_right (k1.trans k2) (neg_pos.mpr hh).le
  have k4 : 8 * P * s * (h * s + P) * -h ≤ 2 * P ^ 3 := by
    nlinarith [mul_nonneg hP.le (sq_nonneg (2 * (h * s) + P))]
  linarith

/-- **No exchange, ever.**  If `J² |h| > 2 P³ / M`, the closest pair stays the closest pair. -/
theorem closest_pair {A : V →L[ℝ] V} (hA : ∀ x, ⟪A x, x⟫ = 0) (hA' : ∀ x, ‖A x‖ ≤ ‖x‖)
    (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂) {t₀ : ℝ}
    (hh : energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t₀ < 0)
    (hJ : 2 * (m₀ * m₁ + m₀ * m₂ + m₁ * m₂) ^ 3 / (m₀ + m₁ + m₂)
      < spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t₀ ^ 2 * |energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t₀|)
    (h02 : ‖q₁ t₀ - q₀ t₀‖ < ‖q₂ t₀ - q₀ t₀‖) (h12 : ‖q₁ t₀ - q₀ t₀‖ < ‖q₂ t₀ - q₁ t₀‖) (t : ℝ) :
    ‖q₁ t - q₀ t‖ < ‖q₂ t - q₀ t‖ ∧ ‖q₁ t - q₀ t‖ < ‖q₂ t - q₁ t‖ := by
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  have c0 : Continuous q₀ := continuous_iff_continuousAt.mpr fun t => (H.dq₀ t).continuousAt
  have c1 : Continuous q₁ := continuous_iff_continuousAt.mpr fun t => (H.dq₁ t).continuousAt
  have c2 : Continuous q₂ := continuous_iff_continuousAt.mpr fun t => (H.dq₂ t).continuousAt
  set D : ℝ → ℝ := fun t => min ‖q₂ t - q₀ t‖ ‖q₂ t - q₁ t‖ - ‖q₁ t - q₀ t‖ with hD
  have hDc : Continuous D := by fun_prop
  have hne : ∀ t, D t ≠ 0 := by
    intro t ht
    have hmin : min ‖q₂ t - q₀ t‖ ‖q₂ t - q₁ t‖ = ‖q₁ t - q₀ t‖ := sub_eq_zero.mp ht
    have hs := norm_pos_iff.mpr (H.ne₀₁ t)
    have l1 : ‖q₁ t - q₀ t‖ ≤ ‖q₂ t - q₀ t‖ := hmin ▸ min_le_left _ _
    have l2 : ‖q₁ t - q₀ t‖ ≤ ‖q₂ t - q₁ t‖ := hmin ▸ min_le_right _ _
    have t1 : ‖q₂ t - q₀ t‖ ≤ ‖q₂ t - q₁ t‖ + ‖q₁ t - q₀ t‖ := by
      simpa using norm_add_le (q₂ t - q₁ t) (q₁ t - q₀ t)
    have t2 : ‖q₂ t - q₁ t‖ ≤ ‖q₂ t - q₀ t‖ + ‖q₁ t - q₀ t‖ := by
      simpa using norm_sub_le (q₂ t - q₀ t) (q₁ t - q₀ t)
    have u : ‖q₂ t - q₀ t‖ ≤ 2 * ‖q₁ t - q₀ t‖ ∧ ‖q₂ t - q₁ t‖ ≤ 2 * ‖q₁ t - q₀ t‖ := by
      rcases min_choice ‖q₂ t - q₀ t‖ ‖q₂ t - q₁ t‖ with h | h <;> rw [h] at hmin <;>
        constructor <;> linarith
    have k := H.bound_of_tie hA' h0 h1 h2 (t := t) (by rwa [H.energy_const t t₀]) hs le_rfl
      (by linarith) l1 u.1 l2 u.2
    rw [H.energy_const t t₀, H.spin_const hA t t₀] at k
    rw [div_lt_iff₀ hM, abs_of_neg hh] at hJ
    linarith
  have hpos : 0 < D t := by
    have h3 : 0 < D t₀ := sub_pos.mpr (lt_min h02 h12)
    by_contra hcon
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hDc ⟨t, not_lt.mp hcon⟩ ⟨t₀, h3.le⟩
    exact hne x hx
  exact lt_min_iff.mp (sub_pos.mp hpos)

end Motion

end

end ThreeBody.Hill

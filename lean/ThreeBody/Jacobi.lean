import ThreeBody.HillDistance

/-!
# Three bodies in Jacobi coordinates

`x = q₁ - q₀`, `r = q₂ - (m₀ q₀ + m₁ q₁)/(m₀ + m₁)`, with momenta `p = μ x'`, `P = ν r'`.  The bodies
`0, 1` form the close pair.  The distances of the third body are `r + (m₁/(m₀+m₁)) x` and
`r - (m₀/(m₀+m₁)) x`.
-/

open Real

open scoped RealInnerProductSpace

namespace ThreeBody.Hill

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m₀ m₁ m₂ : ℝ} {q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → V}

/-- Relative vector of the pair. -/
def jx (q₀ q₁ : ℝ → V) (t : ℝ) : V := q₁ t - q₀ t

/-- Vector from the centre of mass of the pair to the third body. -/
noncomputable def jr (m₀ m₁ : ℝ) (q₀ q₁ q₂ : ℝ → V) (t : ℝ) : V :=
  q₂ t - (m₀ / (m₀ + m₁)) • q₀ t - (m₁ / (m₀ + m₁)) • q₁ t

lemma side₀ (h : m₀ + m₁ ≠ 0) (t : ℝ) :
    jr m₀ m₁ q₀ q₁ q₂ t + (m₁ / (m₀ + m₁)) • jx q₀ q₁ t = q₂ t - q₀ t := by
  unfold jr jx
  match_scalars <;> field_simp <;> ring

lemma side₁ (h : m₀ + m₁ ≠ 0) (t : ℝ) :
    jr m₀ m₁ q₀ q₁ q₂ t + (-(m₀ / (m₀ + m₁))) • jx q₀ q₁ t = q₂ t - q₁ t := by
  unfold jr jx
  match_scalars <;> field_simp <;> ring

/-- The gradients of the potential of the third body. -/
noncomputable def forceX (m₀ m₁ m₂ : ℝ) (q₀ q₁ q₂ : ℝ → V) (t : ℝ) : V :=
  (m₀ * m₂ * (m₁ / (m₀ + m₁)) / ‖q₂ t - q₀ t‖ ^ 3) • (q₂ t - q₀ t)
    + (m₁ * m₂ * (-(m₀ / (m₀ + m₁))) / ‖q₂ t - q₁ t‖ ^ 3) • (q₂ t - q₁ t)

noncomputable def forceR (m₀ m₁ m₂ : ℝ) (q₀ q₁ q₂ : ℝ → V) (t : ℝ) : V :=
  (m₀ * m₂ / ‖q₂ t - q₀ t‖ ^ 3) • (q₂ t - q₀ t) + (m₁ * m₂ / ‖q₂ t - q₁ t‖ ^ 3) • (q₂ t - q₁ t)

namespace Motion

variable (H : Motion m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂)
include H

lemma d_jx (t : ℝ) : HasDerivAt (jx q₀ q₁) (jx v₀ v₁ t) t := (H.dq₁ t).sub (H.dq₀ t)

lemma d_jr (t : ℝ) : HasDerivAt (jr m₀ m₁ q₀ q₁ q₂) (jr m₀ m₁ v₀ v₁ v₂ t) t :=
  ((H.dq₂ t).sub ((H.dq₀ t).const_smul _)).sub ((H.dq₁ t).const_smul _)

/-- The equation of the pair: Kepler force and the force of the third body. -/
lemma d_jp (h : m₀ + m₁ ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => (m₀ * m₁ / (m₀ + m₁)) • jx v₀ v₁ t)
      (-(m₀ * m₁ / ‖jx q₀ q₁ t‖ ^ 3) • jx q₀ q₁ t - forceX m₀ m₁ m₂ q₀ q₁ q₂ t) t := by
  refine (((H.dv₁ t).sub (H.dv₀ t)).const_smul (m₀ * m₁ / (m₀ + m₁))).congr_deriv ?_
  unfold forceX jx
  generalize ‖q₁ t - q₀ t‖ ^ 3 = a
  generalize ‖q₂ t - q₀ t‖ ^ 3 = b
  generalize ‖q₂ t - q₁ t‖ ^ 3 = c
  simp only [div_eq_mul_inv]
  have e : (m₀ + m₁) * (m₀ + m₁)⁻¹ = 1 := mul_inv_cancel₀ h
  match_scalars
  · linear_combination (m₀ * m₁ * a⁻¹) * e
  · linear_combination (-(m₀ * m₁ * a⁻¹)) * e
  · ring

/-- The equation of the third body. -/
lemma d_jP (h : m₀ + m₁ ≠ 0) (h' : m₀ + m₁ + m₂ ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂)) • jr m₀ m₁ v₀ v₁ v₂ t)
      (-forceR m₀ m₁ m₂ q₀ q₁ q₂ t) t := by
  refine ((((H.dv₂ t).sub ((H.dv₀ t).const_smul (m₀ / (m₀ + m₁)))).sub
    ((H.dv₁ t).const_smul (m₁ / (m₀ + m₁)))).const_smul
      (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂))).congr_deriv ?_
  unfold forceR
  generalize ‖q₁ t - q₀ t‖ ^ 3 = a
  generalize ‖q₂ t - q₀ t‖ ^ 3 = b
  generalize ‖q₂ t - q₁ t‖ ^ 3 = c
  simp only [div_eq_mul_inv (b := a), div_eq_mul_inv (b := b), div_eq_mul_inv (b := c)]
  match_scalars <;> field_simp <;> ring

omit H in
/-- Solving for the three vectors when the centre of mass is at the origin. -/
lemma jacobi_split (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂) {a b c : V}
    (h : m₀ • a + m₁ • b + m₂ • c = 0) :
    a = -(m₂ / (m₀ + m₁ + m₂)) • (c - (m₀ / (m₀ + m₁)) • a - (m₁ / (m₀ + m₁)) • b)
        - (m₁ / (m₀ + m₁)) • (b - a) ∧
    b = -(m₂ / (m₀ + m₁ + m₂)) • (c - (m₀ / (m₀ + m₁)) • a - (m₁ / (m₀ + m₁)) • b)
        + (m₀ / (m₀ + m₁)) • (b - a) ∧
    c = ((m₀ + m₁) / (m₀ + m₁ + m₂)) • (c - (m₀ / (m₀ + m₁)) • a - (m₁ / (m₀ + m₁)) • b) := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  have h3 : c = -(m₀ / m₂) • a - (m₁ / m₂) • b := by
    have : m₂ • c = -(m₀ • a) - m₁ • b := by rw [← sub_eq_zero, ← h]; module
    rw [← inv_smul_smul₀ h2.ne' c, this]; module
  subst h3
  refine ⟨?_, ?_, ?_⟩
  all_goals match_scalars <;> field_simp <;> ring

/-- The energy in Jacobi coordinates. -/
lemma energy_jacobi (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂) (t : ℝ) :
    energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t
      + m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂) * ‖jr m₀ m₁ v₀ v₁ v₂ t‖ ^ 2 / 2
      - (m₀ * m₂ / ‖q₂ t - q₀ t‖ + m₁ * m₂ / ‖q₂ t - q₁ t‖) := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  obtain ⟨a0, a1, a2⟩ := jacobi_split h0 h1 h2 (H.centre_speed t)
  have hkin : m₀ * ‖v₀ t‖ ^ 2 + m₁ * ‖v₁ t‖ ^ 2 + m₂ * ‖v₂ t‖ ^ 2
      = m₀ * m₁ / (m₀ + m₁) * ‖v₁ t - v₀ t‖ ^ 2
        + m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂) * ‖jr m₀ m₁ v₀ v₁ v₂ t‖ ^ 2 := by
    change _ = _ + _ * ‖v₂ t - (m₀ / (m₀ + m₁)) • v₀ t - (m₁ / (m₀ + m₁)) • v₁ t‖ ^ 2
    generalize hs : v₂ t - (m₀ / (m₀ + m₁)) • v₀ t - (m₁ / (m₀ + m₁)) • v₁ t = s at *
    generalize hu : v₁ t - v₀ t = u at *
    rw [a0, a1, a2]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u s]
    field_simp; ring
  unfold energy innerEnergy
  rw [hkin]; ring

/-- The angular momentum in Jacobi coordinates. -/
lemma spin_jacobi (A : V →L[ℝ] V) (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂) (t : ℝ) :
    spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t
      = m₀ * m₁ / (m₀ + m₁) * ⟪A (jx q₀ q₁ t), jx v₀ v₁ t⟫
        + m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂) * ⟪A (jr m₀ m₁ q₀ q₁ q₂ t), jr m₀ m₁ v₀ v₁ v₂ t⟫ := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  obtain ⟨a0, a1, a2⟩ := jacobi_split h0 h1 h2 (H.centre t)
  obtain ⟨b0, b1, b2⟩ := jacobi_split h0 h1 h2 (H.centre_speed t)
  unfold spin jr jx
  generalize v₂ t - (m₀ / (m₀ + m₁)) • v₀ t - (m₁ / (m₀ + m₁)) • v₁ t = s at *
  generalize v₁ t - v₀ t = u at *
  generalize q₂ t - (m₀ / (m₀ + m₁)) • q₀ t - (m₁ / (m₀ + m₁)) • q₁ t = r at *
  generalize q₁ t - q₀ t = x at *
  rw [a0, a1, a2, b0, b1, b2]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  field_simp; ring

end Motion

end ThreeBody.Hill

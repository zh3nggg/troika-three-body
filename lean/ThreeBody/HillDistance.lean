import ThreeBody.HillStability

/-!
# The angular momentum keeps the third body away

Let the inner pair have osculating energy `E₁` with `h ≤ E₁ ≤ -e < 0`, and let the distances of the
third body from the two others lie between `d` and `2 d`.  Then
`(J - k √(μ₁ / (2 e)))² ≤ 8 μ₂ k₂ d`, where `k = m₀ m₁`, `k₂ = m₂ (m₀ + m₁)` and `μ₁, μ₂` are the
reduced masses.  The inner pair can take at most `k √(μ₁ / (2 e))` of the angular momentum, the rest
must be carried by the third body, and a body that is not faster than parabolic can do so only far
away.
-/

open Real

open scoped RealInnerProductSpace

namespace ThreeBody.Hill

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m₀ m₁ m₂ : ℝ} {q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → V}

/-- Osculating energy of the inner pair. -/
noncomputable def innerEnergy (m₀ m₁ : ℝ) (q₀ q₁ v₀ v₁ : ℝ → V) (t : ℝ) : ℝ :=
  m₀ * m₁ / (m₀ + m₁) * ‖v₁ t - v₀ t‖ ^ 2 / 2 - m₀ * m₁ / ‖q₁ t - q₀ t‖

/-- A Kepler pair of energy at most `-e` has bounded angular momentum. -/
lemma inner_bound {μ k e x u : ℝ} (hμ : 0 < μ) (he : 0 < e) (hx : 0 < x) (hk : 0 < k)
    (h : μ * u ^ 2 / 2 - k / x ≤ -e) : μ * (x * u) ≤ k * √(μ / (2 * e)) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow k, sq_sqrt (by positivity)]
  have h1 : (μ * u ^ 2 / 2 - k / x) * x ^ 2 ≤ -e * x ^ 2 :=
    mul_le_mul_of_nonneg_right h (sq_nonneg x)
  have h2 : (μ * u ^ 2 / 2 - k / x) * x ^ 2 = μ * u ^ 2 / 2 * x ^ 2 - k * x := by field_simp
  have h3 : k ^ 2 * (μ / (2 * e)) = μ * (k ^ 2 / (2 * e)) := by ring
  have h4 : μ * u ^ 2 * x ^ 2 ≤ k ^ 2 / (2 * e) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * e * x - k)]
  rw [h3, show (μ * (x * u)) ^ 2 = μ * (μ * u ^ 2 * x ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left h4 hμ.le

namespace Motion

variable (H : Motion m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂)
include H

lemma centre_speed (t : ℝ) : m₀ • v₀ t + m₁ • v₁ t + m₂ • v₂ t = 0 := by
  have h := (((H.dq₀ t).const_smul m₀).add ((H.dq₁ t).const_smul m₁)).add ((H.dq₂ t).const_smul m₂)
  have h2 : (m₀ • q₀ + m₁ • q₁ + m₂ • q₂ : ℝ → V) = fun _ => 0 := funext H.centre
  rw [h2] at h
  exact h.unique (hasDerivAt_const t (0 : V))

/-- **The third body stays far away.** -/
theorem distance {A : V →L[ℝ] V} (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂)
    {t e d : ℝ} (he : 0 < e) (hd : 0 < d) (d0 : d ≤ ‖q₂ t - q₀ t‖)
    (d1 : d ≤ ‖q₂ t - q₁ t‖) (d2 : ‖q₂ t - q₀ t‖ ≤ 2 * d) (d3 : ‖q₂ t - q₁ t‖ ≤ 2 * d)
    (hi : innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t ≤ -e)
    (ho : energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t ≤ innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t)
    (hJ : m₀ * m₁ * √(m₀ * m₁ / (m₀ + m₁) / (2 * e)) ≤ |spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t|) :
    (|spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t| - m₀ * m₁ * √(m₀ * m₁ / (m₀ + m₁) / (2 * e))) ^ 2
      ≤ 8 * (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂)) * (m₂ * (m₀ + m₁)) * d := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  set μ := m₀ * m₁ / (m₀ + m₁) with hμ
  have μpos : 0 < μ := by positivity
  set κ := m₂ * (m₀ + m₁ + m₂) / (m₀ + m₁) with hκ
  have κpos : 0 < κ := by positivity
  -- positions and velocities of the pair in terms of the relative ones
  have split (a b c : V) (h : m₀ • a + m₁ • b + m₂ • c = 0) :
      a = -(m₂ / (m₀ + m₁)) • c - (m₁ / (m₀ + m₁)) • (b - a)
        ∧ b = -(m₂ / (m₀ + m₁)) • c + (m₀ / (m₀ + m₁)) • (b - a) := by
    have h3 : c = -(m₀ / m₂) • a - (m₁ / m₂) • b := by
      have : m₂ • c = -(m₀ • a) - m₁ • b := by rw [← sub_eq_zero, ← h]; module
      rw [← inv_smul_smul₀ h2.ne' c, this]; module
    subst h3
    constructor
    · match_scalars <;> field_simp <;> ring
    · match_scalars <;> field_simp <;> ring
  obtain ⟨a0, a1⟩ := split _ _ _ (H.centre t)
  obtain ⟨b0, b1⟩ := split _ _ _ (H.centre_speed t)
  set x := q₁ t - q₀ t with hxdef
  set u := v₁ t - v₀ t with hudef
  have hspin : spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = μ * ⟪A x, u⟫ + κ * ⟪A (q₂ t), v₂ t⟫ := by
    unfold spin
    rw [a0, a1, b0, b1]
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hμ, hκ]; field_simp; ring
  have hkin : m₀ * ‖v₀ t‖ ^ 2 + m₁ * ‖v₁ t‖ ^ 2 + m₂ * ‖v₂ t‖ ^ 2
      = μ * ‖u‖ ^ 2 + κ * ‖v₂ t‖ ^ 2 := by
    rw [b0, b1]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u (v₂ t)]
    rw [hμ, hκ]; field_simp; ring
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (H.ne₀₁ t)
  -- the third body is not faster than parabolic
  have hv : κ * ‖v₂ t‖ ^ 2 * d ≤ 2 * (m₂ * (m₀ + m₁)) := by
    have i0 := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hd d0) (mul_pos h0 h2).le
    have i1 := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hd d1) (mul_pos h1 h2).le
    unfold energy innerEnergy at ho
    rw [hkin, ← hμ, ← hudef, ← hxdef] at ho
    have e0 : m₀ * m₁ / ‖x‖ = m₀ * m₁ * (1 / ‖x‖) := by ring
    rw [e0] at ho
    have e1 : κ * ‖v₂ t‖ ^ 2 ≤ 2 * (m₂ * (m₀ + m₁)) * (1 / d) := by linarith
    have e2 := mul_le_mul_of_nonneg_right e1 hd.le
    have e3 : 2 * (m₂ * (m₀ + m₁)) * (1 / d) * d = 2 * (m₂ * (m₀ + m₁)) := by field_simp
    linarith
  -- its distance from the centre of mass
  have hq : ‖q₂ t‖ ≤ (m₀ + m₁) / (m₀ + m₁ + m₂) * (2 * d) := by
    have e1 : q₂ t = (m₀ / (m₀ + m₁ + m₂)) • (q₂ t - q₀ t)
        + (m₁ / (m₀ + m₁ + m₂)) • (q₂ t - q₁ t) := by
      have e2 := H.centre t
      have e3 : (m₀ / (m₀ + m₁ + m₂)) • (q₂ t - q₀ t) + (m₁ / (m₀ + m₁ + m₂)) • (q₂ t - q₁ t)
          = q₂ t - (m₀ + m₁ + m₂)⁻¹ • (m₀ • q₀ t + m₁ • q₁ t + m₂ • q₂ t) := by
        match_scalars <;> field_simp <;> ring
      rw [e3, e2]; simp
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]
    have f0 := mul_le_mul_of_nonneg_left d2 (by positivity : 0 ≤ m₀ / (m₀ + m₁ + m₂))
    have f1 := mul_le_mul_of_nonneg_left d3 (by positivity : 0 ≤ m₁ / (m₀ + m₁ + m₂))
    have f2 : (m₀ + m₁) / (m₀ + m₁ + m₂) * (2 * d)
        = m₀ / (m₀ + m₁ + m₂) * (2 * d) + m₁ / (m₀ + m₁ + m₂) * (2 * d) := by ring
    linarith
  have b (y w : V) : |⟪A y, w⟫| ≤ ‖y‖ * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hA y) (norm_nonneg _))
  have hin : μ * (‖x‖ * ‖u‖) ≤ m₀ * m₁ * √(μ / (2 * e)) :=
    inner_bound μpos he hxpos (mul_pos h0 h1) hi
  have hout : |spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t| - m₀ * m₁ * √(μ / (2 * e))
      ≤ κ * (‖q₂ t‖ * ‖v₂ t‖) := by
    have g1 := mul_le_mul_of_nonneg_left (b x u) μpos.le
    have g2 := mul_le_mul_of_nonneg_left (b (q₂ t) (v₂ t)) κpos.le
    have g3 := abs_add_le (μ * ⟪A x, u⟫) (κ * ⟪A (q₂ t), v₂ t⟫)
    rw [abs_mul, abs_mul, abs_of_pos μpos, abs_of_pos κpos] at g3
    rw [hspin]; linarith
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hJ) hout 2).trans ?_
  have w1 := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have w2 : (κ * (‖q₂ t‖ * ‖v₂ t‖)) ^ 2 = κ * ‖q₂ t‖ ^ 2 * (κ * ‖v₂ t‖ ^ 2) := by ring
  have w3 : κ * ‖q₂ t‖ ^ 2 ≤ 4 * (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂)) * d ^ 2 := by
    refine (mul_le_mul_of_nonneg_left w1 κpos.le).trans (le_of_eq ?_)
    rw [hκ]; field_simp; ring
  rw [w2]
  have w4 : 0 ≤ κ * ‖v₂ t‖ ^ 2 := by positivity
  calc κ * ‖q₂ t‖ ^ 2 * (κ * ‖v₂ t‖ ^ 2)
      ≤ 4 * (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂)) * d ^ 2 * (κ * ‖v₂ t‖ ^ 2) :=
        mul_le_mul_of_nonneg_right w3 w4
    _ = 4 * (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂)) * d * (κ * ‖v₂ t‖ ^ 2 * d) := by ring
    _ ≤ 4 * (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂)) * d * (2 * (m₂ * (m₀ + m₁))) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

end Motion

end ThreeBody.Hill

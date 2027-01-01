import ThreeBody.Jacobi

/-!
# The angular momentum confines the motion to the good region

All quantities of the three-body problem that the averaging argument needs, at a time at which the
pair `0, 1` is closest and its energy `E₁` satisfies `-η - b / J² ≤ E₁ ≤ -η / 4`, where `-η` is the
total energy and `J` the angular momentum.
-/

open Real

open scoped RealInnerProductSpace

namespace ThreeBody.Hill

/-- Angular momentum carried at most by the pair. -/
noncomputable def capG (m₀ m₁ η : ℝ) : ℝ := m₀ * m₁ * √(m₀ * m₁ / (m₀ + m₁) / (2 * (η / 4)))

/-- The distance of the third body is at least `capρ J²`. -/
noncomputable def capρ (m₀ m₁ m₂ b : ℝ) : ℝ :=
  min 1 (1 / (8 * (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂)) * (b + 2 * (m₂ * (m₀ + m₁)))))

/-- The energy of the outer motion is at most `capD / J²`. -/
noncomputable def capD (m₀ m₁ m₂ b : ℝ) : ℝ := b + 2 * (m₂ * (m₀ + m₁)) / capρ m₀ m₁ m₂ b

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m₀ m₁ m₂ : ℝ} {q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → V}

lemma capρ_pos (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂) {b : ℝ} (hb : 0 ≤ b) :
    0 < capρ m₀ m₁ m₂ b := lt_min one_pos (by positivity)

/-- Conclusions about one time. -/
structure Good (m₀ m₁ m₂ : ℝ) (q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → V) (η b J t : ℝ) : Prop where
  x_le : ‖jx q₀ q₁ t‖ ≤ 4 * (m₀ * m₁) / η
  r_ge : capρ m₀ m₁ m₂ b * J ^ 2 ≤ ‖jr m₀ m₁ q₀ q₁ q₂ t‖
  side₀ : ‖jr m₀ m₁ q₀ q₁ q₂ t‖ ≤ 2 * ‖q₂ t - q₀ t‖
  side₁ : ‖jr m₀ m₁ q₀ q₁ q₂ t‖ ≤ 2 * ‖q₂ t - q₁ t‖
  spin_x : m₀ * m₁ / (m₀ + m₁) * (‖jx q₀ q₁ t‖ * ‖jx v₀ v₁ t‖) ≤ capG m₀ m₁ η
  p_le : (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂) * ‖jr m₀ m₁ v₀ v₁ v₂ t‖) ^ 2
    ≤ 2 * (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂)) * capD m₀ m₁ m₂ b / J ^ 2
  outer : |innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t + η| ≤ capD m₀ m₁ m₂ b / J ^ 2

/-- A body that carries a given angular momentum with little energy is far away. -/
lemma far_of_carry {J b K ν r s : ℝ} (hJ : 0 < J) (hb : 0 ≤ b) (hK : 0 < K) (hν : 0 < ν) (hr : 0 < r)
    (carry : J / 2 ≤ ν * (r * s)) (kin : ν * s ^ 2 / 2 ≤ b / J ^ 2 + 2 * K / r) :
    min 1 (1 / (8 * ν * (b + 2 * K))) * J ^ 2 ≤ r := by
  have J2 : 0 < J ^ 2 := by positivity
  by_contra hcon
  push Not at hcon
  obtain ⟨y, ry⟩ : ∃ y, r = y * J ^ 2 := ⟨r / J ^ 2, by field_simp⟩
  have y0 : 0 < y := by rw [ry] at hr; exact pos_of_mul_pos_left hr J2.le
  rw [ry] at hcon
  have hy := lt_of_mul_lt_mul_right hcon J2.le
  have y1 : y < 1 := hy.trans_le (min_le_left _ _)
  have y2 : y < 1 / (8 * ν * (b + 2 * K)) := hy.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at y2
  have a1 : (J / 2) ^ 2 ≤ (ν * (r * s)) ^ 2 := pow_le_pow_left₀ (by positivity) carry 2
  have a2 : (ν * (r * s)) ^ 2 = 2 * ν * r ^ 2 * (ν * s ^ 2 / 2) := by ring
  have a3 := mul_le_mul_of_nonneg_left kin (by positivity : 0 ≤ 2 * ν * r ^ 2)
  have a4 : 2 * ν * r ^ 2 * (b / J ^ 2 + 2 * K / r) = 2 * ν * (b * y ^ 2 + 2 * K * y) * J ^ 2 := by
    rw [ry]; field_simp
  have a5 : 1 / 4 * J ^ 2 ≤ 2 * ν * (b * y ^ 2 + 2 * K * y) * J ^ 2 := by
    rw [← a4]; linarith
  have a6 := le_of_mul_le_mul_right a5 J2
  have a7 : b * y ^ 2 ≤ b * y := mul_le_mul_of_nonneg_left (by nlinarith) hb
  have a8 := mul_le_mul_of_nonneg_left a7 (by positivity : 0 ≤ 2 * ν)
  linarith

theorem Motion.good (H : Motion m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂) {A : V →L[ℝ] V}
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂) {η b J t : ℝ} (hη : 0 < η)
    (hb : 0 ≤ b) (hJ : 0 < J) (hG : 2 * capG m₀ m₁ η ≤ J)
    (spinJ : spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = J)
    (en : energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = -η)
    (c0 : ‖q₁ t - q₀ t‖ < ‖q₂ t - q₀ t‖) (c1 : ‖q₁ t - q₀ t‖ < ‖q₂ t - q₁ t‖)
    (lo : -η - b / J ^ 2 ≤ innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t)
    (hi : innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t ≤ -(η / 4)) :
    Good m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ η b J t := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  have hρ := capρ_pos h0 h1 h2 hb
  have hspin := H.spin_jacobi A h0 h1 h2 t
  have hen := H.energy_jacobi h0 h1 h2 t
  rw [spinJ] at hspin
  rw [en] at hen
  have s0 := side₀ (q₀ := q₀) (q₁ := q₁) (q₂ := q₂) hm.ne' t
  have s1 := side₁ (q₀ := q₀) (q₁ := q₁) (q₂ := q₂) hm.ne' t
  have hx0 : 0 < ‖jx q₀ q₁ t‖ := norm_pos_iff.mpr (H.ne₀₁ t)
  change ‖jx q₀ q₁ t‖ < _ at c0 c1
  have inn : innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t
      = m₀ * m₁ / (m₀ + m₁) * ‖jx v₀ v₁ t‖ ^ 2 / 2 - m₀ * m₁ / ‖jx q₀ q₁ t‖ := rfl
  have hsx : m₀ * m₁ / (m₀ + m₁) * (‖jx q₀ q₁ t‖ * ‖jx v₀ v₁ t‖) ≤ capG m₀ m₁ η :=
    inner_bound (by positivity) (by positivity) hx0 (by positivity) (inn ▸ hi)
  have hx1 : ‖jx q₀ q₁ t‖ ≤ 4 * (m₀ * m₁) / η := by
    have a : η / 4 ≤ m₀ * m₁ / ‖jx q₀ q₁ t‖ := by
      have : 0 ≤ m₀ * m₁ / (m₀ + m₁) * ‖jx v₀ v₁ t‖ ^ 2 / 2 := by positivity
      linarith
    rw [le_div_iff₀ hx0] at a
    rw [le_div_iff₀ hη]; linarith
  rw [← s0] at c0
  rw [← s1] at c1
  set E := innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t
  set x := jx q₀ q₁ t
  set u := jx v₀ v₁ t
  set r := jr m₀ m₁ q₀ q₁ q₂ t
  set s := jr m₀ m₁ v₀ v₁ v₂ t
  set ν := m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂) with hν
  have ν0 : 0 < ν := by positivity
  set K := m₂ * (m₀ + m₁) with hK
  have K0 : 0 < K := by positivity
  rw [← s0, ← s1] at hen
  set w0 := r + (m₁ / (m₀ + m₁)) • x
  set w1 := r + (-(m₀ / (m₀ + m₁))) • x
  have r0 : ‖r‖ ≤ 2 * ‖w0‖ := by
    have a : ‖r‖ ≤ ‖w0‖ + ‖(m₁ / (m₀ + m₁)) • x‖ := by
      have := norm_sub_le w0 ((m₁ / (m₀ + m₁)) • x)
      rwa [add_sub_cancel_right] at this
    rw [norm_smul, norm_of_nonneg (by positivity)] at a
    have b : m₁ / (m₀ + m₁) ≤ 1 := (div_le_one hm).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right b (norm_nonneg x)]
  have r1 : ‖r‖ ≤ 2 * ‖w1‖ := by
    have a : ‖r‖ ≤ ‖w1‖ + ‖(-(m₀ / (m₀ + m₁))) • x‖ := by
      have := norm_sub_le w1 ((-(m₀ / (m₀ + m₁))) • x)
      rwa [add_sub_cancel_right] at this
    rw [norm_smul, norm_neg, norm_of_nonneg (by positivity)] at a
    have b : m₀ / (m₀ + m₁) ≤ 1 := (div_le_one hm).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right b (norm_nonneg x)]
  have b' (y w : V) : |⟪A y, w⟫| ≤ ‖y‖ * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hA y) (norm_nonneg _))
  -- the third body carries half of the angular momentum
  have carry : J / 2 ≤ ν * (‖r‖ * ‖s‖) := by
    have g1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (b' x u))
      (by positivity : 0 ≤ m₀ * m₁ / (m₀ + m₁))
    have g2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (b' r s)) ν0.le
    linarith
  have rpos : 0 < ‖r‖ := by
    refine (norm_nonneg r).lt_of_ne fun h => ?_
    rw [← h] at carry; simp at carry; linarith
  have w0pos : 0 < ‖w0‖ := by linarith
  have w1pos : 0 < ‖w1‖ := by linarith
  have hW : m₀ * m₂ / ‖w0‖ + m₁ * m₂ / ‖w1‖ ≤ 2 * K / ‖r‖ := by
    have a0 : m₀ * m₂ / ‖w0‖ ≤ 2 * (m₀ * m₂) / ‖r‖ := by
      rw [div_le_div_iff₀ w0pos rpos]; nlinarith [mul_pos h0 h2]
    have a1 : m₁ * m₂ / ‖w1‖ ≤ 2 * (m₁ * m₂) / ‖r‖ := by
      rw [div_le_div_iff₀ w1pos rpos]; nlinarith [mul_pos h1 h2]
    have e : 2 * K / ‖r‖ = 2 * (m₀ * m₂) / ‖r‖ + 2 * (m₁ * m₂) / ‖r‖ := by rw [hK]; ring
    linarith
  have hkin : ν * ‖s‖ ^ 2 / 2 ≤ b / J ^ 2 + 2 * K / ‖r‖ := by linarith
  have J2 : 0 < J ^ 2 := by positivity
  have hr : capρ m₀ m₁ m₂ b * J ^ 2 ≤ ‖r‖ := far_of_carry hJ hb K0 ν0 rpos carry hkin
  have hKr : 2 * K / ‖r‖ ≤ 2 * K / capρ m₀ m₁ m₂ b / J ^ 2 := by
    rw [div_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hr
  have hD : capD m₀ m₁ m₂ b / J ^ 2 = b / J ^ 2 + 2 * K / capρ m₀ m₁ m₂ b / J ^ 2 := by
    rw [capD, add_div]
  refine ⟨hx1, hr, s0 ▸ r0, s1 ▸ r1, hsx, ?_, ?_⟩
  · have e1 : (ν * ‖s‖) ^ 2 = 2 * ν * (ν * ‖s‖ ^ 2 / 2) := by ring
    have e2 : ν * ‖s‖ ^ 2 / 2 ≤ capD m₀ m₁ m₂ b / J ^ 2 := by rw [hD]; linarith
    have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 * ν)
    refine (le_of_eq e1).trans (e3.trans (le_of_eq ?_))
    rw [hν]; ring
  · have : 0 ≤ ν * ‖s‖ ^ 2 / 2 := by positivity
    have : 0 ≤ 2 * K / capρ m₀ m₁ m₂ b / J ^ 2 := by positivity
    have : 0 ≤ b / J ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith

/-- A bound for the time of the regularised motion: `∫ dt / |x|` grows at most linearly. -/
theorem Motion.clock (H : Motion m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂) (h0 : 0 < m₀) (h1 : 0 < m₁)
    (h2 : 0 < m₂) {η b J T : ℝ} (hη : 0 < η) (hb : 0 ≤ b) (hJ : 1 ≤ J) (hT : 0 ≤ T)
    (good : ∀ t ∈ Set.Icc 0 T, Good m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ η b J t) {S : ℝ → ℝ} (S0 : S 0 = 0)
    (dS : ∀ t ∈ Set.Icc 0 T, HasDerivAt S (1 / ‖jx q₀ q₁ t‖) t) :
    m₀ * m₁ * S T ≤ 2 * capG m₀ m₁ η + (2 * (η + capD m₀ m₁ m₂ b)
      + 4 * (m₀ * m₁) / η * (4 * (m₂ * (m₀ + m₁)) / capρ m₀ m₁ m₂ b ^ 2)) * T := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hρ := capρ_pos h0 h1 h2 hb
  set μ := m₀ * m₁ / (m₀ + m₁) with hμ
  have μ0 : 0 < μ := by positivity
  set F : ℝ → ℝ := fun t => m₀ * m₁ * S t - ⟪jx q₀ q₁ t, μ • jx v₀ v₁ t⟫ with hF
  set C := 2 * (η + capD m₀ m₁ m₂ b)
      + 4 * (m₀ * m₁) / η * (4 * (m₂ * (m₀ + m₁)) / capρ m₀ m₁ m₂ b ^ 2) with hC
  have dF (t) (ht : t ∈ Set.Icc 0 T) : HasDerivAt F (-(2 * innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t)
      + ⟪jx q₀ q₁ t, forceX m₀ m₁ m₂ q₀ q₁ q₂ t⟫) t := by
    refine (((dS t ht).const_mul (m₀ * m₁)).sub ((H.d_jx t).inner ℝ (H.d_jp hm.ne' t))).congr_deriv ?_
    have hx0 : 0 < ‖jx q₀ q₁ t‖ := norm_pos_iff.mpr (H.ne₀₁ t)
    change _ = -(2 * (μ * ‖jx v₀ v₁ t‖ ^ 2 / 2 - m₀ * m₁ / ‖jx q₀ q₁ t‖)) + _
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    clear_value μ
    subst hμ
    field_simp; ring
  have bd (t) (ht : t ∈ Set.Icc 0 T) : -(2 * innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t)
      + ⟪jx q₀ q₁ t, forceX m₀ m₁ m₂ q₀ q₁ q₂ t⟫ ≤ C := by
    have g := good t ht
    have J2 : 1 ≤ J ^ 2 := one_le_pow₀ hJ
    have a1 := (abs_le.mp g.outer).1
    have D0 : 0 ≤ capD m₀ m₁ m₂ b := by unfold capD; positivity
    have a2 : capD m₀ m₁ m₂ b / J ^ 2 ≤ capD m₀ m₁ m₂ b := div_le_self D0 J2
    have rr : capρ m₀ m₁ m₂ b ≤ ‖jr m₀ m₁ q₀ q₁ q₂ t‖ := by
      have := g.r_ge; nlinarith
    have d0 : capρ m₀ m₁ m₂ b / 2 ≤ ‖q₂ t - q₀ t‖ := by linarith [g.side₀]
    have d1 : capρ m₀ m₁ m₂ b / 2 ≤ ‖q₂ t - q₁ t‖ := by linarith [g.side₁]
    have term {g β : ℝ} {w : V} (hg : 0 < g) (hβ : |β| ≤ 1) (hw : capρ m₀ m₁ m₂ b / 2 ≤ ‖w‖) :
        ‖(g * β / ‖w‖ ^ 3) • w‖ ≤ 4 * g / capρ m₀ m₁ m₂ b ^ 2 := by
      have w0 : 0 < ‖w‖ := by linarith
      rw [norm_smul, norm_div, norm_mul, norm_pow, norm_norm, norm_of_nonneg hg.le, norm_eq_abs β]
      calc g * |β| / ‖w‖ ^ 3 * ‖w‖ ≤ g * 1 / ‖w‖ ^ 3 * ‖w‖ := by gcongr
        _ = g / ‖w‖ ^ 2 := by field_simp
        _ ≤ g / (capρ m₀ m₁ m₂ b / 2) ^ 2 := by gcongr
        _ = _ := by field_simp; norm_num
    have b0 : |m₁ / (m₀ + m₁)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact (div_le_one hm).mpr (by linarith)
    have b1 : |-(m₀ / (m₀ + m₁))| ≤ 1 := by
      rw [abs_neg, abs_of_pos (by positivity)]; exact (div_le_one hm).mpr (by linarith)
    have f : ‖forceX m₀ m₁ m₂ q₀ q₁ q₂ t‖ ≤ 4 * (m₂ * (m₀ + m₁)) / capρ m₀ m₁ m₂ b ^ 2 := by
      refine (norm_add_le _ _).trans ((add_le_add (term (by positivity) b0 d0)
        (term (by positivity) b1 d1)).trans (le_of_eq (by ring)))
    have i := (real_inner_le_norm (jx q₀ q₁ t) (forceX m₀ m₁ m₂ q₀ q₁ q₂ t)).trans
      (mul_le_mul g.x_le f (norm_nonneg _) (by positivity))
    rw [hC]; linarith
  have key := image_le_of_deriv_right_le_deriv_boundary (f := F) (a := 0) (b := T)
    (f' := fun t => -(2 * innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t)
      + ⟪jx q₀ q₁ t, forceX m₀ m₁ m₂ q₀ q₁ q₂ t⟫) (B := fun t => F 0 + C * t) (B' := fun _ => C)
    (fun t ht => (dF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dF t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp)
    (fun t _ => by simpa using (((hasDerivAt_id t).const_mul C).const_add (F 0)).continuousAt.continuousWithinAt)
    (fun t _ => by simpa using (((hasDerivAt_id t).const_mul C).const_add (F 0)).hasDerivWithinAt)
    (fun t ht => bd t ⟨ht.1, ht.2.le⟩) (x := T) ⟨hT, le_rfl⟩
  have i (t) (ht : t ∈ Set.Icc 0 T) : |⟪jx q₀ q₁ t, μ • jx v₀ v₁ t⟫| ≤ capG m₀ m₁ η := by
    refine (abs_real_inner_le_norm _ _).trans (le_trans (le_of_eq ?_) (good t ht).spin_x)
    rw [norm_smul, norm_of_nonneg μ0.le]; ring
  have i0 := (abs_le.mp (i 0 ⟨le_rfl, hT⟩)).1
  have i1 := (abs_le.mp (i T ⟨hT, le_rfl⟩)).2
  simp only [hF, S0] at key
  linarith

end ThreeBody.Hill

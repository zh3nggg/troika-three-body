import ThreeBody.StarVelocity.Inverse
/-! Every point of D e is taken by Kepler's map on the half strip. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity
variable {e : ℝ}

lemma lev_cont (h0 : 0 < e) (X : ℝ) : ContinuousOn (lev e X) (dom e X) :=
  fun _ hx => (lev_deriv h0 hx).continuousAt.continuousWithinAt

/-- near π the level function is large -/
lemma lev_large (h0 : 0 < e) {X : ℝ} (hX : X < π) (B : ℝ) : ∃ x ∈ dom e X, B < lev e X x := by
  have t1 : Tendsto (fun x => e * sin x) (𝓝[<] π) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun x => e * sin x) (𝓝 π) (𝓝 (e * sin π)) := by
        apply Continuous.tendsto; fun_prop
      rw [sin_pi, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT pi_pos] with x hx
      exact mul_pos h0 (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have t2 : Tendsto (fun x => x - X) (𝓝[<] π) (𝓝 (π - X)) := by
    have : Tendsto (fun x => x - X) (𝓝 π) (𝓝 (π - X)) := by
      apply Continuous.tendsto; fun_prop
    exact this.mono_left nhdsWithin_le_nhds
  have t3 : Tendsto (fun x => (x - X) / (e * sin x)) (𝓝[<] π) atTop := by
    simp_rw [div_eq_mul_inv]
    exact t2.pos_mul_atTop (by linarith) (tendsto_inv_nhdsGT_zero.comp t1)
  have t4 : ∀ᶠ x in 𝓝[<] π, X < x - e * sin x := by
    have : Tendsto (fun x => x - e * sin x) (𝓝 π) (𝓝 (π - e * sin π)) := by
      apply Continuous.tendsto; fun_prop
    rw [sin_pi, mul_zero, sub_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hX)
  have := (t3.eventually (eventually_gt_atTop (cosh (max B 0)))).and
    (t4.and (Ioo_mem_nhdsLT (show π / 2 < π by linarith [pi_pos])))
  obtain ⟨x, h1, h2, h3⟩ := this.exists
  have hx : x ∈ dom e X := ⟨by linarith [h3.1, pi_pos], h3.2, h2⟩
  refine ⟨x, hx, ?_⟩
  have hh : max B 0 < ht e X x := by
    have := (arcosh_lt_arcosh (cosh_pos _) ((cosh_pos _).trans h1)).2 h1
    rwa [arcosh_cosh (le_max_right _ _)] at this
  have hc : cos x < 0 := cos_neg_of_pi_div_two_lt_of_lt h3.1 (by linarith [h3.2, pi_pos])
  have hs : 0 < sinh (ht e X x) := sinh_pos_iff.2 (ht_pos h0 hx)
  have : 0 < e * (-cos x) * sinh (ht e X x) := by
    have : 0 < - cos x := by linarith
    positivity
  rw [lev]
  nlinarith [le_max_left B 0]

/-- the limit of the level function at the left end, when the ratio tends to c ≥ 1 -/
lemma lev_tendsto {X x0 c : ℝ} (h0 : 0 < e) (hc : 1 ≤ c)
    (hd : ∀ᶠ x in 𝓝[>] x0, x ∈ dom e X)
    (ht0 : Tendsto (fun x => (x - X) / (e * sin x)) (𝓝[>] x0) (𝓝 c)) :
    Tendsto (ht e X) (𝓝[>] x0) (𝓝 (arcosh c)) ∧
    Tendsto (lev e X) (𝓝[>] x0) (𝓝 (arcosh c - e * cos x0 * sinh (arcosh c))) := by
  have h1 : Tendsto (ht e X) (𝓝[>] x0) (𝓝 (arcosh c)) := by
    have := continuousOn_arcosh c hc
    refine this.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 ?_)
    filter_upwards [hd] with x hx using (dom_one h0 hx).le
  refine ⟨h1, h1.sub (Tendsto.mul ?_ ((continuous_sinh.tendsto _).comp h1))⟩
  have : Tendsto (fun x => e * cos x) (𝓝 x0) (𝓝 (e * cos x0)) := by
    apply Continuous.tendsto; fun_prop
  exact this.mono_left nhdsWithin_le_nhds

lemma dom_zero (h0 : 0 < e) (h1 : e < 1) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ dom e 0 := by
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
  refine ⟨hx.1, hx.2, ?_⟩
  have := kmono h0 h1 hx.1
  simpa using this

lemma ratio_zero (h0 : 0 < e) : Tendsto (fun x => (x - 0) / (e * sin x)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / e)) := by
  have h : Tendsto (fun x => sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have := (hasDerivAt_sin 0).tendsto_slope
    simp only [cos_zero] at this
    refine this.congr' ?_
    filter_upwards with x
    simp [slope, div_eq_inv_mul]
  have h2 : Tendsto (fun x => (e * (sin x / x))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (e * 1)⁻¹) :=
    ((h.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).const_mul e).inv₀ (by simpa using h0.ne')
  rw [mul_one, ← one_div] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : x ≠ 0 := ne_of_gt hx
  rw [sub_zero]
  by_cases hs : sin x = 0
  · simp [hs]
  · field_simp

lemma one_lt_inv' (h0 : 0 < e) (h1 : e < 1) : 1 < 1 / e := by rw [lt_div_iff₀ h0]; linarith

lemma lev_zero (h0 : 0 < e) (h1 : e < 1) : Tendsto (ht e 0) (𝓝[>] 0) (𝓝 (eta e)) ∧
    Tendsto (lev e 0) (𝓝[>] 0) (𝓝 (sig e)) := by
  have := lev_tendsto h0 (one_lt_inv' h0 h1).le (dom_zero h0 h1) (ratio_zero h0)
  simpa [sig, eta] using this

lemma lev_small (h0 : 0 < e) (h1 : e < 1) {X Y : ℝ} (hX : X < π) (hY : 0 < Y) (h : X ≠ 0 ∨ sig e < Y) :
    ∃ x ∈ dom e X, lev e X x < Y := by
  rcases lt_trichotomy X 0 with hl | hl | hl
  · have t1 : Tendsto (fun x => e * sin x) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun x => e * sin x) (𝓝 0) (𝓝 (e * sin 0)) := by
          apply Continuous.tendsto; fun_prop
        rw [sin_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
        exact mul_pos h0 (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
    have t2 : Tendsto (fun x => x - X) (𝓝[>] 0) (𝓝 (0 - X)) := by
      have : Tendsto (fun x => x - X) (𝓝 0) (𝓝 (0 - X)) := by
        apply Continuous.tendsto; fun_prop
      exact this.mono_left nhdsWithin_le_nhds
    have t3 : Tendsto (fun x => (x - X) / (e * sin x)) (𝓝[>] 0) atTop := by
      simp_rw [div_eq_mul_inv]
      exact t2.pos_mul_atTop (by linarith) (tendsto_inv_nhdsGT_zero.comp t1)
    have := (t3.eventually (eventually_gt_atTop (cosh (16 / e)))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < π / 3 by linarith [pi_pos]))
    obtain ⟨x, a1, a2⟩ := this.exists
    have hx : x ∈ dom e X := by
      refine ⟨a2.1, by linarith [a2.2, pi_pos], ?_⟩
      have := kmono h0 h1 a2.1
      simp at this; linarith
    refine ⟨x, hx, ?_⟩
    have hh : 16 / e < ht e X x := by
      have := (arcosh_lt_arcosh (cosh_pos _) ((cosh_pos _).trans a1)).2 a1
      rwa [arcosh_cosh (by positivity)] at this
    have hc : 1 / 2 < cos x := by
      rw [← cos_pi_div_three]
      exact cos_lt_cos_of_nonneg_of_le_pi a2.1.le (by linarith [pi_pos]) a2.2
    have hp := ht_pos h0 hx
    rw [lev]
    generalize ht e X x = y at *
    have hs : y ^ 2 / 4 ≤ sinh y := by
      rw [sinh_eq]
      have := quadratic_le_exp_of_nonneg hp.le
      have : exp (-y) ≤ 1 := by rw [exp_le_one_iff]; linarith
      linarith
    have h5 : 16 < e * y := by rw [div_lt_iff₀ h0] at hh; linarith
    have h6 : e * (1 / 2) * (y ^ 2 / 4) ≤ e * cos x * sinh y := by gcongr
    nlinarith
  · subst hl
    have h2 : sig e < Y := by simpa using h
    have := ((lev_zero h0 h1).2.eventually (gt_mem_nhds h2)).and (dom_zero h0 h1)
    obtain ⟨x, a, b⟩ := this.exists
    exact ⟨x, b, a⟩
  · obtain ⟨x0, hx0, hx⟩ : ∃ x0 ∈ Icc 0 π, x0 - e * sin x0 = X := by
      apply intermediate_value_Icc pi_pos.le (f := fun x => x - e * sin x) (by fun_prop)
      simp; exact ⟨hl.le, hX.le⟩
    have p0 : 0 < x0 := by
      rcases hx0.1.eq_or_lt with h | h
      · rw [← h] at hx; simp at hx; linarith
      · exact h
    have p1 : x0 < π := by
      rcases hx0.2.eq_or_lt with h | h
      · rw [h] at hx; simp at hx; linarith
      · exact h
    have hs := sin_pos_of_pos_of_lt_pi p0 p1
    have hd : ∀ᶠ x in 𝓝[>] x0, x ∈ dom e X := by
      filter_upwards [Ioo_mem_nhdsGT p1] with x hx'
      refine ⟨p0.trans hx'.1, hx'.2, ?_⟩
      have := kmono h0 h1 hx'.1
      simp at this; linarith
    have t : Tendsto (fun x => (x - X) / (e * sin x)) (𝓝[>] x0) (𝓝 1) := by
      have : ContinuousAt (fun x => (x - X) / (e * sin x)) x0 :=
        ContinuousAt.div (continuousAt_id.sub continuousAt_const)
          (continuousAt_const.mul continuous_sin.continuousAt) (mul_pos h0 hs).ne'
      have h3 := this.tendsto
      rw [show (x0 - X) / (e * sin x0) = 1 by rw [div_eq_one_iff_eq (by positivity)]; linarith] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have := (lev_tendsto h0 le_rfl hd t).2
    rw [arcosh_zero, sinh_zero, mul_zero, sub_zero] at this
    obtain ⟨x, a, b⟩ := ((this.eventually (gt_mem_nhds hY)).and hd).exists
    exact ⟨x, b, a⟩

lemma ex_left (h0 : 0 < e) (h1 : e < 1) {M : ℂ} (hX : M.re < π) (hY : 0 < M.im)
    (h : M.re ≠ 0 ∨ sig e < M.im) : ∃ z ∈ HS, K e z = M := by
  obtain ⟨a, ha, ha'⟩ := lev_small h0 h1 hX hY h
  obtain ⟨b, hb, hb'⟩ := lev_large h0 hX M.im
  obtain ⟨x, hx, hl⟩ := (dom_convex h0 h1 M.re).isPreconnected.intermediate_value ha hb
    (lev_cont h0 _) ⟨ha'.le, hb'.le⟩
  refine ⟨⟨x, ht e M.re x⟩, ⟨hx.1, by show x < _; linarith [hx.2.1, pi_pos], ht_pos h0 hx⟩, ?_⟩
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2.1
  apply Complex.ext
  · rw [K_re]; show x - e * (sin x * cosh (ht e M.re x)) = _
    rw [cosh_ht h0 hx]; field_simp; ring
  · rw [K_im, ← hl]; show ht e M.re x - e * (cos x * sinh (ht e M.re x)) = _
    rw [lev]; ring

theorem K_surj (h0 : 0 < e) (h1 : e < 1) {M : ℂ} (hM : M ∈ D e) : ∃ z ∈ HS, K e z = M := by
  rcases lt_trichotomy M.re π with h | h | h
  · exact ex_left h0 h1 h hM.1 (hM.2.imp_left And.left)
  · have hc : Continuous (fun y : ℝ => y + e * sinh y) := by fun_prop
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Icc 0 M.im, y + e * sinh y = M.im := by
      apply intermediate_value_Icc hM.1.le hc.continuousOn
      have : 0 < e * sinh M.im := mul_pos h0 (sinh_pos_iff.2 hM.1)
      simp; exact ⟨hM.1.le, this.le⟩
    have hy0 : 0 < y := by
      rcases hy.1.eq_or_lt with h | h
      · rw [← h] at hy'; simp at hy'; linarith [hM.1]
      · exact h
    refine ⟨⟨π, y⟩, ⟨pi_pos, by show π < _; linarith [pi_pos], hy0⟩, ?_⟩
    apply Complex.ext
    · rw [K_re]; simp [h]
    · rw [K_im]; simp; linarith
  · obtain ⟨z, hz, h2⟩ := ex_left (M := rf M) h0 h1 (by simp [rf]; linarith) hM.1
      (hM.2.imp_left (fun h => by simp only [rf]; intro h'; exact h.2 (by linarith)))
    exact ⟨rf z, rf_mem hz, by rw [K_rf, h2, rf_rf]⟩

end ThreeBody.StarVelocity

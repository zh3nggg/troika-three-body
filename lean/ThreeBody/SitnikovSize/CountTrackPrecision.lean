import ThreeBody.SitnikovSize.CountTrackOffset

/-!
A multiplicative error C r in the time exp(exp r) disappears on the
target clock. Absolute dates can be translated by any fixed amount.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory

variable {F : Request} {C ε r t : ℝ}

lemma clock_error (hC : 0 < C) (hε : 0 < ε) (hr : 1 ≤ r) (hh : 4*C/ε ≤ r)
    (ht : Real.exp (Real.exp r) ≤ t) (hu : t ≤ C*r*Real.exp (Real.exp r)) :
    r ≤ clock t ∧ clock t ≤ r+ε := by
  have hr₀ := zero_lt_one.trans_le hr
  have he : 1 < Real.exp (Real.exp r) := Real.one_lt_exp_iff.mpr (Real.exp_pos _)
  have he' : clock (Real.exp (Real.exp r)) = r := by simp [clock]
  refine ⟨he'.symm.le.trans (clock_mono he ht),?_⟩
  have ha : (r/2)^2 ≤ Real.exp r := by
    conv_rhs => rw [show r = r/2+r/2 by ring,Real.exp_add]
    rw [← sq]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [Real.add_one_le_exp (r/2)]) 2
  have hb : C*r ≤ ε*Real.exp r := by
    linarith only [mul_le_mul_of_nonneg_left ha hε.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hh) hr₀.le]
  have h₀ := Real.log_le_log ((Real.exp_pos _).trans_le ht) hu
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at h₀
  have h₁ : Real.log t ≤ Real.exp (r+ε) := by
    rw [Real.exp_add]
    linarith only [h₀,Real.log_le_sub_one_of_pos (mul_pos hC hr₀),hb,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp ε) (Real.exp_pos r).le]
  exact (Real.log_le_iff_le_exp (Real.log_pos (he.trans_le ht))).mpr h₁

lemma Request.phase (F : Request) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ t : ℝ, Real.exp (Real.exp r) ≤ t →
      t ≤ C*r*Real.exp (Real.exp r) → |F (clock t)-F r| ≤ ε := by
  have hF := F.high_pos
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (4*C/(ε/F.high))] with r hr hh
  intro t ht hu
  obtain ⟨hl,hu'⟩ := clock_error hC (div_pos hε hF) hr hh ht hu
  rw [abs_of_nonneg (sub_nonneg.mpr (F.strict.monotone hl))]
  exact (F.slope hl).2.trans ((le_div_iff₀' hF).mp (sub_le_iff_le_add'.mpr hu'))

lemma Request.shift (F : Request) (a : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, |F (clock (a+t))-F (clock t)| ≤ ε := by
  have hh := F.small_scale (by norm_num : (0:ℝ) < 2) hε
  have ht := tendsto_atTop_add_const_left _ a
    (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  filter_upwards [hh,ht.eventually hh,eventually_gt_atTop (1:ℝ),ht.eventually (eventually_gt_atTop 1),
    eventually_ge_atTop a,eventually_ge_atTop (-2*a)] with t h₁ h₂ h₃ h₄ h₅ h₆
  rcases le_total t (a+t) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (F.strict.monotone (clock_mono h₃ h)))]
    exact h₁ _ h (by linarith only [h₅])
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (F.strict.monotone (clock_mono h₄ h)))]
    exact h₂ _ h (by linarith only [h₆])

end ThreeBody.SitnikovSize.CountTrack

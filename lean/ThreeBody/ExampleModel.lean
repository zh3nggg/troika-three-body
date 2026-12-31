import ThreeBody.Example

/-!
# The explicit model satisfies every hypothesis of the main theorem
-/

open Set Filter Topology MeasureTheory Metric

namespace ThreeBody.Example

/-- The translation. -/
noncomputable def shift : ℂ := 1 / 2

lemma continuousOn_untwist : ContinuousOn untwist (ball 0 1) := by
  refine continuousOn_id.mul (Complex.continuous_exp.comp_continuousOn ?_)
  exact ((Complex.continuous_ofReal.comp_continuousOn continuousOn_ang).mul
    continuousOn_const).neg

/-- Twist, then translate. -/
noncomputable def S : OpenPartialHomeomorph ℂ ℂ where
  toFun z := twist z + shift
  invFun w := untwist (w - shift)
  source := ball 0 1
  target := ball shift 1
  map_source' := by intro z hz; simpa [mem_ball, dist_eq_norm, norm_twist] using hz
  map_target' := by intro w hw; simpa [mem_ball, dist_eq_norm, norm_untwist] using hw
  left_inv' := by intro z _; simp [untwist_twist]
  right_inv' := by intro w _; simp [twist_untwist]
  open_source := isOpen_ball
  open_target := isOpen_ball
  continuousOn_toFun := fun z hz =>
    ((hasFDerivAt_twist hz).continuousAt.add continuousAt_const).continuousWithinAt
  continuousOn_invFun := by
    refine continuousOn_untwist.comp (by fun_prop) ?_
    intro w hw; simpa [mem_ball, dist_eq_norm] using hw

lemma measure_image_S {A : Set ℂ} (hA : IsOpen A) (hAs : A ⊆ S.source) :
    volume (S '' A) = volume A := by
  have h := lintegral_abs_det_fderiv_eq_addHaar_image volume hA.measurableSet
    (f := S) (f' := twist')
    (fun x hx => ((hasFDerivAt_twist (hAs hx)).add_const shift).hasFDerivWithinAt)
    (S.injOn.mono hAs)
  rw [← h]; simp [det_twist']

lemma preconnected_compl (c : ℂ) : IsPreconnected (closedBall c 1)ᶜ := by
  have h : (closedBall c 1)ᶜ = range fun p : ℝ × ℝ =>
      c + ((1 + Real.exp p.1 : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I) := by
    ext w
    simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le, mem_range, Prod.exists]
    constructor
    · intro hw
      refine ⟨Real.log (‖w - c‖ - 1), Complex.arg (w - c), ?_⟩
      rw [Real.exp_log (by linarith), add_sub_cancel, Complex.norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨r, θ, rfl⟩
      have h1 : 0 < Real.exp r := Real.exp_pos r
      rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  rw [h]
  exact isPreconnected_range (by fun_prop)

lemma compl_ball_subset (c : ℂ) : (ball c 1)ᶜ ⊆ closure (closedBall c 1)ᶜ := by
  rw [closure_compl, interior_closedBall _ one_ne_zero]

lemma rim_subset (c : ℂ) : (ball c 1 ∪ (closedBall c 1)ᶜ)ᶜ ⊆ closure (ball c 1) := by
  intro w hw
  rw [closure_ball _ one_ne_zero]
  by_contra h
  exact hw (Or.inr h)

/-- The model as a scattering map. -/
noncomputable def F : ScatteringMap ℂ volume where
  S := S
  measure_image _ hA hAs := measure_image_S hA hAs
  finite_source := measure_ball_lt_top.ne
  Ein := (closedBall shift 1)ᶜ
  Eout := (closedBall 0 1)ᶜ
  isOpen_Ein := isClosed_closedBall.isOpen_compl
  isOpen_Eout := isClosed_closedBall.isOpen_compl
  nonempty_Ein := ⟨3, by simp [dist_eq_norm, shift]; norm_num⟩
  nonempty_Eout := ⟨3, by simp⟩
  preconnected_Ein := preconnected_compl _
  preconnected_Eout := preconnected_compl _
  disjoint_in := disjoint_compl_left_iff_subset.mpr ball_subset_closedBall
  disjoint_out := disjoint_compl_left_iff_subset.mpr ball_subset_closedBall
  compl_source_subset := compl_ball_subset 0
  compl_target_subset := compl_ball_subset shift
  parabolic_out := rim_subset 0
  parabolic_in := rim_subset shift

/-- The direction of a nonzero complex number. -/
noncomputable def dir (z : ℂ) : Circle := Circle.exp (Complex.arg z)

lemma coe_dir {z : ℂ} (hz : z ≠ 0) : (dir z : ℂ) = z / ‖z‖ := by
  have h : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  rw [dir, Circle.coe_exp, eq_div_iff h, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

lemma inducing_coe : Topology.IsInducing fun y : Circle => (y : ℂ) :=
  Topology.IsInducing.subtypeVal

lemma continuousOn_dir : ContinuousOn dir {0}ᶜ := by
  rw [inducing_coe.continuousOn_iff]
  refine ContinuousOn.congr (f := fun z : ℂ => z / ‖z‖) ?_ fun z hz => coe_dir hz
  refine continuousOn_id.div (by fun_prop) fun z hz => ?_
  simpa using hz

lemma continuous_coe_circle : Continuous fun y : Circle => (y : ℂ) := by fun_prop

lemma continuous_polar : Continuous fun x : Circle × ℝ => ((1 - x.2 : ℝ) : ℂ) * (x.1 : ℂ) :=
  (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul
    (continuous_coe_circle.comp continuous_fst)

lemma norm_polar (y : Circle) {s : ℝ} (hs : s ≤ 1) : ‖((1 - s : ℝ) : ℂ) * y‖ = 1 - s := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

/-- Polar coordinates near the unit circle. -/
noncomputable def P : OpenPartialHomeomorph (Circle × ℝ) ℂ where
  toFun x := ((1 - x.2 : ℝ) : ℂ) * x.1
  invFun z := (dir z, 1 - ‖z‖)
  source := univ ×ˢ Ioo 0 1
  target := ball 0 1 ∩ {0}ᶜ
  map_source' := by
    rintro ⟨y, s⟩ ⟨-, hs0, hs1⟩
    have h := norm_polar y hs1.le
    refine ⟨by rw [mem_ball_zero_iff, h]; linarith, fun h0 => ?_⟩
    rw [show ((1 - s : ℝ) : ℂ) * y = 0 from h0, norm_zero] at h
    linarith
  map_target' := by
    rintro z ⟨hz, hz0⟩
    have h1 : ‖z‖ < 1 := by simpa using hz
    have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    refine ⟨trivial, ?_, ?_⟩
    · change 0 < 1 - ‖z‖; linarith
    · change 1 - ‖z‖ < 1; linarith
  left_inv' := by
    rintro ⟨y, s⟩ ⟨-, hs0, hs1⟩
    have h := norm_polar y hs1.le
    have h1 : ((1 - s : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact (sub_pos.mpr hs1).ne'
    have h2 : ((1 - s : ℝ) : ℂ) * y ≠ 0 := mul_ne_zero h1 (Circle.coe_ne_zero y)
    refine Prod.ext (Circle.ext ?_) ?_
    · change (dir (((1 - s : ℝ) : ℂ) * y) : ℂ) = y
      rw [coe_dir h2, h, mul_div_cancel_left₀ _ h1]
    · change 1 - ‖((1 - s : ℝ) : ℂ) * y‖ = s
      rw [h]; ring
  right_inv' := by
    rintro z ⟨-, hz0⟩
    have h : (‖z‖ : ℂ) ≠ 0 := by simpa using hz0
    change ((1 - (1 - ‖z‖) : ℝ) : ℂ) * dir z = z
    rw [coe_dir hz0, sub_sub_cancel, mul_div_cancel₀ _ h]
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := isOpen_ball.inter isOpen_compl_singleton
  continuousOn_toFun := continuous_polar.continuousOn
  continuousOn_invFun :=
    (continuousOn_dir.mono inter_subset_right).prodMk (by fun_prop)

lemma twist_polar (y : Circle) {s : ℝ} (hs : s ≤ 1) :
    twist (((1 - s : ℝ) : ℂ) * y) =
      ((1 - s : ℝ) : ℂ) * (y * Circle.exp ((1 - (1 - s) ^ 2)⁻¹) : Circle) := by
  rw [twist, ang, norm_polar y hs, Circle.coe_mul, Circle.coe_exp]; ring

/-- The collars of the model. -/
noncomputable def D : FibredCollar S Circle where
  P := P
  Q x := ((1 - x.2 : ℝ) : ℂ) * x.1 + shift
  ρ x := x.1 * Circle.exp ((1 - (1 - x.2) ^ 2)⁻¹)
  dp x := x.2
  tw x := (1 - (1 - x.2) ^ 2)⁻¹
  P_source := rfl
  P_cont := continuous_polar.continuousOn
  Q_cont := (continuous_polar.add continuous_const).continuousOn
  P_mem := inter_subset_left
  P_zero y := by
    change ((1 - (0 : ℝ) : ℝ) : ℂ) * (y : ℂ) ∉ ball (0 : ℂ) 1
    simp
  tw_cont := by
    have h : Continuous fun x : Circle × ℝ => 1 - (1 - x.2) ^ 2 := by fun_prop
    refine h.continuousOn.inv₀ ?_
    rintro ⟨y, s⟩ ⟨-, hs0, hs1⟩
    have h1 : (0 : ℝ) < s := hs0
    have h2 : s < 1 := hs1
    simp only; nlinarith
  tw_top T := by
    refine ⟨1 / (2 * (|T| + 1)), by positivity, fun y s hs => ?_⟩
    have h0 : 0 < |T| + 1 := by positivity
    have h1 : s * (2 * (|T| + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hs.2
    have h2 : s < 1 := by nlinarith [hs.1, abs_nonneg T]
    have h3 : 0 < 1 - (1 - s) ^ 2 := by nlinarith [hs.1]
    have h4 : (1 - (1 - s) ^ 2) * (|T| + 1) ≤ 1 := by nlinarith [mul_pos hs.1 h0, sq_nonneg s]
    have h5 : |T| + 1 ≤ (1 - (1 - s) ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ h3]; linarith
    change T ≤ (1 - (1 - s) ^ 2)⁻¹
    linarith [le_abs_self T]
  dp_zero δ hδ := ⟨δ, hδ, fun y s hs => ⟨hs.1.le, hs.2⟩⟩
  return_eq y s hs _ := by
    change twist (((1 - s : ℝ) : ℂ) * y) + shift = _
    rw [twist_polar y hs.2.le]

/-- **The main theorem applies to the model**: its hypotheses are not contradictory. -/
theorem model_applies :
    accumulating D ⊆ closure F.escaping ∧ IsNowhereDense (accumulating D) := by
  refine F.oscillatory_boundary D (fun _ _ _ => rfl) ?_ ?_ ?_
  · intro x hx
    have h1 : ‖x‖ = 1 := by
      have h2 : ¬ ‖x‖ < 1 := fun h => hx (Or.inl (by simpa [F, S] using h))
      have h3 : ¬ 1 < ‖x‖ := fun h => hx (Or.inr (by simpa [F] using h))
      linarith [not_lt.mp h2, not_lt.mp h3]
    have h0 : x ≠ 0 := by rintro rfl; simp at h1
    refine ⟨dir x, ?_⟩
    change ((1 - (0 : ℝ) : ℝ) : ℂ) * (dir x : ℂ) = x
    rw [coe_dir h0, h1]; simp
  · intro x hx
    have h1 : ‖x - shift‖ = 1 := by
      have h2 : ¬ ‖x - shift‖ < 1 := fun h =>
        hx (Or.inl (by simpa [F, S, mem_ball, dist_eq_norm] using h))
      have h3 : ¬ 1 < ‖x - shift‖ := fun h =>
        hx (Or.inr (by simpa [F, mem_closedBall, dist_eq_norm] using h))
      linarith [not_lt.mp h2, not_lt.mp h3]
    have h0 : x - shift ≠ 0 := by intro h; rw [h, norm_zero] at h1; norm_num at h1
    refine ⟨dir (x - shift), ?_⟩
    change ((1 - (0 : ℝ) : ℝ) : ℂ) * (dir (x - shift) : ℂ) + shift = x
    rw [coe_dir h0, h1]; simp
  · rintro ⟨j, h1, h2⟩
    rcases j with _ | j
    · have h3 : (6 / 5 : ℂ) ∈ F.Eout := by
        change (6 / 5 : ℂ) ∉ closedBall (0 : ℂ) 1
        rw [mem_closedBall_zero_iff, not_le]; norm_num
      rw [← h2] at h3
      obtain ⟨x, hx, hx'⟩ := h3
      have h4 : x = 6 / 5 := hx'
      refine hx ?_
      rw [h4, mem_closedBall, dist_eq_norm, shift]; norm_num
    · have h3 : (3 : ℂ) ∈ F.Ein := by
        change (3 : ℂ) ∉ closedBall shift 1
        rw [mem_closedBall, dist_eq_norm, not_le, shift]; norm_num
      have h4 : (3 : ℂ) ∈ ball (0 : ℂ) 1 := h1 h3 0 (Nat.succ_pos j)
      rw [mem_ball_zero_iff] at h4; norm_num at h4

end ThreeBody.Example

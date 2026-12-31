import ThreeBody.ParabolicInfinity

/-!
# The hypotheses can be satisfied, with a rotation as inner dynamics

A model in which the shapes form an annulus, the inner dynamics is a rotation (no hyperbolicity
at all) and the phase of the crossing turns once around the annulus.  This is the situation of the
planar three-body problem near circular inner motion.
-/

open Set Filter Topology

namespace ThreeBody.ExampleAnnulus

/-- The annulus of shapes. -/
def ring : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}

lemma isOpen_ring : IsOpen ring := by
  have h1 : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have h2 : IsOpen {z : ℂ | ‖z‖ < 2} := isOpen_lt continuous_norm continuous_const
  exact h1.inter h2

/-- Near infinity: `(q, t, z) ↦ (q, t + 1/q, z)`.  Near the binary: the new distance from the
parabolic set is `Im (t z)` and the shape is rotated by the angle `ω`. -/
noncomputable def model (ω : ℝ) : ParabolicInfinity ℂ where
  W := ring
  δ := 1
  p₁ x := x.1
  T x := x.1⁻¹
  z₁ x := x.2.2
  V := univ
  G x := (((x.2.1 : ℂ) * x.2.2).im, x.2.1, x.2.2 * Circle.exp ω)
  δ_pos := one_pos
  isOpen_W := isOpen_ring
  isOpen_V := isOpen_univ
  cont_p := continuousOn_fst
  cont_T := continuousOn_fst.inv₀ fun _ hx => hx.1.ne'
  cont_z := (continuous_snd.comp continuous_snd).continuousOn
  cont_G := by
    refine Continuous.continuousOn ?_
    fun_prop
  lim_p t z _ := by
    have h : Tendsto (fun x : ℝ × Circle × ℂ => x.1) (𝓝 (0, t, z)) (𝓝 0) :=
      continuous_fst.tendsto (0, t, z)
    exact h.mono_left nhdsWithin_le_nhds
  lim_T t z _ := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have h : Tendsto (fun x : ℝ × Circle × ℂ => x.1) (𝓝 (0, t, z)) (𝓝 0) :=
        continuous_fst.tendsto (0, t, z)
      exact h.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx => hx.1
  lim_z t z _ := by
    have h : Tendsto (fun x : ℝ × Circle × ℂ => x.2.2) (𝓝 (0, t, z)) (𝓝 z) :=
      (continuous_snd.comp continuous_snd).tendsto (0, t, z)
    exact h.mono_left nhdsWithin_le_nhds

lemma splits (ω : ℝ) {z : ℂ} (hz : z ∈ ring) : (model ω).Splits z (z * Circle.exp ω) := by
  have hz0 : 0 < ‖z‖ := one_pos.trans hz.1
  -- `Im (exp (i θ) z) = ‖z‖ sin (θ + arg z)`
  have him (θ : ℝ) : ((Circle.exp θ : ℂ) * z).im = ‖z‖ * Real.sin (θ + Complex.arg z) := by
    have h1 : (Circle.exp θ : ℂ) * z
        = (‖z‖ : ℂ) * Complex.exp ((θ + Complex.arg z : ℝ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [Circle.coe_exp, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [h1, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  refine (model ω).splits_of_deriv (θ₀ := Real.pi - Complex.arg z) (d := -‖z‖) trivial ?_ rfl ?_
    (neg_lt_zero.mpr hz0)
  · show ((Circle.exp (Real.pi - Complex.arg z) : ℂ) * z).im = 0
    rw [him, sub_add_cancel, Real.sin_pi, mul_zero]
  · have h1 : (fun θ : ℝ => ((model ω).G (0, Circle.exp θ, z)).1)
        = fun θ : ℝ => ‖z‖ * Real.sin (θ + Complex.arg z) := funext him
    rw [h1]
    have h2 : HasDerivAt (fun θ : ℝ => θ + Complex.arg z) 1 (Real.pi - Complex.arg z) :=
      (hasDerivAt_id _).add_const _
    refine (h2.sin.const_mul ‖z‖).congr_deriv ?_
    rw [sub_add_cancel, Real.cos_pi]; ring

/-- **The theorem applies.**  Over every phase and every shape of the annulus there are
departures with infinitely many flights of unbounded duration. -/
theorem model_applies (ω : ℝ) (t : Circle) {z : ℂ} (hz : z ∈ ring) (N : ℕ → ℝ) :
    ∃ q, 0 < q ∧ q < 1 ∧ (q, t, z) ∈ (model ω).LongFlights N := by
  refine (model ω).exists_oscillating isOpen_ring subset_rfl (fun z hz => ?_) t hz one_pos N
  refine ⟨z * Circle.exp ω, ?_, splits ω hz⟩
  have : ‖z * (Circle.exp ω : ℂ)‖ = ‖z‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  rw [ring, mem_ofPred_eq, this]; exact hz

end ThreeBody.ExampleAnnulus

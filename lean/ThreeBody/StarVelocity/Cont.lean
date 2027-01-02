import ThreeBody.StarVelocity.Inverse
/-! The inverse of Kepler's map on D e, its behaviour at the end of a slit, and its link with the real solution. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity
variable {e : ℝ}

/-- proved in Exist.lean -/
def Surj (e : ℝ) : Prop := ∀ M ∈ D e, ∃ z ∈ HS, K e z = M

lemma HS_open : IsOpen HS := by
  have h1 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < 2 * π} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact h1.inter (h2.inter h3)

lemma D_open : IsOpen (D e) := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {z : ℂ | z.re ≠ 0} := isOpen_ne_fun Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | z.re ≠ 2 * π} := isOpen_ne_fun Complex.continuous_re continuous_const
  have h4 : IsOpen {z : ℂ | sig e < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact h1.inter ((h2.inter h3).union h4)

open Classical in
noncomputable def Eh (e : ℝ) (M : ℂ) : ℂ := if h : ∃ z ∈ HS, K e z = M then h.choose else 0

lemma Eh_eq (h0 : 0 < e) (h1 : e < 1) {z M : ℂ} (hz : z ∈ HS) (h : K e z = M) : Eh e M = z := by
  have hx : ∃ z ∈ HS, K e z = M := ⟨z, hz, h⟩
  rw [Eh, dite_eq_left hx]
  exact K_inj h0 h1 hx.choose_spec.1 hz (hx.choose_spec.2.trans h.symm)

lemma Eh_spec (hS : Surj e) {M : ℂ} (hM : M ∈ D e) : Eh e M ∈ HS ∧ K e (Eh e M) = M := by
  have hx := hS M hM
  rw [Eh, dite_eq_left hx]
  exact hx.choose_spec

lemma Eh_analytic (h0 : 0 < e) (h1 : e < 1) (hS : Surj e) {M : ℂ} (hM : M ∈ D e) :
    AnalyticAt ℂ (Eh e) M := by
  obtain ⟨a, b⟩ := Eh_spec hS hM
  obtain ⟨ψ, p1, p2, p3, -⟩ := branch (deriv_ne h0 a)
  rw [b] at p1 p2 p3
  refine p1.congr ?_
  have : ∀ᶠ N in 𝓝 M, ψ N ∈ HS := p1.continuousAt.eventually (by rw [p2]; exact HS_open.mem_nhds a)
  filter_upwards [this, p3] with N q1 q2 using (Eh_eq h0 h1 q1 q2).symm

lemma sig_lt (h0 : 0 < e) (h1 : e < 1) (hZ : Tendsto (lev e 0) (𝓝[>] 0) (𝓝 (sig e)))
    {x : ℝ} (hx : x ∈ dom e 0) : sig e < lev e 0 x := by
  have hd : ∀ y, 0 < y → y ≤ x → y ∈ dom e 0 := fun y hy hyx => by
    refine ⟨hy, hyx.trans_lt hx.2.1, ?_⟩
    have := kmono h0 h1 hy
    simpa using this
  have hm := lev_mono h0 h1 0
  have h2 : x / 2 ∈ dom e 0 := hd _ (by linarith [hx.1]) (by linarith [hx.1])
  have : sig e ≤ lev e 0 (x / 2) := by
    apply le_of_tendsto hZ
    filter_upwards [Ioo_mem_nhdsGT (show 0 < x / 2 by linarith [hx.1])] with y hy
    exact (hm (hd y hy.1 (by linarith [hy.2, hx.1])) h2 hy.2).le
  exact this.trans_lt (hm h2 hx (by linarith [hx.1]))

/-- at the end of the slit over 2π the inverse tends to the critical point -/
lemma Eh_lim (h0 : 0 < e) (h1 : e < 1) (hS : Surj e) (hp : 0 < sig e)
    (hT : Tendsto (ht e 0) (𝓝[>] 0) (𝓝 (eta e))) (hZ : Tendsto (lev e 0) (𝓝[>] 0) (𝓝 (sig e))) :
    Tendsto (fun ε : ℝ => Eh e ⟨2 * π, sig e + ε⟩) (𝓝[>] 0) (𝓝 ⟨2 * π, eta e⟩) := by
  set w : ℝ → ℂ := fun ε => rf (Eh e ⟨2 * π, sig e + ε⟩) with hw
  have key : ∀ ε : ℝ, 0 < ε → (w ε).re ∈ dom e 0 ∧ ht e 0 (w ε).re = (w ε).im ∧
      lev e 0 (w ε).re = sig e + ε := by
    intro ε hε
    have hM : (⟨2 * π, sig e + ε⟩ : ℂ) ∈ D e := ⟨by show 0 < _; linarith, Or.inr (by show _ < _; linarith)⟩
    obtain ⟨a, b⟩ := Eh_spec hS hM
    have c : w ε ∈ HS := rf_mem a
    have d : K e (w ε) = ⟨0, sig e + ε⟩ := by
      rw [hw]; simp only; rw [K_rf, b]; simp [rf]
    have hre : (w ε).re < π := by
      rcases re_trich h0 c with q | q | q
      · exact q.1
      · rw [d] at q; exact absurd q.2 (by simpa using pi_pos.ne)
      · rw [d] at q; exact absurd q.2 (by simpa using pi_pos.le)
    have e1 := K_re (e := e) (w ε)
    have e2 := K_im (e := e) (w ε)
    rw [d] at e1 e2
    obtain ⟨f1, f2⟩ := ht_eq h0 c.1 hre c.2.2 e1.symm
    refine ⟨f1, f2, ?_⟩
    rw [lev, f2]
    simp only at e2
    linarith
  have hre : Tendsto (fun ε => (w ε).re) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [Metric.tendsto_nhds]
      intro δ hδ
      set x := min (δ / 2) (π / 2)
      have x0 : 0 < x := lt_min (by linarith) (by linarith [pi_pos])
      have hx : x ∈ dom e 0 := by
        refine ⟨x0, (min_le_right _ _).trans_lt (by linarith [pi_pos]), ?_⟩
        have := kmono h0 h1 x0
        simpa using this
      have := sig_lt h0 h1 hZ hx
      filter_upwards [Ioo_mem_nhdsGT (show 0 < lev e 0 x - sig e by linarith)] with ε hε
      obtain ⟨f1, -, f3⟩ := key ε hε.1
      have : (w ε).re < x := by
        rw [← (lev_mono h0 h1 0).lt_iff_lt f1 hx, f3]; linarith [hε.2]
      rw [dist_zero_right, norm_eq_abs, abs_of_pos f1.1]
      linarith [min_le_left (δ / 2) (π / 2)]
    · filter_upwards [self_mem_nhdsWithin] with ε hε using (key ε hε).1.1
  have him : Tendsto (fun ε => (w ε).im) (𝓝[>] 0) (𝓝 (eta e)) := by
    refine (hT.comp hre).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using (key ε hε).2.1
  have hr2 : Tendsto (fun ε => 2 * π - (w ε).re) (𝓝[>] 0) (𝓝 (2 * π - 0)) :=
    tendsto_const_nhds.sub (hre.mono_right nhdsWithin_le_nhds)
  have hF := ((Complex.continuous_ofReal.tendsto _).comp hr2).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  have e3 : (((2 * π - 0 : ℝ) : ℂ) + ((eta e : ℝ) : ℂ) * Complex.I) = ⟨2 * π, eta e⟩ := by
    apply Complex.ext <;> simp
  rw [e3] at hF
  refine hF.congr (fun ε => ?_)
  apply Complex.ext <;> simp [hw, rf]

lemma sinh_small (h0 : 0 < e) (h1 : e < 1) : ∀ᶠ y in 𝓝 (0 : ℝ), e * |sinh y| ≤ |y| := by
  have h := (hasDerivAt_iff_isLittleO.1 (hasDerivAt_sinh 0)).def (show 0 < 1 / e - 1 by
    have : 1 < 1 / e := by rw [lt_div_iff₀ h0]; linarith
    linarith)
  filter_upwards [h] with y hy
  simp at hy
  have : |sinh y| ≤ |y| + |sinh y - y| := by
    have := abs_add_le y (sinh y - y); simpa using this
  have h3 : |sinh y| ≤ |y| * (1 / e) := by
    rw [one_div]; nlinarith
  calc e * |sinh y| ≤ e * (|y| * (1 / e)) := by gcongr
    _ = |y| := by field_simp

lemma E_cont (h0 : 0 < e) (h1 : e < 1) {E : ℝ → ℝ} (hE : ∀ m, E m - e * sin (E m) = m) : Continuous E := by
  have hm : ∀ s t, |E s - E t| ≤ (1 - e)⁻¹ * |s - t| := by
    intro s t
    have h2 : |sin (E s) - sin (E t)| ≤ |E s - E t| := by
      have := Real.lipschitzWith_sin.dist_le_mul (E s) (E t)
      simpa [Real.dist_eq] using this
    have h3 : |E s - E t| ≤ |s - t| + e * |sin (E s) - sin (E t)| := by
      have h4 : E s - E t = (s - t) + e * (sin (E s) - sin (E t)) := by
        linear_combination hE s - hE t
      calc |E s - E t| = |(s - t) + e * (sin (E s) - sin (E t))| := by rw [← h4]
        _ ≤ _ := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos h0]
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith
  have : LipschitzWith (Real.toNNReal (1 - e)⁻¹) E := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.coe_toNNReal _ (inv_nonneg.2 (by linarith)), Real.dist_eq, Real.dist_eq]
    exact hm s t
  exact this.continuous

/-- the real solution is the boundary value of Eh -/
lemma real_branch (h0 : 0 < e) (h1 : e < 1) {E : ℝ → ℝ} (hE : ∀ m, E m - e * sin (E m) = m) (m : ℝ) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ m ∧ (∀ᶠ t : ℝ in 𝓝 m, ψ t = E t) ∧
      (0 < m → m < 2 * π → ∀ᶠ z in 𝓝 (m : ℂ), 0 < z.im → ψ z = Eh e z) := by
  have hK : ∀ t : ℝ, K e (E t : ℂ) = t := fun t => by
    rw [K]; conv_rhs => rw [← hE t]
    push_cast; rfl
  have hne : 1 - (e : ℂ) * Complex.cos (E m : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [ccos_re] at this
    nlinarith [cos_le_one (E m)]
  obtain ⟨ψ, p1, p2, p3, p4⟩ := branch hne
  rw [hK] at p1 p2 p3
  refine ⟨ψ, p1, ?_, ?_⟩
  · have ht : Tendsto (fun t : ℝ => (E t : ℂ)) (𝓝 m) (𝓝 (E m : ℂ)) :=
      (Complex.continuous_ofReal.comp (E_cont h0 h1 hE)).tendsto m
    filter_upwards [ht.eventually p4] with t h
    rw [hK] at h
    exact h
  · intro m0 m1
    have km := kmono h0 h1
    have a0 : 0 < E m := by
      rw [← km.lt_iff_lt]; simp only [sin_zero, mul_zero, sub_zero]; rw [hE]; exact m0
    have a1 : E m < 2 * π := by
      rw [← km.lt_iff_lt]; simp only [sin_two_pi, mul_zero, sub_zero]; rw [hE]; exact m1
    have hc := p1.continuousAt
    have c1 : Tendsto (fun z => (ψ z).re) (𝓝 (m : ℂ)) (𝓝 (E m)) := by
      have := (Complex.continuous_re.tendsto _).comp hc.tendsto
      rw [p2] at this
      simpa [Function.comp_def] using this
    have c2 : Tendsto (fun z => (ψ z).im) (𝓝 (m : ℂ)) (𝓝 0) := by
      have := (Complex.continuous_im.tendsto _).comp hc.tendsto
      rw [p2] at this
      simpa [Function.comp_def] using this
    filter_upwards [p3, c1.eventually (lt_mem_nhds a0), c1.eventually (gt_mem_nhds a1),
      c2.eventually (sinh_small h0 h1)] with z q1 q2 q3 q4 hz
    refine (Eh_eq h0 h1 ⟨q2, q3, ?_⟩ q1).symm
    by_contra hn
    push Not at hn
    have h5 := K_im (e := e) (ψ z)
    rw [q1] at h5
    have h6 : |e * (cos (ψ z).re * sinh (ψ z).im)| ≤ |(ψ z).im| := by
      refine le_trans ?_ q4
      rw [abs_mul, abs_mul, abs_of_pos h0]
      have := abs_cos_le_one (ψ z).re
      have h7 := abs_nonneg (sinh (ψ z).im)
      nlinarith [mul_le_mul_of_nonneg_right this h7]
    rw [abs_of_nonpos hn] at h6
    linarith [(abs_le.1 h6).1]

end ThreeBody.StarVelocity

import ThreeBody.StarVelocity.Cont
/-! The height of the critical value is positive and determines e.  A relation on an interval holds on the line. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity
variable {e : ℝ}

lemma eta_pos (h0 : 0 < e) (h1 : e < 1) : 0 < eta e :=
  arcosh_pos (by rw [lt_div_iff₀ h0]; linarith)

lemma cosh_eta (h0 : 0 < e) (h1 : e < 1) : cosh (eta e) = 1 / e :=
  cosh_arcosh (by rw [le_div_iff₀ h0]; linarith)

lemma tangent {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (h : y ≠ a) : sinh a + cosh a * (y - a) < sinh y := by
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨c, hc, h2⟩ := exists_hasDerivAt_eq_slope sinh cosh h continuous_sinh.continuousOn
      (fun x _ => hasDerivAt_sinh x)
    rw [eq_div_iff (by linarith)] at h2
    have : cosh c < cosh a := cosh_lt_cosh.2 (by
      rw [abs_of_nonneg (hy.trans hc.1.le), abs_of_pos ha]; exact hc.2)
    nlinarith
  · obtain ⟨c, hc, h2⟩ := exists_hasDerivAt_eq_slope sinh cosh h continuous_sinh.continuousOn
      (fun x _ => hasDerivAt_sinh x)
    rw [eq_div_iff (by linarith)] at h2
    have : cosh a < cosh c := cosh_lt_cosh.2 (by
      rw [abs_of_pos ha, abs_of_pos (ha.trans hc.1)]; exact hc.1)
    nlinarith

lemma sig_max (h0 : 0 < e) (h1 : e < 1) {y : ℝ} (hy : 0 ≤ y) (h : y ≠ eta e) : y - e * sinh y < sig e := by
  have := mul_lt_mul_of_pos_left (tangent (eta_pos h0 h1) hy h) h0
  rw [cosh_eta h0 h1] at this
  have h3 : e * (sinh (eta e) + 1 / e * (y - eta e)) = e * sinh (eta e) + (y - eta e) := by field_simp
  rw [h3] at this
  rw [sig]; linarith

lemma sig_pos (h0 : 0 < e) (h1 : e < 1) : 0 < sig e := by
  have := sig_max h0 h1 le_rfl (eta_pos h0 h1).ne
  simpa using this

lemma sig_anti {a b : ℝ} (h0 : 0 < a) (h : a < b) (h1 : b < 1) : sig b < sig a := by
  have hb := eta_pos (h0.trans h) h1
  have hne : eta b ≠ eta a := by
    intro q
    have := congrArg cosh q
    rw [cosh_eta (h0.trans h) h1, cosh_eta h0 (h.trans h1), div_eq_div_iff (h0.trans h).ne' h0.ne'] at this
    linarith
  have := sig_max h0 (h.trans h1) hb.le hne
  have h3 := mul_lt_mul_of_pos_right h (sinh_pos_iff.2 hb)
  rw [sig]; linarith

lemma sig_inj {a b : ℝ} (ha0 : 0 < a) (ha : a < 1) (hb0 : 0 < b) (hb : b < 1) (h : sig a = sig b) : a = b := by
  rcases lt_trichotomy a b with q | q | q
  · exact absurd h (sig_anti ha0 q hb).ne'
  · exact q
  · exact absurd h (sig_anti hb0 q ha).ne

/-- the solution of Kepler's equation is real analytic -/
lemma E_analytic (h0 : 0 < e) (h1 : e < 1) {n T : ℝ} (hn : 0 < n) {E : ℝ → ℝ}
    (hE : ∀ t, E t - e * sin (E t) = n * (t - T)) (t : ℝ) : AnalyticAt ℝ (fun t => (E t : ℂ)) t := by
  have hE' : ∀ m, E (T + m / n) - e * sin (E (T + m / n)) = m := fun m => by
    rw [hE]; field_simp; ring
  obtain ⟨ψ, p1, p2, -⟩ := real_branch h0 h1 (E := fun m => E (T + m / n)) hE' (n * (t - T))
  have hl : AnalyticAt ℝ (fun t : ℝ => ((n * (t - T) : ℝ) : ℂ)) t := by
    have h2 : AnalyticAt ℝ (fun t : ℝ => n * (t - T)) t := by fun_prop
    exact (Complex.ofRealCLM.analyticAt _).comp h2
  have hc := (p1.restrictScalars (𝕜 := ℝ)).comp_of_eq hl rfl
  refine hc.congr ?_
  have ht : Tendsto (fun t : ℝ => n * (t - T)) (𝓝 t) (𝓝 (n * (t - T))) := by
    apply Continuous.tendsto; fun_prop
  filter_upwards [ht.eventually p2] with x hx
  have : T + n * (x - T) / n = x := by field_simp; ring
  simp only [Function.comp] 
  rw [hx, this]

lemma extend {ι : Type*} (s : Finset ι) (n e T α β : ι → ℝ) (E : ι → ℝ → ℝ)
    (hn : ∀ i ∈ s, 0 < n i) (h0 : ∀ i ∈ s, 0 < e i) (h1 : ∀ i ∈ s, e i < 1)
    (hE : ∀ i ∈ s, ∀ t, E i t - e i * sin (E i t) = n i * (t - T i))
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ∑ i ∈ s, (α i * Complex.cos (E i t) + β i * Complex.sin (E i t)) = G t) (t : ℝ) :
    ∑ i ∈ s, (α i * Complex.cos (E i t) + β i * Complex.sin (E i t)) = G t := by
  have hA : AnalyticOnNhd ℝ (fun t : ℝ => ∑ i ∈ s, ((α i : ℂ) * Complex.cos (E i t) +
      β i * Complex.sin (E i t)) - G t) univ := by
    intro t _
    refine AnalyticAt.sub (Finset.analyticAt_fun_sum _ fun i hi => ?_) ?_
    · have hEa := E_analytic (h0 i hi) (h1 i hi) (hn i hi) (hE i hi) t
      have hc : AnalyticAt ℝ (fun t => Complex.cos (E i t)) t :=
        (Complex.analyticAt_cos.restrictScalars (𝕜 := ℝ)).comp_of_eq hEa rfl
      have hs : AnalyticAt ℝ (fun t => Complex.sin (E i t)) t :=
        (Complex.analyticAt_sin.restrictScalars (𝕜 := ℝ)).comp_of_eq hEa rfl
      exact (analyticAt_const.mul hc).add (analyticAt_const.mul hs)
    · exact ((hG.analyticAt _).restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt t) rfl
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ((a + b) / 2))
    (by filter_upwards [Ioo_mem_nhds hm.1 hm.2] with x hx; simp [h x hx]) (mem_univ t)
  exact sub_eq_zero.1 this

end ThreeBody.StarVelocity

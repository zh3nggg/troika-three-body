import ThreeBody.StarVelocity.Main
/-! Circular orbits included; the right side is then a polynomial. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity

lemma poly_decay {N : ℝ} (hN : 0 < N) (p : Polynomial ℂ) :
    Tendsto (fun y : ℝ => ((rexp (-N * y) : ℝ) : ℂ) * p.eval (y * Complex.I)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have := hp.add hq
    simp only [Polynomial.eval_add, mul_add]
    simpa using this
  | monomial k a =>
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) N hN
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h).mul_const (a * Complex.I ^ k)
    simp only [Complex.ofReal_zero, zero_mul] at h2
    refine h2.congr fun y => ?_
    simp only [Function.comp, Polynomial.eval_monomial, rpow_natCast]
    push_cast; ring

lemma exp_decay {c : ℝ} (hc : 0 < c) : Tendsto (fun y : ℝ => ((rexp (-c * y) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => rexp (-c * y)) atTop (𝓝 0) := by
    refine tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (by linarith)
  have h2 : Tendsto (fun y : ℝ => ((rexp (-c * y) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp h
  rwa [Complex.ofReal_zero] at h2

lemma wave (n N a b y : ℝ) : ((rexp (-N * y) : ℝ) : ℂ) * (a * Complex.cos (n * (y * Complex.I)) + b * Complex.sin (n * (y * Complex.I)))
    = (a + b * Complex.I) / 2 * ((rexp (-(N - n) * y) : ℝ) : ℂ) + (a - b * Complex.I) / 2 * ((rexp (-(N + n) * y) : ℝ) : ℂ) := by
  have h1 : (n : ℂ) * (y * Complex.I) = ((n * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.cos_mul_I, Complex.sin_mul_I, Complex.cosh, Complex.sinh]
  have e1 : ((rexp (-(N - n) * y) : ℝ) : ℂ) = (rexp (-N * y) : ℝ) * Complex.exp ((n * y : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have e2 : ((rexp (-(N + n) * y) : ℝ) : ℂ) = (rexp (-N * y) : ℝ) * Complex.exp (-((n * y : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [e1, e2]; ring

/-- finitely many waves of different frequencies and a polynomial -/
lemma waves {ι : Type*} (s : Finset ι) (n a b : ι → ℝ) (hn : ∀ i ∈ s, 0 < n i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → n i ≠ n j) (p : Polynomial ℂ)
    (h : ∀ z : ℂ, ∑ i ∈ s, (a i * Complex.cos (n i * z) + b i * Complex.sin (n i * z)) = p.eval z) :
    ∀ i ∈ s, a i = 0 ∧ b i = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · intro i hi; simp [hs] at hi
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s n hs
    have hN := hn j hj
    have t1 : Tendsto (fun y : ℝ => ∑ i ∈ s, ((rexp (-n j * y) : ℝ) : ℂ) *
        (a i * Complex.cos (n i * (y * Complex.I)) + b i * Complex.sin (n i * (y * Complex.I)))) atTop
        (𝓝 (∑ i ∈ s, if i = j then ((a j + b j * Complex.I) / 2 : ℂ) else 0)) := by
      refine tendsto_finsetSum _ fun i hi => ?_
      simp_rw [wave]
      have q := (exp_decay (show 0 < n j + n i by linarith [hn i hi])).const_mul ((a i - b i * Complex.I) / 2)
      by_cases hij : i = j
      · subst hij
        simpa using (tendsto_const_nhds (x := ((a i + b i * Complex.I) / 2 : ℂ))).add q
      · have hlt : n i < n j := lt_of_le_of_ne (hmax i hi) (hd i hi j hj hij)
        have q2 := (exp_decay (show 0 < n j - n i by linarith)).const_mul ((a i + b i * Complex.I) / 2)
        simpa [hij] using q2.add q
    have t2 := poly_decay hN p
    have key := tendsto_nhds_unique t1 (t2.congr fun y => by rw [← h, Finset.mul_sum])
    rw [Finset.sum_ite_eq' s j, ite_eq_left hj] at key
    have hz : a j = 0 ∧ b j = 0 := by
      have r := congrArg Complex.re key
      have i := congrArg Complex.im key
      simp at r i
      exact ⟨r, i⟩
    have hsub : ∀ i ∈ s.erase j, i ∈ s := fun i => Finset.mem_of_mem_erase
    have hr := ih (s.erase j) (Finset.erase_ssubset hj) (fun i hi => hn i (hsub i hi))
      (fun i hi l hl => hd i (hsub i hi) l (hsub l hl)) (fun z => by
        rw [← h z, ← Finset.add_sum_erase s _ hj]; simp [hz.1, hz.2])
    intro i hi
    by_cases hij : i = j
    · rw [hij]; exact hz
    · exact hr i (Finset.mem_erase.2 ⟨hij, hi⟩)

/-- The theorem with circular orbits. For a circle the phase is part of the amplitudes, so T = 0. -/
theorem independent_all {ι : Type*} (s : Finset ι) (n e T α β : ι → ℝ) (E : ι → ℝ → ℝ)
    (hn : ∀ i ∈ s, 0 < n i) (h0 : ∀ i ∈ s, 0 ≤ e i) (h1 : ∀ i ∈ s, e i < 1) (hT : ∀ i ∈ s, e i = 0 → T i = 0)
    (hE : ∀ i ∈ s, ∀ t, E i t - e i * sin (E i t) = n i * (t - T i))
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → n i = n j → e i = e j → ∀ k : ℤ, n j * (T j - T i) ≠ 2 * π * k)
    (p : Polynomial ℂ) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ((∑ i ∈ s, (α i * cos (E i t) + β i * sin (E i t)) : ℝ) : ℂ) = p.eval (t : ℂ)) :
    ∀ i ∈ s, α i = 0 ∧ β i = 0 := by
  classical
  set sp := s.filter fun i => 0 < e i
  set sc := s.filter fun i => ¬ 0 < e i
  have mp : ∀ i ∈ sp, i ∈ s ∧ 0 < e i := fun i hi => Finset.mem_filter.1 hi
  have mc : ∀ i ∈ sc, i ∈ s ∧ e i = 0 := fun i hi =>
    ⟨(Finset.mem_filter.1 hi).1, le_antisymm (not_lt.1 (Finset.mem_filter.1 hi).2) (h0 i (Finset.mem_filter.1 hi).1)⟩
  have hEc : ∀ i ∈ sc, ∀ t, E i t = n i * t := fun i hi t => by
    have := hE i (mc i hi).1 t
    rw [(mc i hi).2, hT i (mc i hi).1 (mc i hi).2] at this
    linarith
  set C : ℂ → ℂ := fun z => ∑ i ∈ sc, (α i * Complex.cos (n i * z) + β i * Complex.sin (n i * z))
  have hC : Differentiable ℂ C := by
    refine Differentiable.fun_sum fun i _ => ?_
    fun_prop
  have hCr : ∀ t : ℝ, C t = ((∑ i ∈ sc, (α i * cos (E i t) + β i * sin (E i t)) : ℝ) : ℂ) := fun t => by
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hEc i hi t]; push_cast; rfl
  have hsplit : ∀ t, ∑ i ∈ s, (α i * cos (E i t) + β i * sin (E i t)) =
      ∑ i ∈ sp, (α i * cos (E i t) + β i * sin (E i t)) + ∑ i ∈ sc, (α i * cos (E i t) + β i * sin (E i t)) :=
    fun t => (Finset.sum_filter_add_sum_filter_not s _ _).symm
  have r1 := independent sp n e T α β E (fun i hi => hn i (mp i hi).1) (fun i hi => (mp i hi).2)
    (fun i hi => h1 i (mp i hi).1) (fun i hi => hE i (mp i hi).1)
    (fun i hi j hj => hdist i (mp i hi).1 j (mp j hj).1) (G := fun z => p.eval z - C z)
    (p.differentiable.sub hC) hab (fun t ht => by
      rw [← h t ht, hCr, hsplit]; push_cast; ring)
  have r2 : ∀ t ∈ Ioo a b, C t = p.eval (t : ℂ) := fun t ht => by
    rw [← h t ht, hsplit, hCr, Finset.sum_eq_zero (s := sp) fun i hi => by rw [(r1 i hi).1, (r1 i hi).2]; ring, zero_add]
  have r3 : ∀ z, C z = p.eval z := by
    have hA : AnalyticOnNhd ℂ (fun z => C z - p.eval z) univ := fun z _ => (hC.sub p.differentiable).analyticAt z
    have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] ((a + b) / 2)) (𝓝[≠] (((a + b) / 2 : ℝ) : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact fun q => ht (Complex.ofReal_injective q)
    have hf : ∃ᶠ z in 𝓝[≠] (((a + b) / 2 : ℝ) : ℂ), C z - p.eval z = 0 := by
      refine ht.frequently (Eventually.frequently ?_)
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hm.1 hm.2)] with t h2
      rw [r2 t h2, sub_self]
    intro z
    exact sub_eq_zero.1 (hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _) hf (mem_univ z))
  have r4 := waves sc n α β (fun i hi => hn i (mc i hi).1) (fun i hi j hj hij q =>
    hdist i (mc i hi).1 j (mc j hj).1 hij q ((mc i hi).2.trans (mc j hj).2.symm) 0 (by
      rw [hT i (mc i hi).1 (mc i hi).2, hT j (mc j hj).1 (mc j hj).2]; simp)) p r3
  intro i hi
  by_cases q : 0 < e i
  · exact r1 i (Finset.mem_filter.2 ⟨hi, q⟩)
  · exact r4 i (Finset.mem_filter.2 ⟨hi, q⟩)

end ThreeBody.StarVelocity

import ThreeBody.StarVelocity.Step
/-! The step that removes one class, and the theorem. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity

section
variable {ι : Type*} {s : Finset ι} {n e T α β : ι → ℝ} {E : ι → ℝ → ℝ} {G : ℂ → ℂ}

/-- a time just after a singular time of j, at which no planet is singular -/
lemma choose_pt (hn : ∀ i ∈ s, 0 < n i) {nj Tj : ℝ} (hj : 0 < nj) :
    ∃ x : ℝ, Tj < x ∧ x < Tj + 2 * π / nj ∧ (∀ i ∈ s, ∀ k : ℤ, n i * (x - T i) ≠ 2 * π * k) ∧
      ∀ i ∈ s, nj < n i → 2 * π < n i * (Tj + 2 * π / nj - x) := by
  have hp := pi_pos
  have a1 : ∀ᶠ x in 𝓝[>] Tj, x ∈ Ioo Tj (Tj + 2 * π / nj) :=
    Ioo_mem_nhdsGT (by have : 0 < 2 * π / nj := by positivity
                       linarith)
  have a2 : ∀ᶠ x in 𝓝[>] Tj, ∀ i ∈ s, ∀ k : ℤ, n i * (x - T i) ≠ 2 * π * k := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hni := hn i hi
    set m := ⌊n i * (Tj - T i) / (2 * π)⌋
    have m1 : (m : ℝ) * (2 * π) ≤ n i * (Tj - T i) := by
      rw [← le_div_iff₀ (by positivity)]; exact Int.floor_le _
    have m2 : n i * (Tj - T i) < (m + 1) * (2 * π) := by
      rw [← div_lt_iff₀ (by positivity)]; exact Int.lt_floor_add_one _
    have ht : Tendsto (fun x => n i * (x - T i)) (𝓝[>] Tj) (𝓝 (n i * (Tj - T i))) := by
      have : Tendsto (fun x => n i * (x - T i)) (𝓝 Tj) (𝓝 (n i * (Tj - T i))) := by
        apply Continuous.tendsto; fun_prop
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (gt_mem_nhds m2), self_mem_nhdsWithin] with x h1 h2 k hk
    have h3 : n i * (Tj - T i) < n i * (x - T i) := by
      have : Tj < x := h2
      gcongr
    rw [hk] at h1 h3
    have b1 : (m : ℝ) < k := by
      by_contra hh; push Not at hh; nlinarith
    have b2 : (k : ℝ) < m + 1 := by
      by_contra hh; push Not at hh; nlinarith
    have b1' : m < k := by exact_mod_cast b1
    have b2' : k < m + 1 := by exact_mod_cast b2
    omega
  have a3 : ∀ᶠ x in 𝓝[>] Tj, ∀ i ∈ s, nj < n i → 2 * π < n i * (Tj + 2 * π / nj - x) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases hh : nj < n i
    · have ht : Tendsto (fun x => n i * (Tj + 2 * π / nj - x)) (𝓝 Tj) (𝓝 (n i * (Tj + 2 * π / nj - Tj))) := by
        apply Continuous.tendsto; fun_prop
      have hv : 2 * π < n i * (Tj + 2 * π / nj - Tj) := by
        rw [show n i * (Tj + 2 * π / nj - Tj) = n i * (2 * π) / nj by ring, lt_div_iff₀ hj]
        nlinarith
      filter_upwards [(ht.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hv)] with x hx _ using hx
    · exact Eventually.of_forall fun x h => absurd h hh
  obtain ⟨x, h1, h2, h3⟩ := (a1.and (a2.and a3)).exists
  exact ⟨x, h1.1, h1.2, h2, h3⟩

lemma gap {n T x : ℝ} (h : ∀ k : ℤ, n * (x - T) ≠ 2 * π * k) :
    0 < n * (x - T) - 2 * π * ⌊n * (x - T) / (2 * π)⌋ ∧
      n * (x - T) - 2 * π * ⌊n * (x - T) / (2 * π)⌋ < 2 * π := by
  have hp := pi_pos
  set m := ⌊n * (x - T) / (2 * π)⌋
  have m1 : (m : ℝ) * (2 * π) ≤ n * (x - T) := by
    rw [← le_div_iff₀ (by positivity)]; exact Int.floor_le _
  have m2 : n * (x - T) < (m + 1) * (2 * π) := by
    rw [← div_lt_iff₀ (by positivity)]; exact Int.lt_floor_add_one _
  have := h m
  constructor
  · rcases m1.eq_or_lt with q | q
    · exact absurd (by linarith : n * (x - T) = 2 * π * m) this
    · linarith
  · linarith

/-- a term that stays regular while its eccentric anomaly runs into a critical point is zero -/
lemma critical {n e T a b : ℝ} (hn : 0 < n) (h0 : 0 < e) (h1 : e < 1) {c : ℂ} {R : ℂ → ℂ}
    (hc : L n T 0 c = ⟨2 * π, sig e⟩) (hR : AnalyticAt ℂ R c)
    (h : ∀ z : ℂ, c.im < z.im → W a b (Eh e (L n T 0 z)) = R z) : a = 0 ∧ b = 0 := by
  have hS := surj h0 h1
  set z : ℝ → ℂ := fun ε => c + ((ε / n : ℝ) : ℂ) * Complex.I
  set w0 : ℂ := ⟨2 * π, eta e⟩
  have hLz : ∀ ε, L n T 0 (z ε) = ⟨2 * π, sig e + ε⟩ := by
    intro ε
    have h2 : L n T 0 (z ε) = L n T 0 c + (ε : ℂ) * Complex.I := by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [L, z]; push_cast; field_simp; ring
    rw [h2, hc]; apply Complex.ext <;> simp
  have hlim : Tendsto (fun ε => Eh e (L n T 0 (z ε))) (𝓝[>] 0) (𝓝 w0) := by
    simp_rw [hLz]
    exact Eh_lim h0 h1 hS (sig_pos h0 h1) (lev_zero h0 h1).1 (lev_zero h0 h1).2
  have hz : Tendsto z (𝓝[>] 0) (𝓝 c) := by
    have : Tendsto z (𝓝 0) (𝓝 (z 0)) := by apply Continuous.tendsto; fun_prop
    have h2 : z 0 = c := by simp [z]
    rw [h2] at this
    exact this.mono_left nhdsWithin_le_nhds
  have key : ∀ ε : ℝ, 0 < ε → ((-a * Complex.sin (Eh e (L n T 0 (z ε))) + b * Complex.cos (Eh e (L n T 0 (z ε)))) * n : ℂ)
      = (1 - e * Complex.cos (Eh e (L n T 0 (z ε)))) * deriv R (z ε) := by
    intro ε hε
    have hD : ∀ z' : ℂ, c.im < z'.im → L n T 0 z' ∈ D e := by
      intro z' h3
      have h4 := congrArg Complex.im hc
      rw [L_im] at h4
      simp only at h4
      have h5 : sig e < n * z'.im := by rw [← h4]; gcongr
      exact ⟨by rw [L_im]; exact (sig_pos h0 h1).trans h5, Or.inr (by rw [L_im]; exact h5)⟩
    have hzim : c.im < (z ε).im := by
      have : 0 < ε / n := by positivity
      simp only [z, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im]; linarith
    have hnb : ∀ᶠ z' in 𝓝 (z ε), c.im < z'.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzim
    set f : ℂ → ℂ := fun z' => Eh e (L n T 0 z')
    have hf : HasDerivAt f (deriv f (z ε)) (z ε) :=
      ((Eh_analytic h0 h1 hS (hD _ hzim)).comp_of_eq (L_an _ _ _ _) rfl).differentiableAt.hasDerivAt
    have d1 : (1 - e * Complex.cos (f (z ε))) * deriv f (z ε) = n := by
      have q1 : HasDerivAt (fun z' => K e (f z')) ((1 - e * Complex.cos (f (z ε))) * deriv f (z ε)) (z ε) :=
        (K_strict (e := e) (f (z ε))).hasDerivAt.comp _ hf
      have q2 : HasDerivAt (L n T 0) (n : ℂ) (z ε) := by
        have := (((hasDerivAt_id (z ε)).sub_const (T : ℂ)).const_mul (n : ℂ)).sub_const ((2 * π * (0 : ℤ) : ℝ) : ℂ)
        exact (by simpa using this : HasDerivAt (fun z' => (n : ℂ) * (z' - T) - ((2 * π * (0 : ℤ) : ℝ) : ℂ)) (n : ℂ) (z ε))
      refine q1.unique (q2.congr_of_eventuallyEq ?_)
      filter_upwards [hnb] with z' h3 using (Eh_spec hS (hD z' h3)).2
    have d2 : (a * (-Complex.sin (f (z ε)) * deriv f (z ε)) + b * (Complex.cos (f (z ε)) * deriv f (z ε)) : ℂ) = deriv R (z ε) := by
      have q1 : HasDerivAt (fun z' => W a b (f z')) (a * (-Complex.sin (f (z ε)) * deriv f (z ε)) + b * (Complex.cos (f (z ε)) * deriv f (z ε))) (z ε) :=
        (((Complex.hasDerivAt_cos _).comp _ hf).const_mul _).add (((Complex.hasDerivAt_sin _).comp _ hf).const_mul _)
      have q2 : (fun z' => W a b (f z')) =ᶠ[𝓝 (z ε)] R := by
        filter_upwards [hnb] with z' h3 using h z' h3
      rw [← q2.deriv_eq, q1.deriv]
    show (-a * Complex.sin (f (z ε)) + b * Complex.cos (f (z ε))) * n = (1 - e * Complex.cos (f (z ε))) * deriv R (z ε)
    rw [← d2]; linear_combination (-(-a * Complex.sin (f (z ε)) + b * Complex.cos (f (z ε)))) * d1
  have hsin := (Complex.continuous_sin.tendsto w0).comp hlim
  have hcos := (Complex.continuous_cos.tendsto w0).comp hlim
  have l1 := ((hsin.const_mul (-a : ℂ)).add (hcos.const_mul (b : ℂ))).mul_const (n : ℂ)
  have l2 := ((hcos.const_mul (e : ℂ)).const_sub 1).mul (hR.deriv.continuousAt.tendsto.comp hz)
  have l3 := tendsto_nhds_unique (l1.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)) l2
  have c0 : Complex.cos w0 = ((1 / e : ℝ) : ℂ) := by
    rw [← cosh_eta h0 h1]
    apply Complex.ext
    · rw [ccos_re]; simp [w0]
    · rw [ccos_im]; simp [w0]
  have s0 : Complex.sin w0 = ((sinh (eta e) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [csin_re, Complex.re_ofReal_mul]; simp [w0]
    · rw [csin_im, Complex.im_ofReal_mul]; simp [w0]
  rw [c0, s0] at l3
  have he : (e : ℂ) * ((1 / e : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel h0.ne', Complex.ofReal_one]
  rw [he, sub_self, zero_mul] at l3
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have l4 := (mul_eq_zero.1 l3).resolve_right hn'
  have r := congrArg Complex.re l4
  have i := congrArg Complex.im l4
  have hs : 0 < sinh (eta e) := sinh_pos_iff.2 (eta_pos h0 h1)
  rw [← Complex.ofReal_neg] at r i
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero, mul_one,
    zero_add, add_zero] at r i
  constructor
  · rcases mul_eq_zero.1 i with q | q
    · linarith
    · exact absurd q hs.ne'
  · rcases mul_eq_zero.1 r with q | q
    · exact q
    · exact absurd q (by positivity)

/-- the class with the highest singularities and, among these, the longest period has no amplitude -/
theorem top_vanish [DecidableEq ι] (hn : ∀ i ∈ s, 0 < n i) (h0 : ∀ i ∈ s, 0 < e i) (h1 : ∀ i ∈ s, e i < 1)
    (hE : ∀ i ∈ s, ∀ t, E i t - e i * sin (E i t) = n i * (t - T i)) (hG : Differentiable ℂ G)
    (h : ∀ t : ℝ, ∑ i ∈ s, W (α i) (β i) (E i t) = G t) {j : ι} (hj : j ∈ s)
    (hmax : ∀ i ∈ s, sig (e i) / n i ≤ sig (e j) / n j)
    (hmin : ∀ i ∈ s, sig (e i) / n i = sig (e j) / n j → n j ≤ n i)
    (hdist : ∀ i ∈ s, i ≠ j → n i = n j → e i = e j → ∀ k : ℤ, n j * (T j - T i) ≠ 2 * π * k) :
    α j = 0 ∧ β j = 0 := by
  have hp := pi_pos
  have nj := hn j hj
  obtain ⟨x, x1, x2, x3, x4⟩ := choose_pt (T := T) hn (Tj := T j) nj
  set k : ι → ℤ := fun i => ⌊n i * (x - T i) / (2 * π)⌋ with hkdef
  have hk : ∀ i ∈ s, 0 < n i * (x - T i) - 2 * π * k i ∧ n i * (x - T i) - 2 * π * k i < 2 * π :=
    fun i hi => gap (x3 i hi)
  have kj : k j = 0 := by
    rw [hkdef]; simp only
    rw [Int.floor_eq_zero_iff]
    have q1 : 0 < n j * (x - T j) := mul_pos nj (by linarith)
    have q2 : n j * (x - T j) < 2 * π := by
      have : x - T j < 2 * π / n j := by linarith
      rw [lt_div_iff₀ nj] at this; linarith
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; exact q2⟩
  set H := sig (e j) / n j with hHdef
  have hH0 : 0 < H := div_pos (sig_pos (h0 j hj) (h1 j hj)) nj
  have hH : ∀ i ∈ s, sig (e i) ≤ n i * H := fun i hi => by
    have := hmax i hi
    rw [div_le_iff₀ (hn i hi)] at this; linarith
  have hup := upper_rel hn h0 h1 hE hG h x k hk hH0 hH
  set r := T j + 2 * π / n j with hr
  set c : ℂ := ⟨r, H⟩
  have hrT : n j * (r - T j) = 2 * π := by rw [hr]; field_simp; ring
  have hc : L (n j) (T j) 0 c = ⟨2 * π, sig (e j)⟩ := by
    apply Complex.ext
    · rw [L_re]; show n j * (r - T j) - _ = _; rw [hrT]; simp
    · rw [L_im]; show n j * H = _; rw [hHdef]; field_simp
  have hreg : ∀ i ∈ s.erase j, L (n i) (T i) (k i) c ∈ D (e i) := by
    intro i hi'
    obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi'
    refine ⟨by rw [L_im]; exact mul_pos (hn i hi) hH0, ?_⟩
    rcases (hmax i hi).lt_or_eq with q | q
    · right; rw [L_im]; show _ < n i * H
      rw [div_lt_iff₀ (hn i hi)] at q; linarith
    · left
      rw [L_re]; show n i * (r - T i) - _ ≠ 0 ∧ n i * (r - T i) - _ ≠ _
      have g1 : 0 < n i * (r - x) := mul_pos (hn i hi) (by linarith)
      have g2 : n i * (r - T i) = n i * (r - x) + n i * (x - T i) := by ring
      have g3 := (hk i hi).1
      refine ⟨by linarith, fun g4 => ?_⟩
      rcases (hmin i hi q).lt_or_eq with p | p
      · have := x4 i hi p; linarith
      · have ee : e i = e j := by
          apply sig_inj (h0 i hi) (h1 i hi) (h0 j hj) (h1 j hj)
          rw [← p] at q; rw [hHdef] at q; field_simp at q; exact q
        refine hdist i hi hij p.symm ee (k i) ?_
        rw [← p] at g4
        have : n j * (r - T i) = n j * (r - T j) + n j * (T j - T i) := by ring
        linarith
  refine critical nj (h0 j hj) (h1 j hj) (T := T j)
    (R := fun z => G z - ∑ i ∈ s.erase j, W (α i) (β i) (Eh (e i) (L (n i) (T i) (k i) z))) hc ?_ ?_
  · refine (hG.analyticAt _).sub (Finset.analyticAt_fun_sum _ fun i hi => ?_)
    have hi2 := Finset.mem_of_mem_erase hi
    exact (W_an _ _ _).comp_of_eq ((Eh_analytic (h0 i hi2) (h1 i hi2) (surj (h0 i hi2) (h1 i hi2))
      (hreg i hi)).comp_of_eq (L_an _ _ _ _) rfl) rfl
  · intro z hz
    have := hup z hz
    rw [← Finset.add_sum_erase s _ hj, kj] at this
    rw [← this]; ring
end
end ThreeBody.StarVelocity

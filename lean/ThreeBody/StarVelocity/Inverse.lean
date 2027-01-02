import ThreeBody.StarVelocity.Curve
/-! Kepler's map z - e sin z on the half strip 0 < Re z < 2π, Im z > 0 is injective, with a large image. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity

noncomputable def K (e : ℝ) (z : ℂ) : ℂ := z - e * Complex.sin z
def HS : Set ℂ := {z | 0 < z.re ∧ z.re < 2 * π ∧ 0 < z.im}
noncomputable def eta (e : ℝ) : ℝ := arcosh (1 / e)
noncomputable def sig (e : ℝ) : ℝ := eta e - e * sinh (eta e)
def D (e : ℝ) : Set ℂ := {M | 0 < M.im ∧ ((M.re ≠ 0 ∧ M.re ≠ 2 * π) ∨ sig e < M.im)}

variable {e : ℝ}

lemma csin_re (z : ℂ) : (Complex.sin z).re = sin z.re * cosh z.im := by
  conv_lhs => rw [Complex.sin_eq z]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
lemma csin_im (z : ℂ) : (Complex.sin z).im = cos z.re * sinh z.im := by
  conv_lhs => rw [Complex.sin_eq z]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
lemma ccos_re (z : ℂ) : (Complex.cos z).re = cos z.re * cosh z.im := by
  conv_lhs => rw [Complex.cos_eq z]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
lemma ccos_im (z : ℂ) : (Complex.cos z).im = -(sin z.re * sinh z.im) := by
  conv_lhs => rw [Complex.cos_eq z]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

lemma K_re (z : ℂ) : (K e z).re = z.re - e * (sin z.re * cosh z.im) := by simp [K, csin_re]
lemma K_im (z : ℂ) : (K e z).im = z.im - e * (cos z.re * sinh z.im) := by simp [K, csin_im]

/-- reflection in the line Re z = π -/
noncomputable def rf (z : ℂ) : ℂ := ⟨2 * π - z.re, z.im⟩
lemma rf_rf (z : ℂ) : rf (rf z) = z := by apply Complex.ext <;> simp [rf]
lemma rf_mem {z : ℂ} (h : z ∈ HS) : rf z ∈ HS := ⟨by simpa [rf] using h.2.1, by simpa [rf] using h.1, h.2.2⟩
lemma K_rf (z : ℂ) : K e (rf z) = rf (K e z) := by
  apply Complex.ext
  · rw [K_re]; simp [rf, K_re, sin_two_pi_sub]; ring
  · rw [K_im]; simp [rf, K_im, cos_two_pi_sub]

lemma re_trich (h0 : 0 < e) {z : ℂ} (hz : z ∈ HS) :
    (z.re < π ∧ (K e z).re < π) ∨ (z.re = π ∧ (K e z).re = π) ∨ (π < z.re ∧ π < (K e z).re) := by
  rw [K_re]
  have hc := cosh_pos z.im
  rcases lt_trichotomy z.re π with h | h | h
  · left; refine ⟨h, ?_⟩
    have := sin_pos_of_pos_of_lt_pi hz.1 h
    have : 0 < e * (sin z.re * cosh z.im) := by positivity
    linarith
  · right; left; exact ⟨h, by rw [h]; simp⟩
  · right; right; refine ⟨h, ?_⟩
    have h3 : 0 < sin (2 * π - z.re) := sin_pos_of_pos_of_lt_pi (by linarith [hz.2.1]) (by linarith)
    rw [sin_two_pi_sub] at h3
    have : 0 < e * (-sin z.re * cosh z.im) := by positivity
    linarith

lemma inj_left (h0 : 0 < e) (h1 : e < 1) {z w : ℂ} (hz : z ∈ HS) (hw : w ∈ HS) (h : K e z = K e w)
    (hl : z.re < π) : z = w := by
  have hl' : w.re < π := by
    rcases re_trich h0 hz with a | a | a <;> rcases re_trich h0 hw with b | b | b <;>
      (rw [h] at a; linarith [a.1, a.2, b.1, b.2])
  obtain ⟨a1, a2⟩ := ht_eq h0 hz.1 hl hz.2.2 (K_re (e := e) z).symm
  obtain ⟨b1, b2⟩ := ht_eq h0 hw.1 hl' hw.2.2 (K_re (e := e) w).symm
  rw [← h] at b1 b2
  have hx : z.re = w.re := by
    apply (lev_mono h0 h1 _).injOn a1 b1
    rw [lev, lev, a2, b2]
    have := congrArg Complex.im h
    rw [K_im, K_im] at this
    linarith
  apply Complex.ext hx
  rw [← a2, ← b2, hx]

theorem K_inj (h0 : 0 < e) (h1 : e < 1) : InjOn (K e) HS := by
  intro z hz w hw h
  rcases lt_trichotomy z.re π with hl | hl | hl
  · exact inj_left h0 h1 hz hw h hl
  · have hl' : w.re = π := by
      rcases re_trich h0 hz with a | a | a <;> rcases re_trich h0 hw with b | b | b <;>
        (rw [h] at a; linarith [a.1, a.2, b.1, b.2])
    apply Complex.ext (hl.trans hl'.symm)
    have := congrArg Complex.im h
    rw [K_im, K_im, hl, hl', cos_pi] at this
    have hm : StrictMono (fun y : ℝ => y + e * sinh y) :=
      strictMono_id.add (sinh_strictMono.const_mul h0)
    apply hm.injective
    show z.im + e * sinh z.im = w.im + e * sinh w.im
    linarith
  · have := inj_left h0 h1 (rf_mem hz) (rf_mem hw) (by rw [K_rf, K_rf, h]) (by simp [rf]; linarith)
    rw [← rf_rf z, this, rf_rf]

lemma deriv_ne (h0 : 0 < e) {z : ℂ} (hz : z ∈ HS) : 1 - (e : ℂ) * Complex.cos z ≠ 0 := by
  intro h
  have h2 := congrArg Complex.im h
  have h3 := congrArg Complex.re h
  simp [ccos_re, ccos_im] at h2 h3
  have hs : 0 < sinh z.im := sinh_pos_iff.2 hz.2.2
  have h4 : sin z.re = 0 := by
    rcases h2 with h2 | h2 | h2
    · linarith
    · exact h2
    · exact absurd h2 hz.2.2.ne'
  have h5 : z.re = π := by
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h4
    have a := hz.1; have b := hz.2.1
    rw [← hn] at a b
    have p := pi_pos
    have n1 : (0 : ℝ) < n := by by_contra hh; push Not at hh; nlinarith
    have n2 : (n : ℝ) < 2 := by by_contra hh; push Not at hh; nlinarith
    have : n = 1 := by
      have : 0 < n := by exact_mod_cast n1
      have : n < 2 := by exact_mod_cast n2
      omega
    rw [← hn, this]; simp
  rw [h5, cos_pi] at h3
  nlinarith [cosh_pos z.im]

lemma K_strict (z : ℂ) : HasStrictDerivAt (K e) (1 - (e : ℂ) * Complex.cos z) z :=
  (hasStrictDerivAt_id z).sub ((Complex.hasStrictDerivAt_sin z).const_mul _)

/-- analytic local branch of the inverse -/
lemma branch {z : ℂ} (hz : 1 - (e : ℂ) * Complex.cos z ≠ 0) : ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ (K e z) ∧
    ψ (K e z) = z ∧ (∀ᶠ M in 𝓝 (K e z), K e (ψ M) = M) ∧ ∀ᶠ w in 𝓝 z, ψ (K e w) = w := by
  have hs := (K_strict (e := e) z).hasStrictFDerivAt_equiv hz
  refine ⟨hs.localInverse _ _ _, ?_, hs.localInverse_apply_image, hs.eventually_right_inverse,
    hs.eventually_left_inverse⟩
  have hA : AnalyticAt ℂ (K e) z := by unfold K; fun_prop
  have hs' : HasFDerivAt (K e) ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hz) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) z :=
    hs.hasFDerivAt
  exact (ContDiffAt.to_localInverse (n := ⊤) hA.contDiffAt hs' (by simp)).analyticAt

end ThreeBody.StarVelocity

import ThreeBody.FrameMotion
import ThreeBody.EnergyStep

/-!
# The energy of the pair up to order `1 / J⁴`, as long as the motion stays in the good region
-/

open Set Matrix

namespace ThreeBody.KS

open FastPhase Hill

lemma charge_point {l : ℝ} (hl : l ≠ 0) (A B : ℝ) (u U : Fin 4 → ℝ) (r P : Fin 3 → ℝ) :
    charge (point l A B u U r P) = ((u ⬝ᵥ U : ℝ) : ℂ) := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  rw [charge, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cu_point, cU_point]; push_cast; field_simp

namespace Data

lemma G_point (d : Data) (u U : Fin 4 → ℝ) (x r : Space) (P : Fin 3 → ℝ) (hu : ks u = x.ofLp) :
    d.G (point d.l (d.J ^ 2) d.J⁻¹ u U r.ofLp P)
      = (((P ⬝ᵥ P / (2 * d.ν) + realV d.g₁ d.β₁ d.g₂ d.β₂ r x) / d.η : ℝ) : ℂ) := by
  have hJ : (d.J : ℂ) ≠ 0 := by exact_mod_cast d.hJ.ne'
  rw [G, sum_cP_point, place_point _ _ _ _ _ _ _ d.hl.ne' (pow_ne_zero 2 d.hJ.ne'), hu, V,
    newtonV_real]
  push_cast
  field_simp

variable {d : Data} {R ρ Q δ Λ M c : ℝ} (B : d.Big R ρ Q δ Λ)

include B

/-- **The value of the average** at a real point: the energy of the outer motion. -/
theorem Big.mean_value {z : Phase} {e : ℝ} (hz : z ∈ core (R - 1) (2 * ρ) (Q - 1) M)
    (hc : charge z = c) (he : d.G z = e) :
    |(((region_symmetry d.σ R ρ Q (M + 1) δ).mean (B.obs (M + 1))).1 (d.new z)).re
      - (d.ck * e / 2 - d.ck)| ≤ Λ ^ 34 / d.J ^ 4 := by
  have h0 := B.Λ0
  have hJ := d.hJ
  obtain ⟨w₀, ℓ, L⟩ := B.new_loc hz hc
  have h1 := B.mean_le (B.new_core hz hc).1
  have h2 := B.S_sub L
  have h3 := B.G_sub L
  rw [old_new, he] at h3
  generalize ((region_symmetry d.σ R ρ Q (M + 1) δ).mean (B.obs (M + 1))).1 (d.new z) = m at h1 ⊢
  generalize d.S (d.new z) = s at h2 h3
  generalize d.S₀ (d.new z) = s₀ at h1 h2
  have e1 : m - ((d.ck * e / 2 - d.ck : ℝ) : ℂ) = (m - (d.ck * s₀ / 2 - d.ck))
      - (d.ck : ℂ) / 2 * ((s - s₀) + (e - s)) := by push_cast; ring
  have n1 : ‖(d.ck : ℂ) / 2‖ ≤ Λ := by
    rw [norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
    linarith [B.ck_le, abs_nonneg d.ck]
  have n2 : ‖(s - s₀) + ((e : ℂ) - s)‖ ≤ Λ ^ 22 / d.J ^ 4 := by
    have f1 := B.absorb (c := 1) (by norm_num) 0 18 21 4 4 (by norm_num) (by norm_num) le_rfl
    have f2 := B.absorb (c := 2) (by norm_num) 1 21 22 4 4 (by norm_num) (by norm_num) le_rfl
    have := norm_add_le (s - s₀) ((e : ℂ) - s)
    linarith
  have n3 : ‖(d.ck : ℂ) / 2 * ((s - s₀) + (e - s))‖ ≤ Λ ^ 23 / d.J ^ 4 := by
    rw [norm_mul]
    calc _ ≤ Λ * (Λ ^ 22 / d.J ^ 4) := mul_le_mul n1 n2 (norm_nonneg _) h0.le
      _ = _ := by ring
  have h4 := norm_sub_le (m - (d.ck * s₀ / 2 - d.ck)) ((d.ck : ℂ) / 2 * ((s - s₀) + (e - s)))
  rw [← e1] at h4
  have h5 := Complex.abs_re_le_norm (m - ((d.ck * e / 2 - d.ck : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at h5
  have f1 := B.absorb (c := 1) (by norm_num) 0 23 32 4 4 (by norm_num) (by norm_num) le_rfl
  have f2 := B.absorb (c := 2) (by norm_num) 1 32 34 4 4 (by norm_num) (by norm_num) le_rfl
  linarith

/-- **Stability along a motion** of the regularised Hamiltonian on its zero level. -/
theorem Big.mean_moves {γ : ℝ → Phase} {T : ℝ} (hT : 0 ≤ T)
    (inc : ∀ s ∈ Icc 0 T, γ s ∈ core (R - 1) (2 * ρ) (Q - 1) M)
    (hc : ∀ s ∈ Icc 0 T, ∃ c : ℝ, charge (γ s) = c)
    (zero : ∀ s ∈ Icc 0 T, oscillator (γ s) + d.per (γ s) = 0)
    (hγ : ∀ s ∈ Icc 0 T, HasDerivAt γ
      (jay d.σ (fderiv ℂ oscillator (γ s) + fderiv ℂ d.per (γ s))) s) :
    |(((region_symmetry d.σ R ρ Q (M + 1) δ).mean (B.obs (M + 1))).1 (d.new (γ T))).re
      - (((region_symmetry d.σ R ρ Q (M + 1) δ).mean (B.obs (M + 1))).1 (d.new (γ 0))).re|
      ≤ 60 * (8 + 6 * d.J) * (Λ ^ 38 / d.J ^ 3) ^ 2
        + 40 * (8 + 6 * d.J) * (Λ ^ 38 / d.J ^ 3) ^ 2
          * 2 ^ (-(δ / (256 * (Λ ^ 38 / d.J ^ 3)))) * (2 * T) := by
  have h0 := B.Λ0
  have hJ := d.hJ
  have δ0 := B.δ0
  set ε := Λ ^ 38 / d.J ^ 3 with hε
  have ε0 : 0 < ε := by positivity
  have small : 512 * ε ≤ δ := by
    have h1 : (512 : ℝ) ≤ Λ ^ 9 := B.num 9 (by norm_num)
    have h2 : 1 / Λ ≤ δ := by
      have := B.δ_le
      rw [div_le_iff₀ δ0] at this
      rw [div_le_iff₀ h0]; linarith
    refine le_trans ?_ h2
    have h3 : Λ ^ 48 ≤ d.J ^ 3 := by
      calc Λ ^ 48 ≤ Λ ^ 120 := pow_le_pow_right₀ B.Λ1 (by norm_num)
        _ = (Λ ^ 40) ^ 3 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) B.J_le 3
    rw [hε, ← mul_div_assoc, div_le_div_iff₀ (by positivity) h0, one_mul]
    calc 512 * Λ ^ 38 * Λ ≤ Λ ^ 9 * Λ ^ 38 * Λ := by gcongr
      _ = Λ ^ 48 := by ring
      _ ≤ _ := h3
  have loc (s) (hs : s ∈ Icc 0 T) : ∃ w₀ ℓ, Loc Λ (d.new (γ s)) w₀ ℓ := by
    obtain ⟨c, h⟩ := hc s hs; exact B.new_loc (inc s hs) h
  have real (s) (hs : s ∈ Icc 0 T) : d.S (d.new (γ s)) = ((d.S (d.new (γ s))).re : ℂ) := by
    obtain ⟨c, h⟩ := hc s hs
    obtain ⟨x, hx⟩ := (B.new_core (inc s hs) h).2
    rw [hx, Complex.ofReal_re]
  have mot (s) (hs : s ∈ Icc 0 T) := B.new_motion (inc s hs) (hc s hs).choose_spec (zero s hs) (hγ s hs)
  set g : ℝ → ℝ := fun s => Real.exp ((d.S (d.new (γ s))).re / 2) with hg
  have g0 (s) : 0 < g s := Real.exp_pos _
  have g2 (s) (hs : s ∈ Icc 0 T) : g s ≤ 2 := by
    obtain ⟨w₀, ℓ, L⟩ := loc s hs
    have h1 := (B.S_le L).trans (B.small 9 2 0 (by norm_num) (by norm_num))
    have h2 := (Complex.re_le_norm _).trans h1
    rw [pow_zero, div_one] at h2
    have h3 : g s ^ 2 ≤ 2 ^ 2 := by
      rw [hg, ← Real.exp_natCast_mul]
      refine (Real.exp_le_exp.mpr (?_ : _ ≤ (1 : ℝ))).trans (by linarith [Real.exp_one_lt_three])
      push_cast; linarith
    exact le_of_sq_le_sq h3 two_pos.le
  have cg : ContinuousOn g (Icc 0 T) := fun s hs => by
    obtain ⟨w₀, ℓ, L⟩ := loc s hs
    have h1 : ContinuousAt (fun s => d.S (d.new (γ s))) s :=
      ContinuousAt.comp (g := d.S) (f := fun s => d.new (γ s)) (B.smooth_S L).continuousAt
        (mot s hs).continuousAt
    exact (Real.continuous_exp.continuousAt.comp
      ((Complex.continuous_re.continuousAt.comp h1).div_const 2)).continuousWithinAt
  obtain ⟨Θ, Θ0, dΘ, dΘ'⟩ := ThreeBody.TimeChange.exists_time hT cg fun s _ => g0 s
  have back (θ) (hθ : θ ∈ Icc 0 (Θ T)) : ∃ s ∈ Icc 0 T, Θ s = θ := by
    refine ⟨Θ.symm θ, ⟨?_, ?_⟩, Θ.apply_symm_apply θ⟩
    · rw [← Θ.symm_apply_apply 0, Θ0]; exact Θ.symm.monotone hθ.1
    · rw [← Θ.symm_apply_apply T]; exact Θ.symm.monotone hθ.2
  have ΘT : 0 ≤ Θ T := by rw [← Θ0]; exact Θ.monotone hT
  have ΘT2 : Θ T ≤ 2 * T := by
    have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Θ) (f' := g)
      (C := 2) (fun s hs => (dΘ s hs).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_of_nonneg (g0 s).le]; exact g2 s hs)
      (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
    rw [Θ0, sub_zero, sub_zero, Real.norm_of_nonneg ΘT, Real.norm_of_nonneg hT] at h
    exact h
  have ex := exhaustion (R := R) (ρ := ρ) (Q := Q) (M := M + 1) δ0
  have inN (s) (hs : s ∈ Icc 0 T) : d.new (γ s) ∈ core R ρ Q (M + 1) := by
    obtain ⟨c, h⟩ := hc s hs; exact (B.new_core (inc s hs) h).1
  have inU (z) (hz : z ∈ core R ρ Q (M + 1)) : z ∈ (region R ρ Q (M + 1) δ).U :=
    ex.subset _ (core_subset_layer δ0 hz)
  have nd (p q) : ‖p ((poisson d.σ).𝕁 q)‖ ≤ (8 + 6 * d.J)
      * (‖(poisson d.σ).𝕁 p‖ * ‖(poisson d.σ).𝕁 q‖) := by
    have := jay_nondeg (σ := d.J⁻¹) (by positivity) p q
    rwa [div_inv_eq_mul] at this
  have stable := mean_stable (region_symmetry d.σ R ρ Q (M + 1) δ) ex (by positivity) nd
    (B.obs (M + 1)) (ε := ε) (fun z hz => by
      have hz' := ex.subset 1 hz
      rw [B.d_obs hz']; exact B.field_le hz')
    ε0 small (γ := fun θ => d.new (γ (Θ.symm θ))) (T := Θ T)
    (fun θ hθ => by
      obtain ⟨s, hs, rfl⟩ := back θ hθ
      simp only [OrderIso.symm_apply_apply]
      exact core_subset_layer δ0 (inN s hs))
    (fun θ hθ => by
      obtain ⟨s, hs, rfl⟩ := back θ hθ
      have h1 := HasDerivAt.scomp (Θ s) (h := Θ.symm) (g₁ := fun s => d.new (γ s))
        (by rw [OrderIso.symm_apply_apply]; exact mot s hs) (dΘ' s hs)
      refine h1.congr_deriv ?_
      simp only [OrderIso.symm_apply_apply]
      rw [B.d_obs (inU _ (inN s hs))]
      have e1 : Complex.exp (d.S (d.new (γ s)) / 2) = ((g s : ℝ) : ℂ) := by
        rw [real s hs, hg]; push_cast; simp
      rw [e1, Complex.coe_smul, inv_smul_smul₀ (g0 s).ne']
      rfl) (Θ T) ⟨ΘT, le_rfl⟩
  have e0 : Θ.symm 0 = 0 := by rw [← Θ0, Θ.symm_apply_apply, Θ0]
  simp only [OrderIso.symm_apply_apply, e0] at stable
  refine stable.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ΘT2 ?_))
  positivity

end Data

open Data

/-- **Conservation of the energy of the pair to the next order**, as long as the motion is in the
good region. -/
theorem energy_step_cubic {m₀ m₁ m₂ : ℝ} {q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → Space}
    (H : Motion m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂) (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂)
    {d : Data} {b T ρ D R Q δ X Λ : ℝ} (B : d.Big R ρ Q δ Λ) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hμ : d.μ = m₀ * m₁ / (m₀ + m₁)) (hν : d.ν = m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂))
    (hk : d.k = m₀ * m₁) (hg₁ : d.g₁ = m₀ * m₂) (hg₂ : d.g₂ = m₁ * m₂)
    (hβ₁ : d.β₁ = m₁ / (m₀ + m₁)) (hβ₂ : d.β₂ = -(m₀ / (m₀ + m₁)))
    (en : ∀ t, energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = -d.η)
    (hρ : 2 * ρ = capρ m₀ m₁ m₂ b) (hD : D = capD m₀ m₁ m₂ b) (hX : X = 4 * (m₀ * m₁) / d.η)
    (hR : 0 ≤ R - 1) (hR2 : (R - 1) ^ 2 = 40 * d.μ * d.l ^ 2 * (m₀ * m₁))
    (hQ : 0 ≤ Q - 1) (hQ2 : (Q - 1) ^ 2 = 2 * d.ν * D)
    (good : ∀ t ∈ Icc 0 T, Good m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ d.η b d.J t)
    (neg : ∀ t ∈ Icc 0 T, innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t ≤ 0) :
    ∃ S : ℝ, 0 ≤ S ∧ m₀ * m₁ * (8 * Real.pi * d.μ * d.l ^ 2 * S) ≤ 2 * capG m₀ m₁ d.η
        + (2 * (d.η + D) + X * (4 * (m₂ * (m₀ + m₁)) / (2 * ρ) ^ 2)) * T ∧
      d.ck / (2 * d.η) * |innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ T - innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ 0|
      ≤ 60 * (8 + 6 * d.J) * (Λ ^ 38 / d.J ^ 3) ^ 2
        + 40 * (8 + 6 * d.J) * (Λ ^ 38 / d.J ^ 3) ^ 2
          * 2 ^ (-(δ / (256 * (Λ ^ 38 / d.J ^ 3)))) * (2 * S) + 2 * (Λ ^ 34 / d.J ^ 4) := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hl := d.hl
  have J0 := d.hJ
  have hJ := B.J1
  have hη := d.hη
  have μ0 := d.hμ
  have ν0 := d.hν
  have ρ0 := B.ρ0
  have J2 : 1 ≤ d.J ^ 2 := one_le_pow₀ hJ
  have k0 : 0 < m₀ * m₁ := by positivity
  obtain ⟨τ, γ, τ0, dτ, data⟩ := three_body_lift H h0 h1 h2 hl J0 hT (hμ ▸ d.unit) en
  rw [← hμ, ← hν, ← hk, ← hg₁, ← hg₂, ← hβ₁, ← hβ₂] at data
  rw [← hμ] at dτ
  have hpi := Real.pi_pos
  set c := 8 * Real.pi * d.μ * d.l ^ 2 with hc
  have c0 : 0 < c := by positivity
  set E := innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ with hE
  have sub (t) (ht : t ∈ Icc 0 T) : t ∈ Ioo (-1) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨M, hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    (fun t _ => (H.d_jr (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) t).continuousAt.continuousWithinAt)
  have inCore (t) (ht : t ∈ Icc 0 T) : γ (τ t) ∈ core (R - 1) (2 * ρ) (Q - 1) M := by
    obtain ⟨⟨u, U, e, o, -⟩, -⟩ := data t (sub t ht)
    refine ⟨?_, fun j => (jr m₀ m₁ q₀ q₁ q₂ t).ofLp j / d.J ^ 2,
      fun j => (d.ν • jr m₀ m₁ v₀ v₁ v₂ t).ofLp j / d.J⁻¹, ?_, ?_, ?_, ?_⟩
    · refine le_of_sq_le_sq ?_ hR
      rw [e, norm_fast_point, o, hR2, hk]
      have a1 := (good t ht).x_le
      have a2 := neg t ht
      have a3 : ‖jx q₀ q₁ t‖ * (E t + d.η) ≤ 4 * (m₀ * m₁) := by
        have : ‖jx q₀ q₁ t‖ * (E t + d.η) ≤ 4 * (m₀ * m₁) / d.η * d.η :=
          (mul_le_mul_of_nonneg_left (by linarith : E t + d.η ≤ d.η) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right a1 hη.le)
        rwa [div_mul_cancel₀ _ hη.ne'] at this
      have a4 : 0 < 8 * d.μ * d.l ^ 2 := by positivity
      nlinarith
    · have : len (fun j => (jr m₀ m₁ q₀ q₁ q₂ t).ofLp j / d.J ^ 2)
          = ‖jr m₀ m₁ q₀ q₁ q₂ t‖ / d.J ^ 2 := by
        have h3 := len_ofLp ((d.J ^ 2)⁻¹ • jr m₀ m₁ q₀ q₁ q₂ t)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div] at h3
        rw [← h3]; congr 1; funext j; simp [inv_mul_eq_div]
      rw [this, le_div_iff₀ (by positivity), hρ]; exact (good t ht).r_ge
    · refine le_trans ?_ (hM' t ht)
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ d.J ^ 2)]
      exact (div_le_self (norm_nonneg _) J2).trans (PiLp.norm_apply_le _ i)
    · refine (pi_norm_le_iff_of_nonneg hQ).mpr fun i => ?_
      rw [norm_div, norm_inv, Real.norm_of_nonneg J0.le, div_inv_eq_mul]
      have h3 := (good t ht).p_le
      rw [← hν, ← hD, ← hQ2] at h3
      have h4 : ‖d.ν • jr m₀ m₁ v₀ v₁ v₂ t‖ * d.J ≤ Q - 1 := by
        refine le_of_sq_le_sq ?_ hQ
        rw [norm_smul, Real.norm_of_nonneg ν0.le, mul_pow]
        rwa [le_div_iff₀ (by positivity)] at h3
      exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ i) J0.le).trans h4
    · rw [e, point_snd]
  have chg (t) (ht : t ∈ Icc 0 T) : ∃ c : ℝ, charge (γ (τ t)) = c := by
    obtain ⟨⟨u, U, e, -⟩, -⟩ := data t (sub t ht)
    exact ⟨_, by rw [e, charge_point hl.ne']⟩
  have back (s) (hs : s ∈ Icc 0 (τ T)) : ∃ t ∈ Icc 0 T, τ t = s := by
    refine ⟨τ.symm s, ⟨?_, ?_⟩, τ.apply_symm_apply s⟩
    · rw [← τ.symm_apply_apply 0, τ0]; exact τ.symm.monotone hs.1
    · rw [← τ.symm_apply_apply T]; exact τ.symm.monotone hs.2
  have τT : 0 ≤ τ T := by rw [← τ0]; exact τ.monotone hT
  have stable := B.mean_moves (γ := γ) τT
    (fun s hs => by obtain ⟨t, ht, rfl⟩ := back s hs; exact inCore t ht)
    (fun s hs => by obtain ⟨t, ht, rfl⟩ := back s hs; exact chg t ht)
    (fun s hs => by obtain ⟨t, ht, rfl⟩ := back s hs; exact (data t (sub t ht)).2.2)
    (fun s hs => by obtain ⟨t, ht, rfl⟩ := back s hs; exact (data t (sub t ht)).2.1)
  have value (t) (ht : t ∈ Icc 0 T) :
      |(((region_symmetry d.σ R ρ Q (M + 1) δ).mean (B.obs (M + 1))).1 (d.new (γ (τ t)))).re
        - (d.ck * (-(E t + d.η) / d.η) / 2 - d.ck)| ≤ Λ ^ 34 / d.J ^ 4 := by
    refine B.mean_value (inCore t ht) (chg t ht).choose_spec ?_
    obtain ⟨⟨u, U, e, -, hu⟩, -⟩ := data t (sub t ht)
    have e1 := H.energy_jacobi h0 h1 h2 t
    rw [en, ← hν] at e1
    have e2 : (d.ν • jr m₀ m₁ v₀ v₁ v₂ t).ofLp ⬝ᵥ (d.ν • jr m₀ m₁ v₀ v₁ v₂ t).ofLp / (2 * d.ν)
        + realV d.g₁ d.β₁ d.g₂ d.β₂ (jr m₀ m₁ q₀ q₁ q₂ t) (jx q₀ q₁ t) = -(E t + d.η) := by
      rw [hg₁, hg₂, hβ₁, hβ₂, realV, side₀ hm.ne', side₁ hm.ne', dot_ofLp, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      have : d.ν ^ 2 * ‖jr m₀ m₁ v₀ v₁ v₂ t‖ ^ 2 / (2 * d.ν) = d.ν * ‖jr m₀ m₁ v₀ v₁ v₂ t‖ ^ 2 / 2 := by
        field_simp
      rw [this]; linarith
    rw [e, d.G_point u U (jx q₀ q₁ t) (jr m₀ m₁ q₀ q₁ q₂ t) _ hu, e2]
  refine ⟨τ T, τT, ?_, ?_⟩
  · have := H.clock h0 h1 h2 hη hb hJ hT good (S := fun t => c * τ t) (by rw [τ0, mul_zero])
      (fun t ht => by
        have ht' := sub t ht
        have hx0 : ‖jx q₀ q₁ t‖ ≠ 0 := norm_ne_zero_iff.mpr (H.ne₀₁ t)
        refine ((dτ t ⟨ht'.1.le, ht'.2.le⟩).const_mul c).congr_deriv ?_
        field_simp)
    rw [← hρ, ← hD, ← hX] at this
    exact this
  · have vT := value T ⟨hT, le_rfl⟩
    have v0 := value 0 ⟨le_rfl, hT⟩
    rw [τ0] at v0
    have ck0 : 0 < d.ck := by rw [ck, hk]; positivity
    have f1 : d.ck / (2 * d.η) * (E T - E 0) = -((d.ck * (-(E T + d.η) / d.η) / 2 - d.ck)
        - (d.ck * (-(E 0 + d.η) / d.η) / 2 - d.ck)) := by field_simp; ring
    have f2 : d.ck / (2 * d.η) * |E T - E 0| = |d.ck / (2 * d.η) * (E T - E 0)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < d.ck / (2 * d.η))]
    have g1 := abs_le.mp vT
    have g2 := abs_le.mp v0
    have g3 := abs_le.mp stable
    rw [f2, f1, abs_le]
    constructor <;> linarith only [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]

end ThreeBody.KS

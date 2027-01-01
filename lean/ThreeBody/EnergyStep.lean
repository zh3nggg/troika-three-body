import ThreeBody.RealPotential
import ThreeBody.KSMean
import ThreeBody.CircleSecond

/-!
# The energy of the pair as long as the motion stays in the good region
-/

open Set Matrix

namespace ThreeBody.KS

open FastPhase Hill

/-- Regularised lift of the three-body motion on `[-1, t + 1]`. -/
theorem three_body_lift {m₀ m₁ m₂ : ℝ} {q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → Space}
    (H : Motion m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂) (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂)
    {η l J T : ℝ} (hl : 0 < l) (hJ : 0 < J) (hT : 0 ≤ T)
    (unit : 8 * (m₀ * m₁ / (m₀ + m₁)) * η * l ^ 4 = 1)
    (en : ∀ t, energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = -η) :
    ∃ (τ : ℝ ≃o ℝ) (γ : ℝ → Phase), τ 0 = 0 ∧
      (∀ t ∈ Icc (-1) (T + 1), HasDerivAt τ
        (1 / (8 * Real.pi * (m₀ * m₁ / (m₀ + m₁)) * l ^ 2 * ‖jx q₀ q₁ t‖)) t) ∧
      ∀ t ∈ Ioo (-1) (T + 1), (∃ u U : Fin 4 → ℝ, γ (τ t) = point l (J ^ 2) J⁻¹ u U
          (jr m₀ m₁ q₀ q₁ q₂ t).ofLp
          ((m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂)) • jr m₀ m₁ v₀ v₁ v₂ t).ofLp ∧
          u ⬝ᵥ u / l ^ 2 + l ^ 2 * (U ⬝ᵥ U) = 8 * (m₀ * m₁ / (m₀ + m₁)) * l ^ 2
            * (m₀ * m₁ + ‖jx q₀ q₁ t‖ * (innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t + η)) ∧
          ks u = (jx q₀ q₁ t).ofLp) ∧
        HasDerivAt γ ((poisson (J⁻¹ : ℝ)).𝕁 (fderiv ℂ oscillator (γ (τ t))
          + fderiv ℂ (pert l (J ^ 2) J⁻¹ (m₀ * m₁ / (m₀ + m₁)) (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂))
            (m₀ * m₁) (newtonV (m₀ * m₂) (m₁ / (m₀ + m₁)) (m₁ * m₂) (-(m₀ / (m₀ + m₁)))))
              (γ (τ t)))) (τ t) ∧
        oscillator (γ (τ t)) + pert l (J ^ 2) J⁻¹ (m₀ * m₁ / (m₀ + m₁))
          (m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂)) (m₀ * m₁)
          (newtonV (m₀ * m₂) (m₁ / (m₀ + m₁)) (m₁ * m₂) (-(m₀ / (m₀ + m₁)))) (γ (τ t)) = 0 := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  set μ := m₀ * m₁ / (m₀ + m₁) with hμ
  set ν := m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂) with hν
  have μ0 : 0 < μ := by positivity
  have ν0 : 0 < ν := by positivity
  set β₁ := m₁ / (m₀ + m₁) with hβ₁
  set β₂ := -(m₀ / (m₀ + m₁)) with hβ₂
  have s0 (t) := side₀ (q₀ := q₀) (q₁ := q₁) (q₂ := q₂) hm.ne' t
  have s1 (t) := side₁ (q₀ := q₀) (q₁ := q₁) (q₂ := q₂) hm.ne' t
  have nz0 (t) : jr m₀ m₁ q₀ q₁ q₂ t + β₁ • jx q₀ q₁ t ≠ 0 := by rw [s0]; exact H.ne₀₂ t
  have nz1 (t) : jr m₀ m₁ q₀ q₁ q₂ t + β₂ • jx q₀ q₁ t ≠ 0 := by rw [s1]; exact H.ne₁₂ t
  have dV (t : ℝ) := hasFDerivAt_newtonV (g₁ := m₀ * m₂) (g₂ := m₁ * m₂)
    (side_pos β₁ (nz0 t)) (side_pos β₂ (nz1 t))
  choose V' hV eV using dV
  have sm (c : ℝ) (w : Space) : (c • w).ofLp = c • w.ofLp := rfl
  have pp (t) : ((μ • jx v₀ v₁ t).ofLp ⬝ᵥ (μ • jx v₀ v₁ t).ofLp) / (2 * μ)
      = μ * ‖jx v₀ v₁ t‖ ^ 2 / 2 := by
    rw [dot_ofLp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field_simp
  have PP (t) : ((ν • jr m₀ m₁ v₀ v₁ v₂ t).ofLp ⬝ᵥ (ν • jr m₀ m₁ v₀ v₁ v₂ t).ofLp) / (2 * ν)
      = ν * ‖jr m₀ m₁ v₀ v₁ v₂ t‖ ^ 2 / 2 := by
    rw [dot_ofLp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field_simp
  have inn (t) : innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t
      = μ * ‖jx v₀ v₁ t‖ ^ 2 / 2 - m₀ * m₁ / ‖jx q₀ q₁ t‖ := rfl
  obtain ⟨τ, γ, τ0, dτ, data, motion⟩ := exists_hamiltonian_motion (a := -1) (b := T + 1)
    (V := newtonV (m₀ * m₂) β₁ (m₁ * m₂) β₂) (V' := V')
    (x := fun t => (jx q₀ q₁ t).ofLp) (p := fun t => (μ • jx v₀ v₁ t).ofLp)
    (r := fun t => (jr m₀ m₁ q₀ q₁ q₂ t).ofLp) (P := fun t => (ν • jr m₀ m₁ v₀ v₁ v₂ t).ofLp)
    (gx := fun t => (forceX m₀ m₁ m₂ q₀ q₁ q₂ t).ofLp)
    (gr := fun t => (forceR m₀ m₁ m₂ q₀ q₁ q₂ t).ofLp)
    (v := fun t => realV (m₀ * m₂) β₁ (m₁ * m₂) β₂ (jr m₀ m₁ q₀ q₁ q₂ t) (jx q₀ q₁ t))
    (k := m₀ * m₁) (A := J ^ 2) (B := J⁻¹) (ν := ν) μ0 hl (by positivity) (by positivity) unit (by linarith)
    (fun t _ => by
      have h := hasDerivAt_ofLp (H.d_jx t)
      rw [sm, inv_smul_smul₀ μ0.ne']; exact h.hasDerivWithinAt)
    (fun t _ => by
      have h := hasDerivAt_ofLp (H.d_jp hm.ne' t)
      rw [len_ofLp]; exact h.hasDerivWithinAt)
    (fun t _ => by
      have h := hasDerivAt_ofLp (H.d_jr t)
      rw [sm, inv_smul_smul₀ ν0.ne']; exact h.hasDerivWithinAt)
    (fun t _ => (hasDerivAt_ofLp (H.d_jP hm.ne' hM.ne' t)).hasDerivWithinAt)
    (fun t _ => by
      intro h
      refine H.ne₀₁ t (?_ : jx q₀ q₁ t = 0)
      rw [← norm_eq_zero, ← len_ofLp, h]; simp [len])
    (fun t _ => hV t)
    (fun t _ w => by
      rw [eV, gradX_real, gradR_real, s0, s1]; rfl)
    (fun t _ => newtonV_real _ _ _ _ _ _)
    (fun t _ => by
      rw [pp, PP, len_ofLp, realV, s0, s1]
      have e1 := H.energy_jacobi h0 h1 h2 t
      rw [en, inn] at e1
      linarith)
  have eσ : 1 / (J ^ 2 * J⁻¹ : ℝ) = J⁻¹ := by field_simp
  rw [eσ] at motion
  refine ⟨τ, γ, τ0, fun t ht => by simpa only [len_ofLp] using dτ t ht, fun t ht => ⟨?_, motion t ht, (data t ⟨ht.1.le, ht.2.le⟩).2.2⟩⟩
  obtain ⟨⟨u, hu, e⟩, o, -⟩ := data t ⟨ht.1.le, ht.2.le⟩
  refine ⟨u, _, e, ?_, hu⟩
  rw [e, oscillator_point, Complex.ofReal_inj, pp, len_ofLp] at o
  have hx0 : ‖jx q₀ q₁ t‖ ≠ 0 := norm_ne_zero_iff.mpr (H.ne₀₁ t)
  have o2 := mul_left_cancel₀ Real.pi_ne_zero (o.trans (show _ = Real.pi * (8 * μ * l ^ 2
    * (‖jx q₀ q₁ t‖ * (μ * ‖jx v₀ v₁ t‖ ^ 2 / 2 + η))) by ring))
  rw [o2, inn]
  field_simp
  ring

/-- The bound of the previous theorems, in a form convenient for the region. -/
lemma sup_le_len (v : Space) : ‖v.ofLp‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => PiLp.norm_apply_le v i

/-- **Conservation of the energy of the pair, as long as the motion is in the good region.** -/
theorem energy_step {m₀ m₁ m₂ : ℝ} {q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → Space}
    (H : Motion m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂) (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂)
    {η b l J T μ ν ρ D R Q δ X Cb ε : ℝ} (hη : 0 < η) (hb : 0 ≤ b) (hl : 0 < l) (hJ : 1 ≤ J)
    (hT : 0 ≤ T) (hμ : μ = m₀ * m₁ / (m₀ + m₁)) (hν : ν = m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂))
    (unit : 8 * μ * η * l ^ 4 = 1) (en : ∀ t, energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = -η)
    (hρ : ρ = capρ m₀ m₁ m₂ b) (hD : D = capD m₀ m₁ m₂ b) (hX : X = 4 * (m₀ * m₁) / η)
    (hR : 0 ≤ R) (hR2 : R ^ 2 = 40 * μ * l ^ 2 * (m₀ * m₁)) (hQ : 0 ≤ Q) (hQ2 : Q ^ 2 = 2 * ν * D)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (far : J ^ 2 * (2 * δ) + 4 * (l * (R + 2)) ^ 2 ≤ J ^ 2 * ρ / 16)
    (far2 : 2 * (X + l ^ 2 * R ^ 2) ≤ J ^ 2 * ρ)
    (hCb : Cb = bound l μ ν (m₀ * m₂) (m₁ * m₂) R ρ Q) (hε : ε = Cb / J ^ 2) (ε0 : 0 < ε)
    (small : 512 * ε ≤ δ)
    (good : ∀ t ∈ Icc 0 T, Good m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ η b J t)
    (neg : ∀ t ∈ Icc 0 T, innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t ≤ 0) :
    ∃ S : ℝ, 0 ≤ S ∧ m₀ * m₁ * (8 * Real.pi * μ * l ^ 2 * S) ≤ 2 * capG m₀ m₁ η
        + (2 * (η + D) + X * (4 * (m₂ * (m₀ + m₁)) / ρ ^ 2)) * T ∧
      8 * Real.pi * μ * l ^ 2 * (4 * μ * l ^ 4 * (m₀ * m₁)
        * |innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ T - innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ 0|)
      ≤ 60 * (8 + 6 * J) * ε ^ 2 + 40 * (8 + 6 * J) * ε ^ 2 * 2 ^ (-(δ / (256 * ε))) * S
        + 8 * Real.pi * μ * l ^ 2 * (2 * (l ^ 2 * R ^ 2 * ((m₀ * m₂ + m₁ * m₂)
            * (8 * (X + l ^ 2 * R ^ 2) / (J ^ 2 * ρ) ^ 2)))
          + 2 * (4 * μ * l ^ 4 * (X * (D / J ^ 2) ^ 2))) := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have ν0 : 0 < ν := by rw [hν]; positivity
  have ρ0 : 0 < ρ := by rw [hρ]; exact capρ_pos h0 h1 h2 hb
  have D0 : 0 ≤ D := by rw [hD, capD, ← hρ]; positivity
  have X0 : 0 < X := by rw [hX]; positivity
  have J0 : 0 < J := by linarith
  have J2 : 1 ≤ J ^ 2 := one_le_pow₀ hJ
  set k := m₀ * m₁ with hk
  have k0 : 0 < k := by positivity
  have b1 : |m₁ / (m₀ + m₁)| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact (div_le_one hm).mpr (by linarith)
  have b2 : |-(m₀ / (m₀ + m₁))| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]; exact (div_le_one hm).mpr (by linarith)
  obtain ⟨τ, γ, τ0, dτ, data⟩ := three_body_lift H h0 h1 h2 hl J0 hT (hμ ▸ unit) en
  rw [← hμ, ← hν] at data
  rw [← hμ] at dτ
  set c := 8 * Real.pi * μ * l ^ 2 with hc
  have c0 : 0 < c := by positivity
  set E := innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ with hE
  have sub (t) (ht : t ∈ Icc 0 T) : t ∈ Ioo (-1) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- a bound for the distance on the compact time interval
  obtain ⟨M, hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    (fun t _ => (H.d_jr (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) t).continuousAt.continuousWithinAt)
  set V := newtonV (m₀ * m₂) (m₁ / (m₀ + m₁)) (m₁ * m₂) (-(m₀ / (m₀ + m₁))) with hV
  set pr := pert l (J ^ 2) J⁻¹ μ ν k V with hpr
  -- the motion is in the core
  have inCore (t) (ht : t ∈ Icc 0 T) : γ (τ t) ∈ core R ρ Q M := by
    obtain ⟨⟨u, U, e, o, -⟩, -⟩ := data t (sub t ht)
    refine ⟨?_, fun j => (jr m₀ m₁ q₀ q₁ q₂ t).ofLp j / J ^ 2,
      fun j => (ν • jr m₀ m₁ v₀ v₁ v₂ t).ofLp j / J⁻¹, ?_, ?_, ?_, ?_⟩
    · refine le_of_sq_le_sq ?_ hR
      rw [e, norm_fast_point, o, hR2]
      have a1 := (good t ht).x_le
      have a2 := neg t ht
      have a3 : ‖jx q₀ q₁ t‖ * (E t + η) ≤ 4 * k := by
        have : ‖jx q₀ q₁ t‖ * (E t + η) ≤ 4 * k / η * η :=
          (mul_le_mul_of_nonneg_left (by linarith : E t + η ≤ η) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right a1 hη.le)
        rwa [div_mul_cancel₀ _ hη.ne'] at this
      have a4 : 0 < 8 * μ * l ^ 2 := by positivity
      nlinarith
    · have : len (fun j => (jr m₀ m₁ q₀ q₁ q₂ t).ofLp j / J ^ 2)
          = ‖jr m₀ m₁ q₀ q₁ q₂ t‖ / J ^ 2 := by
        have h3 := len_ofLp ((J ^ 2)⁻¹ • jr m₀ m₁ q₀ q₁ q₂ t)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div] at h3
        rw [← h3]; congr 1; funext j; simp [inv_mul_eq_div]
      rw [this, le_div_iff₀ (by positivity), hρ]; exact (good t ht).r_ge
    · refine le_trans ?_ (hM' t ht)
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ J ^ 2)]
      exact (div_le_self (norm_nonneg _) J2).trans (PiLp.norm_apply_le _ i)
    · refine (pi_norm_le_iff_of_nonneg hQ).mpr fun i => ?_
      rw [norm_div, norm_inv, Real.norm_of_nonneg J0.le, div_inv_eq_mul]
      have h3 := (good t ht).p_le
      rw [← hν, ← hD, ← hQ2] at h3
      have h4 : ‖ν • jr m₀ m₁ v₀ v₁ v₂ t‖ * J ≤ Q := by
        refine le_of_sq_le_sq ?_ hQ
        rw [norm_smul, Real.norm_of_nonneg ν0.le, mul_pow]
        rwa [le_div_iff₀ (by positivity)] at h3
      exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ i) J0.le).trans h4
    · rw [e, point_snd]
  -- the perturbation as an observable
  have smooth := contDiffOn_pert (l := l) (μ := μ) (ν := ν) (k := k) (g₁ := m₀ * m₂)
    (g₂ := m₁ * m₂) (Q := Q) (M := M) hl b1 b2 J0 ρ0 hδ hδ1 hR far
  classical
  let Xo : Obs (region R ρ Q M δ) (poisson (J⁻¹ : ℝ)) :=
    ⟨fun z => if z ∈ (region R ρ Q M δ).U then pr z else 0,
      smooth.congr fun z hz => ite_eq_left hz, fun z hz => ite_eq_right hz,
      fun z => congrArg (fun z => if z ∈ (region R ρ Q M δ).U then pr z else 0) (add_zero z)⟩
  have Xval (z) (hz : z ∈ (region R ρ Q M δ).U) : Xo.1 z = pr z := ite_eq_left hz
  have Xder (z) (hz : z ∈ (region R ρ Q M δ).U) : fderiv ℂ Xo.1 z = fderiv ℂ pr z :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
      ((region R ρ Q M δ).isOpen.mem_nhds hz) fun y hy => Xval y hy)
  have ex := exhaustion (R := R) (ρ := ρ) (Q := Q) (M := M) hδ
  have inU (z) (hz : z ∈ core R ρ Q M) : z ∈ (region R ρ Q M δ).U :=
    ex.subset _ (core_subset_layer hδ hz)
  have small' : ∀ z ∈ layer R ρ Q M δ 1,
      ‖(poisson (J⁻¹ : ℝ)).𝕁 (fderiv ℂ Xo.1 z)‖ ≤ ε := fun z hz => by
    have hz' := ex.subset 1 hz
    rw [Xder z hz', hε, hCb]
    exact norm_pert_le hl μ0 ν0 (by positivity) (by positivity) b1 b2 hJ ρ0 hδ hδ1 hR hQ far hz'
  have nd (p q) : ‖p ((poisson (J⁻¹ : ℝ)).𝕁 q)‖ ≤ (8 + 6 * J)
      * (‖(poisson (J⁻¹ : ℝ)).𝕁 p‖ * ‖(poisson (J⁻¹ : ℝ)).𝕁 q‖) := by
    have := jay_nondeg (σ := J⁻¹) (by positivity) p q
    rwa [div_inv_eq_mul] at this
  -- times
  have back (s) (hs : s ∈ Icc 0 (τ T)) : ∃ t ∈ Icc 0 T, τ t = s := by
    refine ⟨τ.symm s, ⟨?_, ?_⟩, τ.apply_symm_apply s⟩
    · rw [← τ.symm_apply_apply 0, τ0]; exact τ.symm.monotone hs.1
    · rw [← τ.symm_apply_apply T]; exact τ.symm.monotone hs.2
  have τT : 0 ≤ τ T := by rw [← τ0]; exact τ.monotone hT
  have stable := mean_stable (region_symmetry (J⁻¹ : ℝ) R ρ Q M δ) ex (by positivity) nd Xo small'
    ε0 small (γ := γ) (T := τ T)
    (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := back s hs
      exact core_subset_layer hδ (inCore t ht))
    (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := back s hs
      rw [Xder _ (inU _ (inCore t ht))]
      exact (data t (sub t ht)).2.1) (τ T) ⟨τT, le_rfl⟩
  -- the value of the mean
  set e := (m₀ * m₂ + m₁ * m₂) * (8 * (X + l ^ 2 * R ^ 2) / (J ^ 2 * ρ) ^ 2) with he
  have value (t) (ht : t ∈ Icc 0 T) :
      |(((region_symmetry (J⁻¹ : ℝ) R ρ Q M δ).mean Xo).1 (γ (τ t))).re
        - c * (-(E t + η) * (4 * μ * l ^ 4 * (k + ‖jx q₀ q₁ t‖ * (E t + η))) - k)|
      ≤ c * (l ^ 2 * R ^ 2 * e) := by
    obtain ⟨⟨u, U, ez, o, -⟩, -⟩ := data t (sub t ht)
    have hcore := inCore t ht
    rw [ez] at hcore ⊢
    have g := good t ht
    have rge : J ^ 2 * ρ ≤ ‖jr m₀ m₁ q₀ q₁ q₂ t‖ := by rw [hρ, mul_comm]; exact g.r_ge
    have rpos : 0 < ‖jr m₀ m₁ q₀ q₁ q₂ t‖ := lt_of_lt_of_le (by positivity) rge
    have xle : ‖jx q₀ q₁ t‖ ≤ X := hX ▸ g.x_le
    have lR : 0 ≤ l ^ 2 * R ^ 2 := by positivity
    have mp := mean_point (l := l) (A := J ^ 2) (B := J⁻¹) (μ := μ) (ν := ν) (k := k) (δ := δ)
      (e := e) hl (by positivity) (by positivity) μ0 hδ (X := Xo) (V := V) Xval hcore
      (W := fun x => realV (m₀ * m₂) (m₁ / (m₀ + m₁)) (m₁ * m₂) (-(m₀ / (m₀ + m₁)))
        (jr m₀ m₁ q₀ q₁ q₂ t) (WithLp.toLp 2 x))
      (v := realV (m₀ * m₂) (m₁ / (m₀ + m₁)) (m₁ * m₂) (-(m₀ / (m₀ + m₁)))
        (jr m₀ m₁ q₀ q₁ q₂ t) (jx q₀ q₁ t))
      (fun x => newtonV_real _ _ _ _ (WithLp.toLp 2 x) _)
      (fun x hx => by
        have hx' : ‖(WithLp.toLp 2 x : Space)‖ ≤ X + l ^ 2 * R ^ 2 := by
          rw [← len_eq_norm]; linarith
        refine (realV_close (by positivity) (by positivity) b1 b2 rpos hx'
          (xle.trans (by linarith)) (far2.trans rge)).trans ?_
        rw [he]; gcongr)
    have e1 := H.energy_jacobi h0 h1 h2 t
    rw [en, ← hν] at e1
    have e2 : (ν • jr m₀ m₁ v₀ v₁ v₂ t).ofLp ⬝ᵥ (ν • jr m₀ m₁ v₀ v₁ v₂ t).ofLp / (2 * ν)
        + realV (m₀ * m₂) (m₁ / (m₀ + m₁)) (m₁ * m₂) (-(m₀ / (m₀ + m₁)))
          (jr m₀ m₁ q₀ q₁ q₂ t) (jx q₀ q₁ t) = -(E t + η) := by
      rw [realV, side₀ hm.ne', side₁ hm.ne', dot_ofLp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have : ν ^ 2 * ‖jr m₀ m₁ v₀ v₁ v₂ t‖ ^ 2 / (2 * ν) = ν * ‖jr m₀ m₁ v₀ v₁ v₂ t‖ ^ 2 / 2 := by
        field_simp
      rw [this]; linarith
    have e3 : (u ⬝ᵥ u + l ^ 4 * (U ⬝ᵥ U)) / 2
        = 4 * μ * l ^ 4 * (k + ‖jx q₀ q₁ t‖ * (E t + η)) := by
      have : u ⬝ᵥ u + l ^ 4 * (U ⬝ᵥ U) = l ^ 2 * (u ⬝ᵥ u / l ^ 2 + l ^ 2 * (U ⬝ᵥ U)) := by
        field_simp
      rw [this, o]; ring
    rw [e2, e3] at mp
    exact mp
  refine ⟨τ T, τT, ?_, ?_⟩
  · have := H.clock h0 h1 h2 hη hb hJ hT good (S := fun t => c * τ t) (by rw [τ0, mul_zero])
      (fun t ht => by
        have ht' := sub t ht
        have hx0 : ‖jx q₀ q₁ t‖ ≠ 0 := norm_ne_zero_iff.mpr (H.ne₀₁ t)
        refine ((dτ t ⟨ht'.1.le, ht'.2.le⟩).const_mul c).congr_deriv ?_
        field_simp)
    rw [← hρ, ← hD, ← hX] at this
    exact this
  · have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    have vT := value T hTT
    have v0 := value 0 h0T
    rw [τ0] at v0
    have sq (t) (ht : t ∈ Icc 0 T) : 0 ≤ ‖jx q₀ q₁ t‖ * (E t + η) ^ 2 ∧
        ‖jx q₀ q₁ t‖ * (E t + η) ^ 2 ≤ X * (D / J ^ 2) ^ 2 := by
      have g := good t ht
      have a := g.outer
      rw [← hD] at a
      have a2 : (E t + η) ^ 2 ≤ (D / J ^ 2) ^ 2 := by
        rw [← sq_abs (E t + η)]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
      exact ⟨by positivity, mul_le_mul (hX ▸ g.x_le) a2 (sq_nonneg _) X0.le⟩
    have sT := sq T hTT
    have s0 := sq 0 h0T
    set mT := (((region_symmetry (J⁻¹ : ℝ) R ρ Q M δ).mean Xo).1 (γ (τ T))).re
    set m0' := (((region_symmetry (J⁻¹ : ℝ) R ρ Q M δ).mean Xo).1 (γ 0)).re
    set lam := 4 * μ * l ^ 4 with hlam
    have lam0 : 0 < lam := by positivity
    have f1 : c * (lam * k * (E T - E 0)) = -(mT - c * (-(E T + η) * (lam * (k + ‖jx q₀ q₁ T‖
          * (E T + η))) - k)) * (-1) - (mT - m0') - (m0' - c * (-(E 0 + η) * (lam
          * (k + ‖jx q₀ q₁ 0‖ * (E 0 + η))) - k))
        - c * (lam * (‖jx q₀ q₁ T‖ * (E T + η) ^ 2 - ‖jx q₀ q₁ 0‖ * (E 0 + η) ^ 2)) := by ring
    have f2 : |‖jx q₀ q₁ T‖ * (E T + η) ^ 2 - ‖jx q₀ q₁ 0‖ * (E 0 + η) ^ 2|
        ≤ X * (D / J ^ 2) ^ 2 := by
      rw [abs_le]; constructor <;> linarith [sT.1, sT.2, s0.1, s0.2]
    have f3 : |c * (lam * (‖jx q₀ q₁ T‖ * (E T + η) ^ 2 - ‖jx q₀ q₁ 0‖ * (E 0 + η) ^ 2))|
        ≤ c * (lam * (X * (D / J ^ 2) ^ 2)) := by
      rw [abs_mul c, abs_mul lam, abs_of_pos c0, abs_of_pos lam0]; gcongr
    have f4 : c * (lam * k * |E T - E 0|) = |c * (lam * k * (E T - E 0))| := by
      rw [abs_mul c, abs_mul (lam * k), abs_of_pos c0, abs_of_pos (mul_pos lam0 k0)]
    have f5 : 0 ≤ c * (lam * (X * (D / J ^ 2) ^ 2)) := by positivity
    rw [f4]
    have g1 := abs_le.mp vT
    have g2 := abs_le.mp v0
    have g3 := abs_le.mp stable
    have g4 := abs_le.mp f3
    rw [abs_le, f1]
    constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2]

end ThreeBody.KS

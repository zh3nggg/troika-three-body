import ThreeBody.FrameField
import ThreeBody.KSMean

/-!
# Real motions in the new frame
-/

open Set Matrix

open scoped ContDiff

namespace ThreeBody.KS.Data

variable {d : Data} {R ρ Q δ Λ M c : ℝ} (B : d.Big R ρ Q δ Λ)

lemma charge_new (z : Phase) : charge (d.new z) = charge z := by rw [new, charge_squeeze, charge_squeeze]

/-- The first of the two maps which make up `new`. -/
noncomputable def mid (d : Data) (z : Phase) : Phase :=
  squeeze true d.σ (fun p => -d.aP p) (fun p j => -d.gP p j) z

lemma new_eq (z : Phase) : d.new z = squeeze false d.σ (fun p => -d.aR p) (fun p j => -d.gR p j)
    (d.mid z) := rfl

lemma step₁_new (z : Phase) : d.step₁ (d.new z) = d.mid z := by
  have h := squeeze_squeeze false d.σ (fun p => -d.aR p) (fun p j => -d.gR p j) (d.mid z)
  simp only [neg_neg] at h
  exact h

lemma mid_def (d : Data) :
    d.mid = squeeze true d.σ (fun p => -d.aP p) (fun p j => -d.gP p j) := rfl
lemma new_def (d : Data) :
    d.new = squeeze false d.σ (fun p => -d.aR p) (fun p j => -d.gR p j) ∘ d.mid := rfl

lemma cP_mid (j : Fin 3) (z : Phase) : cP j (d.mid z) = cP j z := cp_squeeze true _ _ _ _ _
lemma cr_mid (j : Fin 3) (z : Phase) :
    cr j (d.mid z) = cr j z + d.σ * (charge z * d.gP (fun j => cP j z) j) := by
  have h : cr j (d.mid z) = cr j z - sg true d.σ * (charge z * -d.gP (fun j => cP j z) j) :=
    cq_squeeze true _ _ _ _ _
  rw [h, sg, ite_eq_left rfl]; ring
lemma cr_new (j : Fin 3) (z : Phase) : cr j (d.new z) = cr j (d.mid z) := cp_squeeze false _ _ _ _ _
lemma cP_new (j : Fin 3) (z : Phase) :
    cP j (d.new z) = cP j z - d.σ * (charge z * d.gR (fun j => cr j (d.mid z)) j) := by
  have h : cP j (d.new z) = cP j (d.mid z)
      - sg false d.σ * (charge (d.mid z) * -d.gR (fun j => cr j (d.mid z)) j) :=
    cq_squeeze false _ _ _ _ _
  rw [h, cP_mid, mid, charge_squeeze, sg, ite_eq_right Bool.false_ne_true]; ring

lemma S_new (z : Phase) : d.S (d.new z) = 4 * (d.aP (fun j => cP j z) + d.aR fun j => cr j (d.mid z)) := by
  rw [S, step₁_new]; simp only [cP_mid, cr_new]

lemma cu_new (i : Fin 4) (z : Phase) : cu i (d.new z) = Complex.exp (d.S (d.new z) / 4) * cu i z := by
  have h := d.cu_old i (d.new z)
  rw [old_new] at h
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero, one_mul]

lemma cU_new (i : Fin 4) (z : Phase) :
    cU i (d.new z) = Complex.exp (-d.S (d.new z) / 4) * cU i z := by
  have h := d.cU_old i (d.new z)
  rw [old_new] at h
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero, one_mul]

lemma aP_real (P : Fin 3 → ℝ) : d.aP (fun j => (P j : ℂ))
    = ((P ⬝ᵥ P / (8 * d.ν * d.η * d.J ^ 2) : ℝ) : ℂ) := by
  rw [aP, dot3, dot3]; push_cast; rfl
lemma gP_real (P : Fin 3 → ℝ) (j : Fin 3) : d.gP (fun j => (P j : ℂ)) j
    = ((P j / (4 * d.ν * d.η * d.J ^ 2) : ℝ) : ℂ) := by rw [gP]; push_cast; rfl
lemma aR_real (r : Fin 3 → ℝ) : d.aR (fun j => (r j : ℂ))
    = ((-((d.g₁ + d.g₂) / (4 * d.η * d.J ^ 2)) * (1 / √(r ⬝ᵥ r)) : ℝ) : ℂ) := by
  rw [aR, inv_real]; push_cast; rfl
lemma gR_real (r : Fin 3 → ℝ) (j : Fin 3) : d.gR (fun j => (r j : ℂ)) j
    = (((d.g₁ + d.g₂) / (4 * d.η * d.J ^ 2) * ((1 / √(r ⬝ᵥ r)) ^ 3 * r j) : ℝ) : ℂ) := by
  rw [gR, inv_real]; push_cast; rfl

include B

lemma Big.core_mono : core (R - 1) (2 * ρ) (Q - 1) M ⊆ core R ρ Q (M + 1) := by
  rintro z ⟨a, r, P, h1, h2, h3, h4⟩
  exact ⟨by linarith, r, P, by linarith [B.ρ0], by linarith, by linarith, h4⟩

/-- **Real points of the core in the new frame.** -/
theorem Big.new_core {z : Phase} (hz : z ∈ core (R - 1) (2 * ρ) (Q - 1) M) (hc : charge z = c) :
    d.new z ∈ core R ρ Q (M + 1) ∧ ∃ s : ℝ, d.S (d.new z) = s := by
  have h0 := B.Λ0
  have hJ := d.hJ
  have zz (z : Phase) : ‖z - z‖ ≤ 3 * δ := by rw [sub_self, norm_zero]; linarith [B.δ0]
  obtain ⟨w₁, ℓ₁, L₁⟩ := B.loc (B.core_mono hz) (zz z)
  obtain ⟨a, r, P, hr, hM, hP, hsl⟩ := hz
  have eP (j) : cP j z = P j := by rw [cP_apply, hsl]
  have er (j) : cr j z = r j := by rw [cr_apply, hsl]
  have ePf : (fun j => cP j z) = fun j => (P j : ℂ) := funext eP
  have hP2 (j) : ‖cP j z‖ ≤ Λ ^ 2 := (L₁.P j).trans (le_self_pow₀ B.Λ1 (by norm_num))
  -- the new position
  set r' : Fin 3 → ℝ := fun j => r j + d.J⁻¹ * (c * (P j / (4 * d.ν * d.η * d.J ^ 2))) with hr'
  have er' (j) : cr j (d.mid z) = r' j := by
    rw [cr_mid, er, hc, ePf, gP_real, σ, hr']; push_cast; ring
  have shift : ‖r' - r‖ ≤ 1 / Λ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have e : ((r' - r) j : ℂ) = d.σ * (charge z * d.gP (fun j => cP j z) j) := by
      rw [Pi.sub_apply, Complex.ofReal_sub, ← er', cr_mid, er]; ring
    rw [← Complex.norm_real, e, norm_mul, norm_mul, B.norm_σ]
    calc _ ≤ 1 / d.J * (Λ ^ 4 * (Λ ^ 4 / d.J ^ 2)) := by
          gcongr
          · exact B.charge_le L₁
          · exact B.gP_le hP2 j
      _ = Λ ^ 8 / d.J ^ 3 := by field_simp
      _ ≤ _ := B.small 8 3 2 (by norm_num) (by norm_num)
  have q1 : 1 / Λ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ B.Λ1)
  have q2 : 1 / Λ ^ 2 ≤ ρ / 2 := by
    have h := B.ρ_le
    rw [div_le_iff₀ B.ρ0] at h
    rw [div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul B.two h (by norm_num) h0.le
    linarith
  have hr'ρ : ρ ≤ len r' := by
    have := (abs_le.mp (abs_len_sub_le r' r)).1
    linarith
  have hr'M : ‖r'‖ ≤ M + 1 := by
    have := norm_add_le (r' - r) r
    rw [sub_add_cancel] at this
    linarith
  set w : Phase := (z.1, (fun j => (r' j : ℂ), fun j => (P j : ℂ))) with hw
  have wcore : w ∈ core R ρ Q (M + 1) := ⟨by linarith, r', P, hr'ρ, hr'M, by linarith, rfl⟩
  obtain ⟨w₂, ℓ₂, L₂⟩ := B.loc wcore (zz w)
  have ew : (fun j => cr j (d.mid z)) = fun j => cr j w := funext er'
  have ew' : (fun j => cr j (d.mid z)) = fun j => (r' j : ℂ) := funext er'
  -- the new momentum
  set P' : Fin 3 → ℝ := fun j => P j - d.J⁻¹ * (c * ((d.g₁ + d.g₂) / (4 * d.η * d.J ^ 2)
    * ((1 / √(r' ⬝ᵥ r')) ^ 3 * r' j))) with hP'
  have eP' (j) : cP j (d.new z) = P' j := by
    rw [cP_new, eP, hc, ew', gR_real, σ, hP']; push_cast; ring
  have shiftP : ‖P' - P‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    have e : ((P' - P) j : ℂ) = -(d.σ * (charge z * d.gR (fun j => cr j w) j)) := by
      rw [Pi.sub_apply, Complex.ofReal_sub, ← eP', cP_new, eP, ew]; ring
    rw [← Complex.norm_real, e, norm_neg, norm_mul, norm_mul, B.norm_σ]
    calc _ ≤ 1 / d.J * (Λ ^ 4 * (Λ ^ 8 / d.J ^ 2)) := by
          gcongr
          · exact B.charge_le L₁
          · exact B.gR_le L₂ j
      _ = Λ ^ 12 / d.J ^ 3 := by field_simp
      _ ≤ 1 / Λ ^ 0 := B.small 12 3 0 (by norm_num) (by norm_num)
      _ = 1 := by norm_num
  have hP'Q : ‖P'‖ ≤ Q := by
    have := norm_add_le (P' - P) P
    rw [sub_add_cancel] at this
    linarith
  -- the exponent
  have sle : ‖d.S (d.new z)‖ ≤ 1 / Λ := by
    have h1 := B.aP_le (p := fun j => cP j z) hP2
    have h2 := B.aR_le L₂
    have h3 := B.absorb (c := 1) (by norm_num) 0 4 6 2 2 (by norm_num) (by norm_num) le_rfl
    have h4 := B.absorb (c := 8) (by norm_num) 3 6 9 2 2 (by norm_num) (by norm_num) le_rfl
    have h5 := B.small 9 2 1 (by norm_num) (by norm_num)
    have h6 := norm_add_le (d.aP fun j => cP j z) (d.aR fun j => cr j w)
    rw [pow_one] at h5
    rw [S_new, ew, norm_mul, Complex.norm_ofNat]
    linarith
  refine ⟨⟨?_, r', P', hr'ρ, hr'M, hP'Q, Prod.ext (funext fun j => ?_) (funext eP')⟩, ?_⟩
  · have hR : 0 ≤ R - 1 := (norm_nonneg _).trans a
    have expo {x : ℂ} (hx : ‖x‖ ≤ 1 / Λ) : ‖Complex.exp (x / 4)‖ ≤ 1 + 1 / Λ := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      have l1 : 1 / Λ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos B.two
      have l0 : 0 < 1 / Λ := by positivity
      have hx' : ‖x / 4‖ ≤ 1 / Λ / 4 := by rw [norm_div, Complex.norm_ofNat]; linarith
      refine (Real.exp_le_exp.mpr hx').trans ?_
      have h1 := Real.add_one_le_exp (-(1 / Λ / 4))
      have h2 : Real.exp (1 / Λ / 4) * Real.exp (-(1 / Λ / 4)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 := Real.exp_pos (1 / Λ / 4)
      nlinarith
    have q0 : 0 ≤ 1 + 1 / Λ := by positivity
    have n : ‖(d.new z).1‖ ≤ (1 + 1 / Λ) * ‖z.1‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, norm_fast_sq, norm_fast_sq, mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
      · rw [cu_new, norm_mul, mul_pow]; gcongr; exact expo sle
      · rw [cU_new, norm_mul, mul_pow]; gcongr; exact expo (by rwa [norm_neg])
    have h1 : 1 / Λ * (R - 1) ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one h0]; linarith [B.R_le]
    have h2 := mul_le_mul_of_nonneg_left a q0
    linarith
  · exact (cr_new j z).trans (er' j)
  · rw [S_new, ePf, ew', aP_real, aR_real]
    exact ⟨4 * (P ⬝ᵥ P / (8 * d.ν * d.η * d.J ^ 2)
      + -((d.g₁ + d.g₂) / (4 * d.η * d.J ^ 2)) * (1 / √(r' ⬝ᵥ r'))), by push_cast; rfl⟩

lemma Big.new_loc {z : Phase} (hz : z ∈ core (R - 1) (2 * ρ) (Q - 1) M) (hc : charge z = c) :
    ∃ w₀ ℓ, Loc Λ (d.new z) w₀ ℓ := by
  have h := (B.new_core hz hc).1
  exact B.loc h (by rw [sub_self, norm_zero]; linarith [B.δ0])

attribute [local irreducible] new mid

lemma Big.pos_mid {z : Phase} (hz : z ∈ core (R - 1) (2 * ρ) (Q - 1) M) (hc : charge z = c) :
    0 < ((fun j => cr j (d.mid z)) ⬝ᵥ fun j => cr j (d.mid z)).re := by
  obtain ⟨w₀, ℓ, L⟩ := B.new_loc hz hc
  obtain ⟨y, hy⟩ : ∃ y, y = d.new z := ⟨_, rfl⟩
  rw [← hy] at L
  have h := B.pos_r L
  rw [hy] at h
  simpa only [cr_new] using h

lemma Big.new_symplectic {z : Phase} (hz : z ∈ core (R - 1) (2 * ρ) (Q - 1) M) (hc : charge z = c) :
    ∃ D : Phase →L[ℂ] Phase, HasFDerivAt d.new D z ∧
      ∀ ℓ : Phase →L[ℂ] ℂ, D (jay d.σ (ℓ.comp D)) = jay d.σ ℓ := by
  have pos : 0 < ((fun j => cr j (d.mid z)) ⬝ᵥ fun j => cr j (d.mid z)).re := B.pos_mid hz hc
  obtain ⟨D₁, h1, s1⟩ := squeeze_symplectic true d.σ (a := fun p => -d.aP p)
    (g := fun p j => -d.gP p j) (z := z)
    (h := fun i j => if i = j then -(1 / (4 * d.ν * d.η * d.J ^ 2) : ℂ) else 0)
    (fun i j => by simp only [eq_comm])
    (by
      have p (i : Fin 3) := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt
        (x := fun j => cp true j z)
      have h := ((((p 0).mul (p 0)).add ((p 1).mul (p 1))).add ((p 2).mul (p 2))).const_mul
        (-(1 / (8 * d.ν * d.η * d.J ^ 2) : ℂ))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
      · refine ContinuousLinearMap.ext fun v => ?_
        simp [gP, Fin.sum_univ_three]; ring
      · simp [aP, dot3]; ring)
    (fun i => by
      have p := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt
        (x := fun j => cp true j z)
      refine ((p.const_mul (-(1 / (4 * d.ν * d.η * d.J ^ 2) : ℂ))).congr_fderiv ?_
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
      · refine ContinuousLinearMap.ext fun v => ?_
        fin_cases i <;> simp [Fin.sum_univ_three]
      · simp [gP]; ring)
  set C : ℂ := (d.g₁ + d.g₂) / (4 * d.η * d.J ^ 2) with hC
  obtain ⟨D₂, h2, s2⟩ := squeeze_symplectic false d.σ (a := fun p => -d.aR p)
    (g := fun p j => -d.gR p j) (z := d.mid z)
    (h := fun i j => -C * ((if i = j then inv (fun j => cr j (d.mid z)) ^ 3 else 0)
      - 3 * inv (fun j => cr j (d.mid z)) ^ 5 * (cr i (d.mid z) * cr j (d.mid z))))
    (fun i j => by simp only [eq_comm, mul_comm (cr i (d.mid z))])
    (by
      obtain ⟨A, hA, eA⟩ := hasFDerivAt_inv pos
      refine ((hA.const_mul C).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => ?_)
      · refine ContinuousLinearMap.ext fun v => ?_
        simp [eA, gR, dot3, Fin.sum_univ_three, cp, ← hC]; ring
      · simp [aR, ← hC])
    (fun i => by
      refine (((hasFDerivAt_grad_inv pos i).const_mul (-C)).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => ?_)
      · rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
      · simp [gR, ← hC])
  rw [← mid_def] at h1
  refine ⟨D₂.comp D₁, ?_, symplectic_comp s1 s2⟩
  rw [new_def]; exact h2.comp z h1

attribute [local irreducible] old S X G step₁ step₂

set_option maxHeartbeats 1000000 in
/-- **Hamilton's equations in the new frame**, up to a factor which changes the time. -/
theorem Big.new_motion {γ : ℝ → Phase} {s : ℝ} (hz : γ s ∈ core (R - 1) (2 * ρ) (Q - 1) M)
    (hc : charge (γ s) = c) (zero : oscillator (γ s) + d.per (γ s) = 0)
    (hγ : HasDerivAt γ (jay d.σ (fderiv ℂ oscillator (γ s) + fderiv ℂ d.per (γ s))) s) :
    HasDerivAt (fun s => d.new (γ s)) (Complex.exp (d.S (d.new (γ s)) / 2)
      • jay d.σ (fderiv ℂ oscillator (d.new (γ s)) + fderiv ℂ d.X (d.new (γ s)))) s := by
  obtain ⟨D, hD, symp⟩ := B.new_symplectic hz hc
  obtain ⟨w₀, ℓ, L⟩ := B.new_loc hz hc
  have dX := (B.smooth_X L).differentiableAt (by simp)
  have dS := (B.smooth_S L).differentiableAt (by simp)
  have dO (z : Phase) : DifferentiableAt ℂ oscillator z := by unfold oscillator; fun_prop
  have dE : DifferentiableAt ℂ (fun w => Complex.exp (d.S w / 2)) (d.new (γ s)) :=
    DifferentiableAt.cexp (by simpa only [div_eq_mul_inv] using dS.mul_const (2 : ℂ)⁻¹)
  have dH := (dO (d.new (γ s))).add dX
  have K : (fun z => oscillator z + d.per z)
      = (fun w => Complex.exp (d.S w / 2) * (oscillator w + d.X w)) ∘ d.new := by
    funext z
    have := d.old_eq (d.new z)
    rwa [old_new] at this
  have dK : DifferentiableAt ℂ (fun z => oscillator z + d.per z) (γ s) := by
    rw [K]; exact (dE.mul dH).comp _ hD.differentiableAt
  have dper : DifferentiableAt ℂ d.per (γ s) := by
    have := dK.sub (dO (γ s))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp
  have e1 : fderiv ℂ (fun z => oscillator z + d.per z) (γ s)
      = fderiv ℂ oscillator (γ s) + fderiv ℂ d.per (γ s) := fderiv_fun_add (dO _) dper
  have h := transport hD symp K (dE.mul dH) (by rw [e1]; exact hγ)
  have z0 : oscillator (d.new (γ s)) + d.X (d.new (γ s)) = 0 := by
    have := congrFun K (γ s)
    simp only [Function.comp] at this
    rw [zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (Complex.exp_ne_zero _)
  have h2 := jay_mul_of_zero (σ := d.σ) dE dH z0
  refine h.congr_deriv (h2.trans ?_)
  congr 2
  exact fderiv_fun_add (dO _) dX

end ThreeBody.KS.Data

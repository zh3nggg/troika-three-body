import ThreeBody.Frame

/-!
# Estimates in the new frame

All constants are powers of one large number `Λ`.  On a complex neighbourhood of the core the
perturbation in the new variables is `-ck + ck S₀ / 2` up to an error `Λ ^ 31 / J ^ 4`, and `S₀` depends
only on the slow variables.
-/

open Set Matrix

namespace ThreeBody.KS.Data

/-- `Λ` dominates all data, and `J` dominates `Λ`. -/
structure Big (d : Data) (R ρ Q δ Λ : ℝ) : Prop where
  two : 2 ≤ Λ
  g₁ : 0 ≤ d.g₁
  g₂ : 0 ≤ d.g₂
  g_le : d.g₁ + d.g₂ ≤ Λ
  η_le : 1 / d.η ≤ Λ
  ν_le : 1 / d.ν ≤ Λ
  l_le : d.l ^ 2 ≤ Λ
  ck_le : |d.ck| ≤ Λ
  β₁ : |d.β₁| ≤ 1
  β₂ : |d.β₂| ≤ 1
  ρ0 : 0 < ρ
  ρ_le : 1 / ρ ≤ Λ
  δ0 : 0 < δ
  δ_le : 1 / δ ≤ Λ
  δ1 : δ ≤ 1 / 3
  δρ : 3 * δ ≤ ρ / 64
  R_le : R + 1 ≤ Λ
  Q_le : Q + 1 ≤ Λ
  J_le : Λ ^ 40 ≤ d.J

/-- Position of a point near the core. -/
structure Loc (Λ : ℝ) (z : Phase) (w₀ : Fin 3 → ℝ) (ℓ : ℝ) : Prop where
  u (i) : ‖cu i z‖ ≤ Λ
  U (i) : ‖cU i z‖ ≤ Λ
  P (j) : ‖cP j z‖ ≤ Λ
  ℓ_le : 1 / Λ ≤ ℓ
  len : w₀ ⬝ᵥ w₀ = ℓ ^ 2
  r (j) : ‖cr j z - w₀ j‖ ≤ ℓ / 64

variable {d : Data} {R ρ Q δ Λ : ℝ} (B : d.Big R ρ Q δ Λ)

include B

lemma Big.Λ0 : 0 < Λ := by linarith [B.two]
lemma Big.Λ1 : 1 ≤ Λ := by linarith [B.two]
lemma Big.num {c : ℝ} (n : ℕ) (h : c ≤ 2 ^ n) : c ≤ Λ ^ n :=
  h.trans (pow_le_pow_left₀ (by norm_num) B.two n)
lemma Big.J_ge (n : ℕ) (hn : n ≤ 40) : Λ ^ n ≤ d.J := (pow_le_pow_right₀ B.Λ1 hn).trans B.J_le
lemma Big.J1 : 1 ≤ d.J := by simpa using B.J_ge 0 (by norm_num)

/-- Absorbing a numerical factor and lowering the power of `J`. -/
lemma Big.absorb {c : ℝ} (_ : 0 ≤ c) (a b n m m' : ℕ) (h : c ≤ 2 ^ a) (e : a + b ≤ n)
    (hm : m' ≤ m) : c * (Λ ^ b / d.J ^ m) ≤ Λ ^ n / d.J ^ m' := by
  have h0 := B.Λ0
  have hJ := d.hJ
  calc c * (Λ ^ b / d.J ^ m) ≤ Λ ^ a * (Λ ^ b / d.J ^ m) := by gcongr; exact B.num a h
    _ = Λ ^ (a + b) / d.J ^ m := by rw [pow_add]; ring
    _ ≤ Λ ^ n / d.J ^ m := by gcongr; exact B.Λ1
    _ ≤ Λ ^ n / d.J ^ m' := by
        have := pow_le_pow_right₀ B.J1 hm
        gcongr

lemma Big.small (n m k : ℕ) (hm : 1 ≤ m) (h : n + k ≤ 40) : Λ ^ n / d.J ^ m ≤ 1 / Λ ^ k := by
  have h0 := B.Λ0
  have hJ := d.hJ
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact (B.J_ge _ h).trans (le_self_pow₀ B.J1 (by omega))

lemma Big.loc {M : ℝ} {z z₀ : Phase} (h0 : z₀ ∈ core R ρ Q M) (h : ‖z - z₀‖ ≤ 3 * δ) :
    ∃ w₀ ℓ, Loc Λ z w₀ ℓ := by
  obtain ⟨a, r, P, b, -, e, f⟩ := h0
  obtain ⟨n1, n2, n3, n4⟩ := norm_coord_le (z - z₀)
  have h1 : 3 * δ ≤ 1 := by linarith [B.δ1]
  have l0 : 0 < len r := lt_of_lt_of_le B.ρ0 b
  have add {x y : ℂ} : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
  refine ⟨r, len r, fun i => ?_, fun i => ?_, fun j => ?_, ?_, ?_, fun j => ?_⟩
  · have h2 := (PiLp.norm_apply_le z₀.1 (Sum.inl i)).trans a
    have h3 := n1 i; rw [map_sub] at h3
    have := add (x := cu i z) (y := cu i z₀)
    rw [← cu_apply] at h2
    linarith [B.R_le]
  · have h2 := (PiLp.norm_apply_le z₀.1 (Sum.inr i)).trans a
    have h3 := n2 i; rw [map_sub] at h3
    have := add (x := cU i z) (y := cU i z₀)
    rw [← cU_apply] at h2
    linarith [B.R_le]
  · have h2 : ‖cP j z₀‖ ≤ Q := by
      rw [cP_apply, f]; simp only [Complex.norm_real]; exact (norm_le_pi_norm P j).trans e
    have h3 := n4 j; rw [map_sub] at h3
    have := add (x := cP j z) (y := cP j z₀)
    linarith [B.Q_le]
  · refine le_trans ?_ b
    have := B.ρ_le
    rw [div_le_iff₀ B.ρ0] at this
    rw [div_le_iff₀ B.Λ0]; linarith
  · have h0 : 0 ≤ r ⬝ᵥ r := Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)
    rw [len, Real.sq_sqrt h0]
  · have h3 := n3 j
    rw [map_sub, cr_apply j z₀, f] at h3
    have := B.δρ
    exact h3.trans (by linarith)

section Point

variable {z : Phase} {w₀ : Fin 3 → ℝ} {ℓ : ℝ} (L : Loc Λ z w₀ ℓ)

include L

lemma Big.ℓ0 : 0 < ℓ := lt_of_lt_of_le (by have := B.Λ0; positivity) L.ℓ_le
lemma Big.ℓinv : 1 / ℓ ≤ Λ := by
  have := L.ℓ_le
  rw [div_le_iff₀ B.Λ0] at this
  rw [div_le_iff₀ (B.ℓ0 L)]; linarith

/-- Points whose position differs little from that of `z`. -/
lemma Big.near {y : C3} (h : ∀ j, ‖y j - cr j z‖ ≤ ℓ / 64) :
    (∀ j, ‖y j - w₀ j‖ ≤ ℓ / 16) ∧ ℓ ^ 2 / 4 ≤ (y ⬝ᵥ y).re ∧ ∀ i, ‖y i‖ ≤ 2 * ℓ := by
  have h1 (j) : ‖y j - w₀ j‖ ≤ ℓ / 16 := by
    have := norm_add_le (y j - cr j z) (cr j z - w₀ j)
    rw [sub_add_sub_cancel] at this
    linarith [h j, L.r j, B.ℓ0 L]
  exact ⟨h1, near_real (B.ℓ0 L).le L.len h1⟩

lemma Big.near_self : (∀ j, ‖cr j z - w₀ j‖ ≤ ℓ / 16) ∧
    ℓ ^ 2 / 4 ≤ ((fun j => cr j z) ⬝ᵥ fun j => cr j z).re ∧ ∀ i, ‖cr i z‖ ≤ 2 * ℓ :=
  B.near L (y := fun j => cr j z) fun j => by
    rw [sub_self, norm_zero]; linarith [B.ℓ0 L]

omit L in
lemma Big.coef : ‖((d.g₁ + d.g₂) / (4 * d.η * d.J ^ 2) : ℂ)‖ ≤ Λ ^ 2 / d.J ^ 2 := by
  have e : ((d.g₁ + d.g₂) / (4 * d.η * d.J ^ 2) : ℂ)
      = (((d.g₁ + d.g₂) * (1 / d.η) / (4 * d.J ^ 2) : ℝ) : ℂ) := by push_cast; field_simp
  have g0 := add_nonneg B.g₁ B.g₂
  have η0 := d.hη
  have hJ := d.hJ
  have h0 := B.Λ0
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (d.g₁ + d.g₂) * (1 / d.η) / (4 * d.J ^ 2) ≤ Λ * Λ / (1 * d.J ^ 2) := by
        gcongr
        · exact B.g_le
        · exact B.η_le
        · norm_num
    _ = _ := by ring

lemma Big.aR_le : ‖d.aR (fun j => cr j z)‖ ≤ Λ ^ 4 / d.J ^ 2 := by
  have h1 := norm_inv_le (B.ℓ0 L) (B.near_self L).2.1
  have h2 : 2 / ℓ ≤ Λ ^ 2 := by
    have := B.ℓinv L
    calc 2 / ℓ = 2 * (1 / ℓ) := by ring
      _ ≤ Λ * Λ := mul_le_mul B.two this (by have := B.ℓ0 L; positivity) B.Λ0.le
      _ = _ := by ring
  have hJ := d.hJ
  have h0 := B.Λ0
  rw [aR, norm_mul, norm_neg]
  calc _ ≤ Λ ^ 2 / d.J ^ 2 * Λ ^ 2 := mul_le_mul B.coef (h1.trans h2) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma Big.gR_le (j : Fin 3) : ‖d.gR (fun j => cr j z) j‖ ≤ Λ ^ 8 / d.J ^ 2 := by
  have h1 := norm_grad_inv_le (B.ℓ0 L) (B.near_self L).2.1 (B.near_self L).2.2 j
  have h2 : 16 / ℓ ^ 2 ≤ Λ ^ 6 := by
    have := B.ℓinv L
    have l0 := B.ℓ0 L
    have n := B.num (c := 16) 4 (by norm_num)
    calc 16 / ℓ ^ 2 = 16 * (1 / ℓ) ^ 2 := by ring
      _ ≤ Λ ^ 4 * Λ ^ 2 := by gcongr
      _ = _ := by ring
  have hJ := d.hJ
  have h0 := B.Λ0
  rw [gR, norm_mul]
  calc _ ≤ Λ ^ 2 / d.J ^ 2 * Λ ^ 6 := mul_le_mul B.coef (h1.trans h2) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma Big.charge_le : ‖charge z‖ ≤ Λ ^ 4 := by
  have h0 := B.Λ0
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.univ, ‖cu i z * cU i z‖ ≤ Λ * Λ := fun i _ => by
    rw [norm_mul]; exact mul_le_mul (L.u i) (L.U i) (norm_nonneg _) h0.le
  refine (Finset.sum_le_sum this).trans ?_
  have n := B.num (c := 4) 2 (by norm_num)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  calc 4 * (Λ * Λ) ≤ Λ ^ 2 * (Λ * Λ) := by gcongr
    _ = _ := by ring

omit L in
lemma Big.norm_σ : ‖d.σ‖ = 1 / d.J := by
  rw [σ, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr d.hJ.le), one_div]

/-- The intermediate momentum. -/
lemma Big.P_shift (j : Fin 3) : ‖cP j (d.step₁ z) - cP j z‖ ≤ Λ ^ 12 / d.J ^ 3 := by
  have e : cP j (d.step₁ z) = cP j z - sg false d.σ * (charge z * d.gR (fun j => cr j z) j) :=
    cq_squeeze false _ _ _ _ _
  have hJ := d.hJ
  have h0 := B.Λ0
  rw [e, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, sg, ite_eq_right (by simp), norm_neg, B.norm_σ]
  calc _ ≤ 1 / d.J * (Λ ^ 4 * (Λ ^ 8 / d.J ^ 2)) := by
        gcongr
        · exact B.charge_le L
        · exact B.gR_le L j
    _ = _ := by field_simp

lemma Big.P_le (j : Fin 3) : ‖cP j (d.step₁ z)‖ ≤ Λ ^ 2 := by
  have h1 := (B.P_shift L j).trans (B.small 12 3 0 (by norm_num) (by norm_num))
  have h2 := norm_add_le (cP j (d.step₁ z) - cP j z) (cP j z)
  rw [sub_add_cancel] at h2
  have := L.P j
  simp only [pow_zero, div_one] at h1
  nlinarith [B.two]

omit L in
lemma Big.coefP : ‖(1 / (8 * d.ν * d.η * d.J ^ 2) : ℂ)‖ ≤ Λ ^ 2 / (8 * d.J ^ 2) := by
  have e : (1 / (8 * d.ν * d.η * d.J ^ 2) : ℂ)
      = (((1 / d.ν) * (1 / d.η) / (8 * d.J ^ 2) : ℝ) : ℂ) := by push_cast; field_simp
  have η0 := d.hη
  have ν0 := d.hν
  have hJ := d.hJ
  have h0 := B.Λ0
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_two Λ]
  gcongr
  · exact B.ν_le
  · exact B.η_le

omit L in
lemma Big.aP_sub {p q : C3} {D : ℝ} (hp : ∀ j, ‖p j‖ ≤ Λ ^ 2) (hq : ∀ j, ‖q j‖ ≤ Λ ^ 2)
    (h : ∀ j, ‖p j - q j‖ ≤ D) : ‖d.aP p - d.aP q‖ ≤ D * Λ ^ 4 / d.J ^ 2 := by
  have e : d.aP p - d.aP q = 1 / (8 * d.ν * d.η * d.J ^ 2)
      * ((p 0 - q 0) * (p 0 + q 0) + (p 1 - q 1) * (p 1 + q 1) + (p 2 - q 2) * (p 2 + q 2)) := by
    rw [aP, aP, dot3, dot3]; ring
  have h0 := B.Λ0
  have hJ := d.hJ
  have D0 : 0 ≤ D := (norm_nonneg _).trans (h 0)
  have t (j) : ‖(p j - q j) * (p j + q j)‖ ≤ D * (2 * Λ ^ 2) := by
    rw [norm_mul]
    exact mul_le_mul (h j) ((norm_add_le _ _).trans (by linarith [hp j, hq j])) (norm_nonneg _) D0
  have s := (norm_add_le ((p 0 - q 0) * (p 0 + q 0) + (p 1 - q 1) * (p 1 + q 1))
    ((p 2 - q 2) * (p 2 + q 2))).trans (add_le_add_left (norm_add_le _ _) _)
  rw [e, norm_mul]
  calc _ ≤ Λ ^ 2 / (8 * d.J ^ 2) * (D * (8 * Λ ^ 2)) := by
        refine mul_le_mul B.coefP (s.trans ?_) (norm_nonneg _) (by positivity)
        have : 0 ≤ D * Λ ^ 2 := by positivity
        linarith [t 0, t 1, t 2]
    _ = _ := by field_simp

omit L in
lemma Big.aP_le {p : C3} (hp : ∀ j, ‖p j‖ ≤ Λ ^ 2) : ‖d.aP p‖ ≤ Λ ^ 6 / d.J ^ 2 := by
  have h := B.aP_sub (q := 0) hp (fun j => by simpa using pow_nonneg B.Λ0.le 2)
    (fun j => by simpa using hp j)
  have e : d.aP 0 = 0 := by simp [aP]
  rw [e, sub_zero] at h
  exact h.trans (le_of_eq (by ring))

omit L in
lemma Big.gP_le {p : C3} (hp : ∀ j, ‖p j‖ ≤ Λ ^ 2) (j : Fin 3) : ‖d.gP p j‖ ≤ Λ ^ 4 / d.J ^ 2 := by
  have e : d.gP p j = 1 / (8 * d.ν * d.η * d.J ^ 2) * (2 * p j) := by rw [gP]; ring
  have h0 := B.Λ0
  have hJ := d.hJ
  rw [e, norm_mul, norm_mul, Complex.norm_ofNat]
  calc _ ≤ Λ ^ 2 / (8 * d.J ^ 2) * (8 * Λ ^ 2) :=
        mul_le_mul B.coefP (by have := hp j; nlinarith [pow_pos h0 2]) (by positivity) (by positivity)
    _ = _ := by field_simp

lemma Big.r_shift (j : Fin 3) : ‖cr j (d.old z) - cr j z‖ ≤ Λ ^ 8 / d.J ^ 3 := by
  have e1 : cr j (d.step₁ z) = cr j z := cp_squeeze false _ _ _ _ _
  have e : cr j (d.old z) = cr j z
      - sg true d.σ * (charge z * d.gP (fun j => cP j (d.step₁ z)) j) := by
    have h1 := cq_squeeze true d.σ d.aP d.gP (d.step₁ z) j
    have h2 : charge (d.step₁ z) = charge z := charge_squeeze _ _ _ _ _
    rw [h2] at h1
    exact h1.trans (by rw [← e1]; rfl)
  have hJ := d.hJ
  have h0 := B.Λ0
  rw [e, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, sg, ite_eq_left rfl, B.norm_σ]
  calc _ ≤ 1 / d.J * (Λ ^ 4 * (Λ ^ 4 / d.J ^ 2)) := by
        gcongr
        · exact B.charge_le L
        · exact B.gP_le (B.P_le L) j
    _ = _ := by field_simp

lemma Big.r_shift' (j : Fin 3) : ‖cr j (d.old z) - cr j z‖ ≤ ℓ / 64 := by
  refine (B.r_shift L j).trans ((B.small 8 3 7 (by norm_num) (by norm_num)).trans ?_)
  have h0 := B.Λ0
  have n := B.num (c := 64) 6 (by norm_num)
  calc 1 / Λ ^ 7 = 1 / Λ / Λ ^ 6 := by field_simp
    _ ≤ ℓ / 64 := by
        have := L.ℓ_le
        have l0 := B.ℓ0 L
        gcongr

lemma Big.S_le : ‖d.S z‖ ≤ Λ ^ 9 / d.J ^ 2 := by
  have h1 := B.aP_le (B.P_le L)
  have h2 := B.aR_le L
  have h3 := B.absorb (c := 1) (by norm_num) 0 4 6 2 2 (by norm_num) (by norm_num) le_rfl
  have h4 := B.absorb (c := 8) (by norm_num) 3 6 9 2 2 (by norm_num) (by norm_num) le_rfl
  rw [S, norm_mul, Complex.norm_ofNat]
  have := norm_add_le (d.aP fun j => cP j (d.step₁ z)) (d.aR fun j => cr j z)
  linarith

lemma Big.S₀_le : ‖d.S₀ z‖ ≤ Λ ^ 9 / d.J ^ 2 := by
  have h1 := B.aP_le (p := fun j => cP j z) fun j => (L.P j).trans (le_self_pow₀ B.Λ1 (by norm_num))
  have h2 := B.aR_le L
  have h3 := B.absorb (c := 1) (by norm_num) 0 4 6 2 2 (by norm_num) (by norm_num) le_rfl
  have h4 := B.absorb (c := 8) (by norm_num) 3 6 9 2 2 (by norm_num) (by norm_num) le_rfl
  rw [S₀, norm_mul, Complex.norm_ofNat]
  have := norm_add_le (d.aP fun j => cP j z) (d.aR fun j => cr j z)
  linarith

lemma Big.S_sub : ‖d.S z - d.S₀ z‖ ≤ Λ ^ 18 / d.J ^ 4 := by
  have h1 := B.aP_sub (B.P_le L) (q := fun j => cP j z)
    (fun j => (L.P j).trans (le_self_pow₀ B.Λ1 (by norm_num))) (B.P_shift L)
  have e : d.S z - d.S₀ z = 4 * (d.aP (fun j => cP j (d.step₁ z)) - d.aP fun j => cP j z) := by
    rw [S, S₀]; ring
  have h2 := B.absorb (c := 4) (by norm_num) 2 16 18 5 4 (by norm_num) (by norm_num) (by norm_num)
  have hJ := d.hJ
  have e2 : Λ ^ 12 / d.J ^ 3 * Λ ^ 4 / d.J ^ 2 = Λ ^ 16 / d.J ^ 5 := by field_simp
  rw [e2] at h1
  rw [e, norm_mul, Complex.norm_ofNat]
  linarith

end Point

end ThreeBody.KS.Data

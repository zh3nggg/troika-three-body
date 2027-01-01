import ThreeBody.FrameBounds
import ThreeBody.KSEstimate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The remainder in the new frame has order `1 / J⁴`, its vector field order `1 / J³`
-/

open Set Matrix

open scoped ContDiff

namespace ThreeBody.KS

lemma contDiffAt_squeeze {s : Bool} {σ : ℂ} {a : C3 → ℂ} {g : C3 → Fin 3 → ℂ} {z : Phase}
    (ha : ContDiffAt ℂ ∞ a (fun j => cp s j z))
    (hg : ∀ j, ContDiffAt ℂ ∞ (fun p => g p j) (fun j => cp s j z)) :
    ContDiffAt ℂ ∞ (squeeze s σ a g) z := by
  set p : Phase →L[ℂ] C3 := ContinuousLinearMap.pi (cp s) with hp
  have A : ContDiffAt ℂ ∞ (fun z => a (fun j => cp s j z)) z :=
    ContDiffAt.comp (g := a) (f := p) z ha p.contDiff.contDiffAt
  have Gj (j) : ContDiffAt ℂ ∞ (fun z => g (fun j => cp s j z) j) z :=
    ContDiffAt.comp (g := fun p => g p j) (f := p) z (hg j) p.contDiff.contDiffAt
  have C : ContDiffAt ℂ ∞ charge z := by unfold charge; fun_prop
  unfold squeeze
  exact (ContDiffAt.sum fun i _ =>
      ((A.neg.cexp.mul (cu i).contDiff.contDiffAt).smul contDiffAt_const).add
        ((A.cexp.mul (cU i).contDiff.contDiffAt).smul contDiffAt_const)).add
    (ContDiffAt.sum fun j _ => ((cp s j).contDiff.contDiffAt.smul contDiffAt_const).add
      (((cq s j).contDiff.contDiffAt.sub (contDiffAt_const.mul (C.mul (Gj j)))).smul
        contDiffAt_const))

namespace Data

variable {d : Data} {R ρ Q δ Λ : ℝ} (B : d.Big R ρ Q δ Λ)

lemma contDiff_aP (d : Data) : ContDiff ℂ ∞ d.aP := by
  unfold aP dotProduct; fun_prop
lemma contDiff_gP (d : Data) (j : Fin 3) : ContDiff ℂ ∞ fun p => d.gP p j := by
  unfold gP; fun_prop
lemma contDiffAt_aR (d : Data) {r : C3} (h : 0 < (r ⬝ᵥ r).re) : ContDiffAt ℂ ∞ d.aR r :=
  contDiffAt_const.mul (contDiffAt_inv h)
lemma contDiffAt_gR (d : Data) {r : C3} (h : 0 < (r ⬝ᵥ r).re) (j : Fin 3) :
    ContDiffAt ℂ ∞ (fun r => d.gR r j) r :=
  contDiffAt_const.mul (((contDiffAt_inv h).pow 3).mul
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).contDiff.contDiffAt)

include B

variable {z : Phase} {w₀ : Fin 3 → ℝ} {ℓ : ℝ} (L : Loc Λ z w₀ ℓ)

include L

lemma Big.pos_r : 0 < ((fun j => cr j z) ⬝ᵥ fun j => cr j z).re :=
  lt_of_lt_of_le (by have := B.ℓ0 L; positivity) (B.near_self L).2.1

lemma Big.smooth_step₁ : ContDiffAt ℂ ∞ d.step₁ z :=
  contDiffAt_squeeze (s := false) (d.contDiffAt_aR (B.pos_r L)) (d.contDiffAt_gR (B.pos_r L))

lemma Big.smooth_old : ContDiffAt ℂ ∞ d.old z :=
  ContDiffAt.comp (g := d.step₂) (f := d.step₁) z
    (contDiffAt_squeeze (s := true) d.contDiff_aP.contDiffAt fun j => (d.contDiff_gP j).contDiffAt)
    (B.smooth_step₁ L)

lemma Big.smooth_aR : ContDiffAt ℂ ∞ (fun z => d.aR fun j => cr j z) z :=
  ContDiffAt.comp (g := d.aR) (f := (ContinuousLinearMap.pi cr : Phase →L[ℂ] C3)) z
    (d.contDiffAt_aR (B.pos_r L)) (ContinuousLinearMap.contDiff _).contDiffAt

lemma Big.smooth_S : ContDiffAt ℂ ∞ d.S z := by
  refine contDiffAt_const.mul (ContDiffAt.add ?_ (B.smooth_aR L))
  exact ContDiffAt.comp (g := d.aP) (f := fun z => (ContinuousLinearMap.pi cP : Phase →L[ℂ] C3)
    (d.step₁ z)) z d.contDiff_aP.contDiffAt
    (ContDiffAt.comp z (ContinuousLinearMap.contDiff _).contDiffAt (B.smooth_step₁ L))

lemma Big.smooth_S₀ : ContDiffAt ℂ ∞ d.S₀ z := by
  refine contDiffAt_const.mul (ContDiffAt.add ?_ (B.smooth_aR L))
  exact ContDiffAt.comp (g := d.aP) (f := (ContinuousLinearMap.pi cP : Phase →L[ℂ] C3)) z
    d.contDiff_aP.contDiffAt (ContinuousLinearMap.contDiff _).contDiffAt

/-- The relative position of the pair is bounded. -/
lemma Big.x_le (j : Fin 3) : ‖(place d.l (d.J ^ 2) (d.old z)).1 j‖ ≤ Λ ^ 9 := by
  have h0 := B.Λ0
  have hl := d.hl
  have s1 : ‖d.S z‖ ≤ 1 := by
    have := (B.S_le L).trans (B.small 9 2 0 (by norm_num) (by norm_num))
    simpa using this
  have e1 : ‖Complex.exp (-d.S z / 4)‖ ≤ Λ ^ 2 := by
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    have : ‖-d.S z / 4‖ ≤ 1 := by
      rw [norm_div, norm_neg, Complex.norm_ofNat]; linarith
    refine (Real.exp_le_exp.mpr this).trans ?_
    have := Real.exp_one_lt_three
    have := B.num (c := 4) 2 (by norm_num)
    linarith
  have hu (i) : ‖((d.l : ℂ) • uL (d.old z)) i‖ ≤ d.l * Λ ^ 3 := by
    have e : ((d.l : ℂ) • uL (d.old z)) i = d.l * cu i (d.old z) := rfl
    rw [e, cu_old, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    have := mul_le_mul e1 (L.u i) (norm_nonneg _) (by positivity)
    calc _ ≤ d.l * (Λ ^ 2 * Λ) := by gcongr
      _ = _ := by ring
  refine (norm_bil_le (by positivity) hu hu j).trans ?_
  have := B.num (c := 4) 2 (by norm_num)
  calc 4 * (d.l * Λ ^ 3 * (d.l * Λ ^ 3)) = 4 * (d.l ^ 2 * Λ ^ 6) := by ring
    _ ≤ Λ ^ 2 * (Λ * Λ ^ 6) := by gcongr; exact B.l_le
    _ = _ := by ring

/-- The vectors from the pair to the third body, and from its centre. -/
lemma Big.side_near {β : ℝ} (hβ : |β| ≤ 1) :
    (∀ j, ‖side β (place d.l (d.J ^ 2) (d.old z)) j - ((d.J ^ 2 * w₀ j : ℝ) : ℂ)‖
      ≤ d.J ^ 2 * ℓ / 16) ∧
    ‖side β (place d.l (d.J ^ 2) (d.old z)) - ((d.J ^ 2 : ℝ) : ℂ) • fun j => cr j (d.old z)‖
      ≤ Λ ^ 9 := by
  have h0 := B.Λ0
  have hJ := d.hJ
  have l0 := B.ℓ0 L
  have e (j) : side β (place d.l (d.J ^ 2) (d.old z)) j = ((d.J ^ 2 : ℝ) : ℂ) * cr j (d.old z)
      + β * (place d.l (d.J ^ 2) (d.old z)).1 j := rfl
  have hx (j) : ‖(β : ℂ) * (place d.l (d.J ^ 2) (d.old z)).1 j‖ ≤ Λ ^ 9 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hβ).trans (B.x_le L j)
  refine ⟨fun j => ?_, ?_⟩
  · have e2 : side β (place d.l (d.J ^ 2) (d.old z)) j - ((d.J ^ 2 * w₀ j : ℝ) : ℂ)
        = ((d.J ^ 2 : ℝ) : ℂ) * ((cr j (d.old z) - cr j z) + (cr j z - w₀ j))
          + β * (place d.l (d.J ^ 2) (d.old z)).1 j := by
      rw [e]; push_cast; ring
    have h1 := (norm_add_le (cr j (d.old z) - cr j z) (cr j z - w₀ j)).trans
      (add_le_add (B.r_shift' L j) (L.r j))
    have h2 : Λ ^ 9 ≤ d.J ^ 2 * ℓ / 32 := by
      have a1 := B.J_ge 15 (by norm_num)
      have a2 : d.J ≤ d.J ^ 2 := le_self_pow₀ B.J1 (by norm_num)
      have a3 := L.ℓ_le
      rw [div_le_iff₀ h0] at a3
      have a4 := B.num (c := 32) 5 (by norm_num)
      have a5 : 32 * Λ ^ 9 * Λ ≤ Λ ^ 15 := by
        calc 32 * Λ ^ 9 * Λ ≤ Λ ^ 5 * Λ ^ 9 * Λ := by gcongr
          _ = _ := by ring
      have a6 : 32 * Λ ^ 9 * Λ ≤ d.J ^ 2 * (ℓ * Λ) := by
        calc _ ≤ d.J ^ 2 * 1 := by linarith
          _ ≤ _ := by gcongr
      have a7 : 32 * Λ ^ 9 ≤ d.J ^ 2 * ℓ := by
        refine le_of_mul_le_mul_right ?_ h0; linarith
      linarith
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ d.J ^ 2)
    linarith [hx j]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [Pi.sub_apply, e, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    exact hx j

lemma Big.side_pos {β : ℝ} (hβ : |β| ≤ 1) :
    0 < (side β (place d.l (d.J ^ 2) (d.old z)) ⬝ᵥ side β (place d.l (d.J ^ 2) (d.old z))).re := by
  have hJ := d.hJ
  have l0 := B.ℓ0 L
  have e : (fun j => d.J ^ 2 * w₀ j) ⬝ᵥ (fun j => d.J ^ 2 * w₀ j) = (d.J ^ 2 * ℓ) ^ 2 := by
    rw [mul_pow, ← L.len, dot3, dot3]; ring
  have h := (B.side_near L hβ).1
  generalize side β (place d.l (d.J ^ 2) (d.old z)) = v at h ⊢
  exact lt_of_lt_of_le (by positivity) (near_real (by positivity) e h).1

omit B L in
lemma smooth_G_at (d : Data) {w : Phase}
    (p₁ : 0 < (side d.β₁ (place d.l (d.J ^ 2) w) ⬝ᵥ side d.β₁ (place d.l (d.J ^ 2) w)).re)
    (p₂ : 0 < (side d.β₂ (place d.l (d.J ^ 2) w) ⬝ᵥ side d.β₂ (place d.l (d.J ^ 2) w)).re) :
    ContDiffAt ℂ ∞ d.G w := by
  have h1 : ContDiffAt ℂ ∞ d.V (place d.l (d.J ^ 2) w) := contDiffAt_newtonV p₁ p₂
  have h2 : ContDiff ℂ ∞ (place d.l (d.J ^ 2)) :=
    ((bilB.contDiff.comp (uL.contDiff.const_smul (d.l : ℂ))).clm_apply
      (uL.contDiff.const_smul (d.l : ℂ))).prodMk (rL.contDiff.const_smul _)
  have h3 : ContDiffAt ℂ ∞ (fun z => d.V (place d.l (d.J ^ 2) z)) w :=
    ContDiffAt.comp (g := d.V) (f := place d.l (d.J ^ 2)) w h1 h2.contDiffAt
  have h5 : ContDiff ℂ ∞ fun z : Phase => ∑ i, cP i z ^ 2 := by fun_prop
  exact ((h5.contDiffAt.div_const _).add h3).div_const _

omit B L in
/-- Composition, stated so that the maps need not be unfolded. -/
lemma _root_.ThreeBody.KS.contDiffAt_comp' {f : Phase → Phase} {g : Phase → ℂ} {w z : Phase}
    (e : w = f z) (hg : ContDiffAt ℂ ∞ g w) (hf : ContDiffAt ℂ ∞ f z) :
    ContDiffAt ℂ ∞ (fun z => g (f z)) z := by
  subst e; exact hg.comp z hf

section
attribute [local irreducible] old side place G

lemma Big.smooth_G : ContDiffAt ℂ ∞ (fun z => d.G (d.old z)) z := by
  have p₁ := B.side_pos L (β := d.β₁) B.β₁
  have p₂ := B.side_pos L (β := d.β₂) B.β₂
  have h' : ContDiffAt ℂ ∞ d.old z := B.smooth_old L
  have h : ContDiffAt ℂ ∞ d.G (d.old z) := d.smooth_G_at p₁ p₂
  exact contDiffAt_comp' rfl h h'

end

lemma Big.smooth_X : ContDiffAt ℂ ∞ d.X z := by
  have h1 : ContDiff ℂ ∞ nn := by unfold nn; fun_prop
  have h2 := (B.smooth_S L).neg
  exact ((contDiffAt_const.mul h1.contDiffAt).mul
    ((h2.cexp.mul (contDiffAt_const.add (B.smooth_G L))).sub contDiffAt_const)).sub
    (contDiffAt_const.mul (h2.div_const 2).cexp)

omit B L in
lemma cP_old (j : Fin 3) : cP j (d.old z) = cP j (d.step₁ z) := cp_squeeze true _ _ _ _ _

section
attribute [local irreducible] old step₁ step₂ S S₀ G X V inv place side newtonV nn

set_option maxHeartbeats 1000000 in
/-- The exponent is the outer energy up to order `1 / J⁴`. -/
lemma Big.G_sub : ‖d.G (d.old z) - d.S z‖ ≤ Λ ^ 21 / d.J ^ 4 := by
  have h0 := B.Λ0
  have hJ := d.hJ
  have l0 := B.ℓ0 L
  have η0 := d.hη
  have g0 := add_nonneg B.g₁ B.g₂
  set y : C3 := ((d.J ^ 2 : ℝ) : ℂ) • fun j => cr j (d.old z) with hy
  have iy : inv y = ((d.J ^ 2 : ℝ) : ℂ)⁻¹ * inv (fun j => cr j (d.old z)) :=
    inv_smul (by positivity) _
  have hJc : (d.J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hηc : (d.η : ℂ) ≠ 0 := by exact_mod_cast η0.ne'
  have hνc : (d.ν : ℂ) ≠ 0 := by exact_mod_cast d.hν.ne'
  -- the two errors
  have split : d.G (d.old z) - d.S z
      = 4 * (d.aR (fun j => cr j (d.old z)) - d.aR fun j => cr j z)
        + 1 / (d.η : ℂ) * (-(d.g₁ : ℂ) * (inv (side d.β₁ (place d.l (d.J ^ 2) (d.old z))) - inv y)
          + -(d.g₂ : ℂ) * (inv (side d.β₂ (place d.l (d.J ^ 2) (d.old z))) - inv y)) := by
    rw [iy, G, S, aR, aR, aP, V, newtonV]
    simp only [cP_old, dotProduct, ← pow_two]
    push_cast
    field_simp
    ring
  have near1 := (B.near L (y := fun j => cr j (d.old z)) (B.r_shift' L)).1
  have e1 : ‖d.aR (fun j => cr j (d.old z)) - d.aR fun j => cr j z‖ ≤ Λ ^ 18 / d.J ^ 5 := by
    have h1 := inv_sub_le l0 L.len (B.near_self L).1 near1
    have h2 : ‖(fun j => cr j (d.old z)) - fun j => cr j z‖ ≤ Λ ^ 8 / d.J ^ 3 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr (B.r_shift L)
    have h3 : 48 / ℓ ^ 2 ≤ Λ ^ 8 := by
      have n := B.num (c := 48) 6 (by norm_num)
      have := B.ℓinv L
      calc 48 / ℓ ^ 2 = 48 * (1 / ℓ) ^ 2 := by ring
        _ ≤ Λ ^ 6 * Λ ^ 2 := by gcongr
        _ = _ := by ring
    rw [aR, aR, ← mul_sub, norm_mul, norm_neg]
    calc _ ≤ Λ ^ 2 / d.J ^ 2 * (Λ ^ 8 * (Λ ^ 8 / d.J ^ 3)) := by
          refine mul_le_mul B.coef (h1.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ = _ := by field_simp
  have lenJ : (fun j => d.J ^ 2 * w₀ j) ⬝ᵥ (fun j => d.J ^ 2 * w₀ j) = (d.J ^ 2 * ℓ) ^ 2 := by
    rw [mul_pow, ← L.len, dot3, dot3]; ring
  have nearJ (j) : ‖y j - ((d.J ^ 2 * w₀ j : ℝ) : ℂ)‖ ≤ d.J ^ 2 * ℓ / 16 := by
    have e : y j - ((d.J ^ 2 * w₀ j : ℝ) : ℂ) = ((d.J ^ 2 : ℝ) : ℂ) * (cr j (d.old z) - w₀ j) := by
      rw [hy, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (near1 j) (by positivity)
  have e2 {β : ℝ} (hβ : |β| ≤ 1) :
      ‖inv (side β (place d.l (d.J ^ 2) (d.old z))) - inv y‖ ≤ Λ ^ 17 / d.J ^ 4 := by
    obtain ⟨s1, s2⟩ := B.side_near L hβ
    have h1 := inv_sub_le (by positivity) lenJ nearJ s1
    have h3 : 48 / (d.J ^ 2 * ℓ) ^ 2 ≤ Λ ^ 8 / d.J ^ 4 := by
      have n := B.num (c := 48) 6 (by norm_num)
      have := B.ℓinv L
      calc 48 / (d.J ^ 2 * ℓ) ^ 2 = 48 * (1 / ℓ) ^ 2 / d.J ^ 4 := by field_simp
        _ ≤ Λ ^ 6 * Λ ^ 2 / d.J ^ 4 := by gcongr
        _ = _ := by ring
    calc _ ≤ Λ ^ 8 / d.J ^ 4 * Λ ^ 9 := h1.trans (mul_le_mul h3 s2 (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have e3 : ‖1 / (d.η : ℂ) * (-(d.g₁ : ℂ) * (inv (side d.β₁ (place d.l (d.J ^ 2) (d.old z))) - inv y)
      + -(d.g₂ : ℂ) * (inv (side d.β₂ (place d.l (d.J ^ 2) (d.old z))) - inv y))‖
      ≤ Λ ^ 19 / d.J ^ 4 := by
    have n1 : ‖(1 / (d.η : ℂ))‖ = 1 / d.η := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg η0.le]
    rw [norm_mul, n1]
    have t : ‖-(d.g₁ : ℂ) * (inv (side d.β₁ (place d.l (d.J ^ 2) (d.old z))) - inv y)
        + -(d.g₂ : ℂ) * (inv (side d.β₂ (place d.l (d.J ^ 2) (d.old z))) - inv y)‖
        ≤ Λ * (Λ ^ 17 / d.J ^ 4) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg B.g₁, Real.norm_of_nonneg B.g₂]
      have a1 := mul_le_mul_of_nonneg_left (e2 B.β₁) B.g₁
      have a2 := mul_le_mul_of_nonneg_left (e2 B.β₂) B.g₂
      have a3 := mul_le_mul_of_nonneg_right B.g_le (by positivity : 0 ≤ Λ ^ 17 / d.J ^ 4)
      linarith
    calc _ ≤ Λ * (Λ * (Λ ^ 17 / d.J ^ 4)) := mul_le_mul B.η_le t (norm_nonneg _) h0.le
      _ = _ := by ring
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  have f1 := B.absorb (c := 4) (by norm_num) 2 18 20 5 4 (by norm_num) (by norm_num) (by norm_num)
  have f2 := B.absorb (c := 1) (by norm_num) 0 19 20 4 4 (by norm_num) (by norm_num) le_rfl
  have f3 := B.absorb (c := 2) (by norm_num) 1 20 21 4 4 (by norm_num) (by norm_num) le_rfl
  linarith

lemma Big.nn_le : ‖(Real.pi : ℂ) * nn z‖ ≤ Λ ^ 6 := by
  have h0 := B.Λ0
  have n1 : ‖nn z‖ ≤ 4 * Λ ^ 2 := by
    rw [nn]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖cu i z ^ 2‖ ≤ Λ ^ 2 := fun i _ => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.u i) 2
    refine (Finset.sum_le_sum this).trans (le_of_eq (by simp))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have n2 := B.num (c := 4) 2 (by norm_num)
  calc Real.pi * ‖nn z‖ ≤ Λ ^ 2 * (Λ ^ 2 * Λ ^ 2) := by
        refine mul_le_mul (Real.pi_le_four.trans n2) (n1.trans ?_) (norm_nonneg _) (by positivity)
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The perturbation in the new variables.** -/
theorem Big.rest_le : ‖d.X z + d.ck - d.ck * d.S₀ z / 2‖ ≤ Λ ^ 32 / d.J ^ 4 := by
  have h0 := B.Λ0
  have hJ := d.hJ
  have sle := B.S_le L
  have θle := B.G_sub L
  have c2 := B.S_sub L
  rw [X]
  have N : ‖(Real.pi : ℂ) * nn z‖ ≤ Λ ^ 6 := B.nn_le L
  generalize d.S₀ z = s₀ at c2 ⊢
  generalize (Real.pi : ℂ) * nn z = n at N ⊢
  generalize d.S z = s at sle θle c2 ⊢
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d.G (d.old z) - s := ⟨_, rfl⟩
  rw [← hθ] at θle
  have s1 : ‖s‖ ≤ 1 := by
    simpa using sle.trans (B.small 9 2 0 (by norm_num) (by norm_num))
  have s2 : ‖s‖ ^ 2 ≤ Λ ^ 18 / d.J ^ 4 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) sle 2).trans (le_of_eq ?_)
    rw [div_pow, ← pow_mul, ← pow_mul]
  have θ1 : ‖θ‖ ≤ 1 := by
    simpa using θle.trans (B.small 21 4 0 (by norm_num) (by norm_num))
  have a1 := Complex.norm_exp_sub_one_sub_id_le (x := -s) (by rwa [norm_neg])
  rw [norm_neg] at a1
  have hh : ‖-s / 2‖ ≤ ‖s‖ / 2 := by rw [norm_div, norm_neg, Complex.norm_ofNat]
  have a2 := Complex.norm_exp_sub_one_sub_id_le (x := -s / 2) (by linarith)
  have a2' : ‖Complex.exp (-s / 2) - 1 - -s / 2‖ ≤ ‖s‖ ^ 2 := by
    refine a2.trans (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg s]) 2)
  set e₁ := Complex.exp (-s) - 1 - -s with he₁
  set e₂ := Complex.exp (-s / 2) - 1 - -s / 2 with he₂
  have E1 : Complex.exp (-s) = 1 - s + e₁ := by rw [he₁]; ring
  have E2 : Complex.exp (-s / 2) = 1 - s / 2 + e₂ := by rw [he₂]; ring
  have eG : d.G (d.old z) = s + θ := by rw [hθ]; ring
  have eX : n * (Complex.exp (-s) * (1 + d.G (d.old z)) - 1) - d.ck * Complex.exp (-s / 2) + d.ck
      - d.ck * s₀ / 2 = n * (-s ^ 2 + θ - s * θ + e₁ * (1 + (s + θ)))
        - d.ck * (e₂ - (s - s₀) / 2) := by
    rw [E1, E2, eG]; ring
  have I : ‖-s ^ 2 + θ - s * θ + e₁ * (1 + (s + θ))‖ ≤ 4 * ‖s‖ ^ 2 + 2 * ‖θ‖ := by
    have b1 : ‖s * θ‖ ≤ ‖θ‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) s1
    have b2 : ‖1 + (s + θ)‖ ≤ 3 := by
      have c1 := norm_add_le (1 : ℂ) (s + θ)
      have c2 := norm_add_le s θ
      rw [norm_one] at c1; linarith
    have b3 : ‖e₁ * (1 + (s + θ))‖ ≤ ‖s‖ ^ 2 * 3 := by
      rw [norm_mul]; exact mul_le_mul a1 b2 (norm_nonneg _) (by positivity)
    have b4 : ‖-s ^ 2‖ = ‖s‖ ^ 2 := by rw [norm_neg, norm_pow]
    have c1 := norm_add_le (-s ^ 2 + θ - s * θ) (e₁ * (1 + (s + θ)))
    have c2 := norm_sub_le (-s ^ 2 + θ) (s * θ)
    have c3 := norm_add_le (-s ^ 2) θ
    linarith
  have I' : 4 * ‖s‖ ^ 2 + 2 * ‖θ‖ ≤ Λ ^ 23 / d.J ^ 4 := by
    have f1 := B.absorb (c := 4) (by norm_num) 2 18 22 4 4 (by norm_num) (by norm_num) le_rfl
    have f2 := B.absorb (c := 2) (by norm_num) 1 21 22 4 4 (by norm_num) (by norm_num) le_rfl
    have f3 := B.absorb (c := 2) (by norm_num) 1 22 23 4 4 (by norm_num) (by norm_num) le_rfl
    linarith
  have K : ‖e₂ - (s - s₀) / 2‖ ≤ Λ ^ 19 / d.J ^ 4 := by
    have c1 := norm_sub_le e₂ ((s - s₀) / 2)
    rw [norm_div, Complex.norm_ofNat] at c1
    have f3 := B.absorb (c := 2) (by norm_num) 1 18 19 4 4 (by norm_num) (by norm_num) le_rfl
    have f4 : 0 ≤ Λ ^ 18 / d.J ^ 4 := by positivity
    linarith
  rw [eX]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul n, norm_mul (d.ck : ℂ), Complex.norm_real, Real.norm_eq_abs]
  have g1 := mul_le_mul N (I.trans I') (norm_nonneg _) (by positivity)
  have g2 := mul_le_mul B.ck_le K (norm_nonneg _) h0.le
  have f1 := B.absorb (c := 1) (by norm_num) 0 29 31 4 4 (by norm_num) (by norm_num) le_rfl
  have f2 := B.absorb (c := 1) (by norm_num) 0 20 31 4 4 (by norm_num) (by norm_num) le_rfl
  have f3 := B.absorb (c := 2) (by norm_num) 1 31 32 4 4 (by norm_num) (by norm_num) le_rfl
  have h1 : Λ ^ 6 * (Λ ^ 23 / d.J ^ 4) = Λ ^ 29 / d.J ^ 4 := by ring
  have h2 : Λ * (Λ ^ 19 / d.J ^ 4) = Λ ^ 20 / d.J ^ 4 := by ring
  linarith

end

end Data

end ThreeBody.KS

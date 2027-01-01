import ThreeBody.CircleAction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The phase space of the regularised problem and the circle action of the fast oscillator

A point of `Phase` consists of `u, U ∈ ℂ⁴` (Kustaanheimo–Stiefel variables of the close pair, with the
Hermitian norm on `ℂ⁸`) and `r, P ∈ ℂ³` (the distant body).  The bracket is canonical in `(u, U)`;
`{r, P} = σ`, which leaves room for a change of units in the slow variables.

`oscillator z = π (u·u + U·U)` generates the rotation of period `1` of `(u, U)`; it satisfies all
conditions of `CircleSymmetry`.
-/

open Set

open scoped ContDiff

namespace ThreeBody.KS

open FastPhase

abbrev Fast := EuclideanSpace ℂ (Fin 4 ⊕ Fin 4)
abbrev Slow := (Fin 3 → ℂ) × (Fin 3 → ℂ)
abbrev Phase := Fast × Slow

/-- Coordinates. -/
noncomputable def cu (i : Fin 4) : Phase →L[ℂ] ℂ :=
  (EuclideanSpace.proj (Sum.inl i)).comp (ContinuousLinearMap.fst ℂ Fast Slow)
noncomputable def cU (i : Fin 4) : Phase →L[ℂ] ℂ :=
  (EuclideanSpace.proj (Sum.inr i)).comp (ContinuousLinearMap.fst ℂ Fast Slow)

lemma cu_apply (i : Fin 4) (z : Phase) : cu i z = z.1 (Sum.inl i) := rfl
lemma cU_apply (i : Fin 4) (z : Phase) : cU i z = z.1 (Sum.inr i) := rfl

lemma clm_smul (c : ℂ) (f : Phase →L[ℂ] Phase) (z : Phase) : (c • f) z = c • f z := rfl

/-- Basis vectors. -/
noncomputable def eu (i : Fin 4) : Phase := (EuclideanSpace.single (Sum.inl i) 1, 0)
noncomputable def eU (i : Fin 4) : Phase := (EuclideanSpace.single (Sum.inr i) 1, 0)
def er (j : Fin 3) : Phase := (0, (Pi.single j 1, 0))
def eP (j : Fin 3) : Phase := (0, (0, Pi.single j 1))

@[simp] lemma cu_eu (i j : Fin 4) : cu i (eu j) = if i = j then 1 else 0 := by
  simp [cu_apply, eu]
@[simp] lemma cu_eU (i j : Fin 4) : cu i (eU j) = 0 := by simp [cu_apply, eU]
@[simp] lemma cU_eu (i j : Fin 4) : cU i (eu j) = 0 := by simp [cU_apply, eu]
@[simp] lemma cU_eU (i j : Fin 4) : cU i (eU j) = if i = j then 1 else 0 := by
  simp [cU_apply, eU]
@[simp] lemma cu_er (i : Fin 4) (j : Fin 3) : cu i (er j) = 0 := by simp [cu_apply, er]
@[simp] lemma cU_er (i : Fin 4) (j : Fin 3) : cU i (er j) = 0 := by simp [cU_apply, er]
@[simp] lemma cu_eP (i : Fin 4) (j : Fin 3) : cu i (eP j) = 0 := by simp [cu_apply, eP]
@[simp] lemma cU_eP (i : Fin 4) (j : Fin 3) : cU i (eP j) = 0 := by simp [cU_apply, eP]

noncomputable def cr (j : Fin 3) : Phase →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℂ _ _).comp
    (ContinuousLinearMap.snd ℂ Fast Slow))
noncomputable def cP (j : Fin 3) : Phase →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℂ _ _).comp
    (ContinuousLinearMap.snd ℂ Fast Slow))

lemma cr_apply (j : Fin 3) (z : Phase) : cr j z = z.2.1 j := rfl
lemma cP_apply (j : Fin 3) (z : Phase) : cP j z = z.2.2 j := rfl
@[simp] lemma cr_eu (j : Fin 3) (i : Fin 4) : cr j (eu i) = 0 := by simp [cr_apply, eu]
@[simp] lemma cr_eU (j : Fin 3) (i : Fin 4) : cr j (eU i) = 0 := by simp [cr_apply, eU]
@[simp] lemma cP_eu (j : Fin 3) (i : Fin 4) : cP j (eu i) = 0 := by simp [cP_apply, eu]
@[simp] lemma cP_eU (j : Fin 3) (i : Fin 4) : cP j (eU i) = 0 := by simp [cP_apply, eU]
@[simp] lemma cr_er (i j : Fin 3) : cr i (er j) = if i = j then 1 else 0 := by
  simp [cr_apply, er, Pi.single_apply]
@[simp] lemma cr_eP (i j : Fin 3) : cr i (eP j) = 0 := by simp [cr_apply, eP]
@[simp] lemma cP_er (i j : Fin 3) : cP i (er j) = 0 := by simp [cP_apply, er]
@[simp] lemma cP_eP (i j : Fin 3) : cP i (eP j) = if i = j then 1 else 0 := by
  simp [cP_apply, eP, Pi.single_apply]

/-- Evaluation of a covector. -/
noncomputable abbrev at' (v : Phase) : (Phase →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ v

/-- The bracket: canonical in `(u, U)`, and `{r, P} = σ`. -/
noncomputable def jay (σ : ℂ) : (Phase →L[ℂ] ℂ) →L[ℂ] Phase :=
  ∑ i, ((at' (eU i)).smulRight (eu i) - (at' (eu i)).smulRight (eU i))
    + σ • ∑ j, ((at' (eP j)).smulRight (er j) - (at' (er j)).smulRight (eP j))

lemma jay_apply (σ : ℂ) (b : Phase →L[ℂ] ℂ) :
    jay σ b = ∑ i, (b (eU i) • eu i - b (eu i) • eU i)
      + σ • ∑ j, (b (eP j) • er j - b (er j) • eP j) := by
  simp [jay]

noncomputable def poisson (σ : ℂ) : Poisson Phase where
  𝕁 := jay σ
  skew a b := by
    simp only [jay_apply, map_add, map_smul, map_sum, map_sub, smul_eq_mul, neg_add, ← mul_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · congr 1; exact Finset.sum_congr rfl fun i _ => by ring

/-- The complex structure of the fast plane: `(u, U) ↦ (-U, u)`. -/
noncomputable def rotJ : Phase →L[ℂ] Phase :=
  ∑ i, ((cu i).smulRight (eU i) - (cU i).smulRight (eu i))

lemma rotJ_apply (z : Phase) : rotJ z = ∑ i, (cu i z • eU i - cU i z • eu i) := by simp [rotJ]

@[simp] lemma rotJ_eu (i : Fin 4) : rotJ (eu i) = eU i := by simp [rotJ_apply]
@[simp] lemma rotJ_eU (i : Fin 4) : rotJ (eU i) = -eu i := by simp [rotJ_apply]
@[simp] lemma rotJ_er (j : Fin 3) : rotJ (er j) = 0 := by simp [rotJ_apply]
@[simp] lemma rotJ_eP (j : Fin 3) : rotJ (eP j) = 0 := by simp [rotJ_apply]

@[simp] lemma cu_rotJ (i : Fin 4) (z : Phase) : cu i (rotJ z) = -cU i z := by
  simp [rotJ_apply, map_sum]
@[simp] lemma cU_rotJ (i : Fin 4) (z : Phase) : cU i (rotJ z) = cu i z := by
  simp [rotJ_apply, map_sum]
@[simp] lemma rotJ_snd (z : Phase) : (rotJ z).2 = 0 := by
  simp [rotJ_apply, Prod.snd_sum, eu, eU]

lemma phase_ext {z w : Phase} (h1 : ∀ i, cu i z = cu i w) (h2 : ∀ i, cU i z = cU i w)
    (h3 : z.2 = w.2) : z = w := by
  refine Prod.ext ?_ h3
  ext k
  rcases k with i | i
  · exact h1 i
  · exact h2 i

lemma rotJ_cube (z : Phase) : rotJ (rotJ (rotJ z)) = -rotJ z :=
  phase_ext (by simp) (by simp) (by simp)

/-- The rotation by the angle `2 π s`. -/
noncomputable def turn (s : ℝ) : Phase →L[ℂ] Phase :=
  ContinuousLinearMap.id ℂ Phase + (Real.sin (2 * Real.pi * s) : ℂ) • rotJ
    + (1 - (Real.cos (2 * Real.pi * s) : ℂ)) • rotJ.comp rotJ

lemma turn_apply (s : ℝ) (z : Phase) : turn s z = z + (Real.sin (2 * Real.pi * s) : ℂ) • rotJ z
    + (1 - (Real.cos (2 * Real.pi * s) : ℂ)) • rotJ (rotJ z) := rfl

lemma cu_turn (s : ℝ) (i : Fin 4) (z : Phase) : cu i (turn s z)
    = (Real.cos (2 * Real.pi * s) : ℂ) * cu i z - (Real.sin (2 * Real.pi * s) : ℂ) * cU i z := by
  simp only [turn_apply, map_add, map_smul, cu_rotJ, cU_rotJ, smul_eq_mul]; ring

lemma cU_turn (s : ℝ) (i : Fin 4) (z : Phase) : cU i (turn s z)
    = (Real.sin (2 * Real.pi * s) : ℂ) * cu i z + (Real.cos (2 * Real.pi * s) : ℂ) * cU i z := by
  simp only [turn_apply, map_add, map_smul, cu_rotJ, cU_rotJ, smul_eq_mul]; ring

lemma turn_snd (s : ℝ) (z : Phase) : (turn s z).2 = z.2 := by simp [turn_apply]

lemma norm_rotation (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (a b : ℂ) :
    ‖(c : ℂ) * a - s * b‖ ^ 2 + ‖(s : ℂ) * a + c * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * h

lemma norm_turn_fst (s : ℝ) (z : Phase) : ‖(turn s z).1‖ = ‖z.1‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := cu_turn s i z
  have h2 := cU_turn s i z
  simp only [cu_apply, cU_apply] at h1 h2
  rw [h1, h2]
  exact norm_rotation _ _ (Real.cos_sq_add_sin_sq _) _ _

lemma norm_turn (s : ℝ) (z : Phase) : ‖turn s z‖ = ‖z‖ := by
  change max ‖(turn s z).1‖ ‖(turn s z).2‖ = max ‖z.1‖ ‖z.2‖
  rw [norm_turn_fst, turn_snd]

lemma turn_neg_turn (s : ℝ) (z : Phase) : turn (-s) (turn s z) = z := by
  have h : (Real.cos (2 * Real.pi * s) : ℂ) ^ 2 + (Real.sin (2 * Real.pi * s) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq _
  refine phase_ext (fun i => ?_) (fun i => ?_) (by simp only [turn_snd])
  · simp only [cu_turn, cU_turn, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    linear_combination (cu i z) * h
  · simp only [cu_turn, cU_turn, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    linear_combination (cU i z) * h

/-- The circle action. -/
noncomputable def circle : Circle Phase where
  Φ := turn
  A := (2 * Real.pi : ℂ) • rotJ
  cont := by unfold turn; fun_prop
  zero := ContinuousLinearMap.ext fun z => by simp [turn_apply]
  one := ContinuousLinearMap.ext fun z => by simp [turn_apply]
  deriv z s := by
    have hl : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have h1 := (hl.sin.ofReal_comp.smul_const (rotJ z)).const_add z
    have h2 := (hl.cos.ofReal_comp.const_sub 1).smul_const (rotJ (rotJ z))
    refine (h1.add h2).congr_deriv ?_
    rw [turn_apply]
    simp only [clm_smul, map_add, map_smul, rotJ_cube]
    push_cast
    module
  comm z s := by
    simp only [turn_apply, clm_smul, map_add, map_smul]
    module

/-- The fast oscillator. -/
noncomputable def oscillator (z : Phase) : ℂ := Real.pi * ∑ i, (cu i z ^ 2 + cU i z ^ 2)

lemma hasFDerivAt_oscillator (z : Phase) : HasFDerivAt oscillator
    ((Real.pi : ℂ) • ∑ i, ((2 * cu i z) • cu i + (2 * cU i z) • cU i)) z := by
  refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun i _ => ?_) _
  refine (((cu i).hasFDerivAt.pow 2).add ((cU i).hasFDerivAt.pow 2)).congr_fderiv ?_
  simp

/-- `𝕁 (b ∘ J) = - J (𝕁 b)`: the rotation is symplectic. -/
lemma jay_comp_rotJ (σ : ℂ) (b : Phase →L[ℂ] ℂ) : jay σ (b.comp rotJ) = -rotJ (jay σ b) := by
  simp only [jay_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, map_sum, map_sub,
    rotJ_eu, rotJ_eU, rotJ_er, rotJ_eP, map_zero, map_neg, zero_smul, smul_zero, sub_zero,
    Finset.sum_const_zero, add_zero, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by module

lemma jay_comp_turn (σ : ℂ) (b : Phase →L[ℂ] ℂ) (s : ℝ) :
    jay σ (b.comp (turn s)) = turn (-s) (jay σ b) := by
  have e : b.comp (turn s) = b + (Real.sin (2 * Real.pi * s) : ℂ) • b.comp rotJ
      + (1 - (Real.cos (2 * Real.pi * s) : ℂ)) • (b.comp rotJ).comp rotJ := by
    ext z <;> simp [turn_apply]
  rw [e, map_add, map_add, map_smul, map_smul, jay_comp_rotJ, jay_comp_rotJ, jay_comp_rotJ,
    turn_apply]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, map_neg]
  module

/-- **The fast oscillator generates a symplectic circle action by isometries.**  The only condition on
the domains is invariance under the rotation. -/
theorem circleSymmetry (σ : ℂ) {D : Dom Phase} {K : ℝ → Set Phase} (he : D.e = 0)
    (hU : ∀ z ∈ D.U, ∀ s, turn s z ∈ D.U) (hK : ∀ r, ∀ z ∈ K r, ∀ s, turn s z ∈ K r) :
    CircleSymmetry D (poisson σ) K circle oscillator where
  e_zero := he
  invU z s := ⟨fun h => by
    have h' : turn (-s) (turn s z) ∈ D.U := hU _ h (-s)
    rwa [turn_neg_turn] at h', fun h => hU z h s⟩
  invK := hK
  ham_le b s := by
    change ‖jay σ (b.comp (turn s))‖ ≤ ‖jay σ b‖
    rw [jay_comp_turn, norm_turn]
  smooth := by unfold oscillator; fun_prop
  generates z := by
    rw [(hasFDerivAt_oscillator z).fderiv]
    change jay σ _ = -((2 * Real.pi : ℂ) • rotJ) z
    have h1 (i) : ((Real.pi : ℂ) • ∑ i, ((2 * cu i z) • cu i + (2 * cU i z) • cU i)) (eu i)
        = 2 * Real.pi * cu i z := by simp; ring
    have h2 (i) : ((Real.pi : ℂ) • ∑ i, ((2 * cu i z) • cu i + (2 * cU i z) • cU i)) (eU i)
        = 2 * Real.pi * cU i z := by simp; ring
    have h3 (j) : ((Real.pi : ℂ) • ∑ i, ((2 * cu i z) • cu i + (2 * cU i z) • cU i)) (er j)
        = 0 := by simp
    have h4 (j) : ((Real.pi : ℂ) • ∑ i, ((2 * cu i z) • cu i + (2 * cU i z) • cU i)) (eP j)
        = 0 := by simp
    rw [jay_apply]
    simp only [h1, h2, h3, h4, zero_smul, sub_zero, Finset.sum_const_zero, smul_zero, add_zero]
    rw [clm_smul, rotJ_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by module

/-- Sets given by a condition on `|(u, U)|` and on the slow variables are invariant. -/
lemma turn_mem_prod {I : Set ℝ} {Ω : Set Slow} {z : Phase} (hz : ‖z.1‖ ∈ I ∧ z.2 ∈ Ω) (s : ℝ) :
    ‖(turn s z).1‖ ∈ I ∧ (turn s z).2 ∈ Ω := by
  rwa [norm_turn_fst, turn_snd]

end ThreeBody.KS

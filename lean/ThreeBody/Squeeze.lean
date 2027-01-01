import ThreeBody.KSPhase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Symplectic squeezing of the fast variables, controlled by a slow quantity

Let `a` be a function of half of the slow variables (of `P`, or of `r`).  The map
`u ↦ e^{-a} u`, `U ↦ e^{a} U`, with a shift of the conjugate slow variables by `σ (u·U) ∇a`, is
symplectic, with an explicit inverse.  It changes the frequency of the fast oscillator to one that
depends on the slow variables, and no flow of the slow system is needed.
-/

open Set

namespace ThreeBody.KS

open FastPhase

/-- The slow variables on which the generator depends: `P` for `true`, `r` for `false`. -/
noncomputable def cp : Bool → Fin 3 → Phase →L[ℂ] ℂ
  | true => cP
  | false => cr
/-- The conjugate variables. -/
noncomputable def cq : Bool → Fin 3 → Phase →L[ℂ] ℂ
  | true => cr
  | false => cP
noncomputable def ep : Bool → Fin 3 → Phase
  | true => eP
  | false => er
noncomputable def eq' : Bool → Fin 3 → Phase
  | true => er
  | false => eP
def sg (s : Bool) (σ : ℂ) : ℂ := if s then σ else -σ

variable (s : Bool)

@[simp] lemma cu_ep (i : Fin 4) (j : Fin 3) : cu i (ep s j) = 0 := by cases s <;> simp [ep]
@[simp] lemma cu_eq (i : Fin 4) (j : Fin 3) : cu i (eq' s j) = 0 := by cases s <;> simp [eq']
@[simp] lemma cU_ep (i : Fin 4) (j : Fin 3) : cU i (ep s j) = 0 := by cases s <;> simp [ep]
@[simp] lemma cU_eq (i : Fin 4) (j : Fin 3) : cU i (eq' s j) = 0 := by cases s <;> simp [eq']
@[simp] lemma cp_eu (j : Fin 3) (i : Fin 4) : cp s j (eu i) = 0 := by cases s <;> simp [cp]
@[simp] lemma cp_eU (j : Fin 3) (i : Fin 4) : cp s j (eU i) = 0 := by cases s <;> simp [cp]
@[simp] lemma cq_eu (j : Fin 3) (i : Fin 4) : cq s j (eu i) = 0 := by cases s <;> simp [cq]
@[simp] lemma cq_eU (j : Fin 3) (i : Fin 4) : cq s j (eU i) = 0 := by cases s <;> simp [cq]
@[simp] lemma cp_ep (i j : Fin 3) : cp s i (ep s j) = if i = j then 1 else 0 := by
  cases s <;> simp [cp, ep]
@[simp] lemma cp_eq (i j : Fin 3) : cp s i (eq' s j) = 0 := by cases s <;> simp [cp, eq']
@[simp] lemma cq_ep (i j : Fin 3) : cq s i (ep s j) = 0 := by cases s <;> simp [cq, ep]
@[simp] lemma cq_eq (i j : Fin 3) : cq s i (eq' s j) = if i = j then 1 else 0 := by
  cases s <;> simp [cq, eq']

lemma phase_ext' {z w : Phase} (h1 : ∀ i, cu i z = cu i w) (h2 : ∀ i, cU i z = cU i w)
    (h3 : ∀ j, cp s j z = cp s j w) (h4 : ∀ j, cq s j z = cq s j w) : z = w := by
  refine phase_ext h1 h2 ?_
  cases s
  · exact Prod.ext (funext h3) (funext h4)
  · exact Prod.ext (funext h4) (funext h3)

lemma jay_sg (σ : ℂ) (b : Phase →L[ℂ] ℂ) :
    jay σ b = ∑ i, (b (eU i) • eu i - b (eu i) • eU i)
      + sg s σ • ∑ j, (b (ep s j) • eq' s j - b (eq' s j) • ep s j) := by
  rw [jay_apply]
  cases s
  · simp only [sg, ep, eq', Bool.false_eq_true, ite_false, neg_smul, ← smul_neg,
      ← Finset.sum_neg_distrib, neg_sub]
  · simp [sg, ep, eq']

lemma expand (b : Phase →L[ℂ] ℂ) (z : Phase) :
    b z = ∑ i, (cu i z * b (eu i) + cU i z * b (eU i))
      + ∑ j, (cp s j z * b (ep s j) + cq s j z * b (eq' s j)) := by
  have h : z = ∑ i, (cu i z • eu i + cU i z • eU i)
      + ∑ j, (cp s j z • ep s j + cq s j z • eq' s j) :=
    phase_ext' s (by simp) (by simp) (by simp) (by simp)
  conv_lhs => rw [h]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

/-- The dilation charge `u · U`. -/
noncomputable def charge (z : Phase) : ℂ := ∑ i, cu i z * cU i z

/-- The squeezing map with generator `a` (depending on the variables `cp s`) with gradient `g`. -/
noncomputable def squeeze (σ : ℂ) (a : (Fin 3 → ℂ) → ℂ) (g : (Fin 3 → ℂ) → Fin 3 → ℂ) (z : Phase) :
    Phase :=
  ∑ i, ((Complex.exp (-a (fun j => cp s j z)) * cu i z) • eu i
      + (Complex.exp (a (fun j => cp s j z)) * cU i z) • eU i)
    + ∑ j, (cp s j z • ep s j
      + (cq s j z - sg s σ * (charge z * g (fun j => cp s j z) j)) • eq' s j)

section

variable (σ : ℂ) (a : (Fin 3 → ℂ) → ℂ) (g : (Fin 3 → ℂ) → Fin 3 → ℂ) (z : Phase)

@[simp] lemma cu_squeeze (i : Fin 4) : cu i (squeeze s σ a g z)
    = Complex.exp (-a (fun j => cp s j z)) * cu i z := by simp [squeeze]
@[simp] lemma cU_squeeze (i : Fin 4) : cU i (squeeze s σ a g z)
    = Complex.exp (a (fun j => cp s j z)) * cU i z := by simp [squeeze]
@[simp] lemma cp_squeeze (j : Fin 3) : cp s j (squeeze s σ a g z) = cp s j z := by simp [squeeze]
@[simp] lemma cq_squeeze (j : Fin 3) : cq s j (squeeze s σ a g z)
    = cq s j z - sg s σ * (charge z * g (fun j => cp s j z) j) := by simp [squeeze]

@[simp] lemma charge_squeeze : charge (squeeze s σ a g z) = charge z := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Complex.exp (-a (fun j => cp s j z)) * Complex.exp (a (fun j => cp s j z)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [cu_squeeze, cU_squeeze]
  linear_combination (cu i z * cU i z) * h

/-- The inverse is the squeezing map of `-a`. -/
lemma squeeze_squeeze : squeeze s σ (fun p => -a p) (fun p j => -g p j) (squeeze s σ a g z) = z := by
  refine phase_ext' s (fun i => ?_) (fun i => ?_) (fun j => ?_) fun j => ?_
  · simp only [cu_squeeze, cp_squeeze, neg_neg, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, one_mul]
  · simp only [cU_squeeze, cp_squeeze, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
  · simp only [cp_squeeze]
  · simp only [cq_squeeze, cp_squeeze, charge_squeeze]; ring

end

lemma jay_coords (σ : ℂ) (b : Phase →L[ℂ] ℂ) : (∀ i, cu i (jay σ b) = b (eU i)) ∧
    (∀ i, cU i (jay σ b) = -b (eu i)) ∧ (∀ j, cp s j (jay σ b) = -(sg s σ * b (eq' s j))) ∧
    ∀ j, cq s j (jay σ b) = sg s σ * b (ep s j) := by
  rw [jay_sg s]
  exact ⟨by simp, by simp, by simp, by simp⟩

/-- The linear algebra behind the next theorem. -/
lemma squeeze_algebra (σ : ℂ) (ℓ : Phase →L[ℂ] ℂ) {D : Phase →L[ℂ] Phase} {E F : ℂ}
    {x y : Fin 4 → ℂ} {g : Fin 3 → ℂ} {h : Fin 3 → Fin 3 → ℂ} (EF : E * F = 1)
    (hh : ∀ i j, h i j = h j i)
    (c1 : ∀ w i, cu i (D w) = E * (cu i w - x i * ∑ j, g j * cp s j w))
    (c2 : ∀ w i, cU i (D w) = F * (cU i w + y i * ∑ j, g j * cp s j w))
    (c3 : ∀ w j, cp s j (D w) = cp s j w)
    (c4 : ∀ w j, cq s j (D w) = cq s j w - sg s σ * ((∑ i, x i * y i) * ∑ k, h j k * cp s k w
      + (∑ i, (x i * cU i w + y i * cu i w)) * g j)) :
    D (jay σ (ℓ.comp D)) = jay σ ℓ := by
  obtain ⟨j1, j2, j3, j4⟩ := jay_coords s σ (ℓ.comp D)
  obtain ⟨k1, k2, k3, k4⟩ := jay_coords s σ ℓ
  have v1 (i) : ℓ (D (eU i)) = F * ℓ (eU i) - sg s σ * x i * ∑ j, g j * ℓ (eq' s j) := by
    rw [expand s ℓ]
    simp only [c1, c2, c3, c4, cu_eU, cU_eU, cp_eU, cq_eU]
    simp [Finset.mul_sum, Finset.sum_neg_distrib, sub_eq_add_neg]
    exact Finset.sum_congr rfl fun j _ => by ring
  have v2 (i) : ℓ (D (eu i)) = E * ℓ (eu i) - sg s σ * y i * ∑ j, g j * ℓ (eq' s j) := by
    rw [expand s ℓ]
    simp only [c1, c2, c3, c4, cu_eu, cU_eu, cp_eu, cq_eu]
    simp [Finset.mul_sum, Finset.sum_neg_distrib, sub_eq_add_neg]
    exact Finset.sum_congr rfl fun j _ => by ring
  have v3 (j) : ℓ (D (eq' s j)) = ℓ (eq' s j) := by
    rw [expand s ℓ]
    simp only [c1, c2, c3, c4, cu_eq, cU_eq, cp_eq, cq_eq]
    simp
  have v4 (j) : ℓ (D (ep s j)) = ℓ (ep s j)
      + g j * ∑ i, (F * y i * ℓ (eU i) - E * x i * ℓ (eu i))
      - sg s σ * (∑ i, x i * y i) * ∑ k, h j k * ℓ (eq' s k) := by
    rw [expand s ℓ]
    simp only [c1, c2, c3, c4, cu_ep, cU_ep, cp_ep, cq_ep]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases j <;> simp [hh 1 0, hh 2 0, hh 2 1] <;> ring
  refine phase_ext' s (fun i => ?_) (fun i => ?_) (fun j => ?_) fun j => ?_
  · simp only [c1, j1, j3, k1, ContinuousLinearMap.comp_apply, v1, v3]
    have e : ∑ j, g j * -(sg s σ * ℓ (eq' s j)) = -(sg s σ * ∑ j, g j * ℓ (eq' s j)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]; linear_combination ℓ (eU i) * EF
  · simp only [c2, j2, j3, k2, ContinuousLinearMap.comp_apply, v2, v3]
    have e : ∑ j, g j * -(sg s σ * ℓ (eq' s j)) = -(sg s σ * ∑ j, g j * ℓ (eq' s j)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]; linear_combination (-ℓ (eu i)) * EF
  · simp only [c3, j3, k3, ContinuousLinearMap.comp_apply, v3]
  · simp only [c4, j1, j2, j3, j4, k4, ContinuousLinearMap.comp_apply, v1, v2, v3, v4]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    ring

/-- **The squeezing map is symplectic.** -/
theorem squeeze_symplectic (σ : ℂ) {a : (Fin 3 → ℂ) → ℂ} {g : (Fin 3 → ℂ) → Fin 3 → ℂ} {z : Phase}
    {h : Fin 3 → Fin 3 → ℂ} (hh : ∀ i j, h i j = h j i)
    (da : HasFDerivAt a (∑ j, g (fun j => cp s j z) j • ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin 3 => ℂ) j) (fun j => cp s j z))
    (dg : ∀ i, HasFDerivAt (fun p => g p i) (∑ j, h i j • ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin 3 => ℂ) j) (fun j => cp s j z)) :
    ∃ D : Phase →L[ℂ] Phase, HasFDerivAt (squeeze s σ a g) D z ∧
      ∀ ℓ : Phase →L[ℂ] ℂ, D (jay σ (ℓ.comp D)) = jay σ ℓ := by
  set p : Phase →L[ℂ] (Fin 3 → ℂ) := ContinuousLinearMap.pi (cp s) with hp
  have hpz : p z = fun j => cp s j z := rfl
  have d1 : HasFDerivAt (fun z => a (fun j => cp s j z)) (∑ j, g (p z) j • cp s j) z := by
    refine (HasFDerivAt.comp z (g := a) (f := p) da p.hasFDerivAt).congr_fderiv ?_
    ext w <;> simp [hp]
  have d2 (i) : HasFDerivAt (fun z => g (fun j => cp s j z) i) (∑ j, h i j • cp s j) z := by
    refine (HasFDerivAt.comp z (g := fun p => g p i) (f := p) (dg i) p.hasFDerivAt).congr_fderiv ?_
    ext w <;> simp [hp]
  have d3 : HasFDerivAt charge (∑ i, (cu i z • cU i + cU i z • cu i)) z :=
    HasFDerivAt.fun_sum fun i _ => (cu i).hasFDerivAt.mul (cU i).hasFDerivAt
  have e1 := d1.fun_neg.cexp
  have e2 := d1.cexp
  have hD := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((e1.mul (cu i).hasFDerivAt).smul_const (eu i)).add
        ((e2.mul (cU i).hasFDerivAt).smul_const (eU i))).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((cp s j).hasFDerivAt.smul_const (ep s j)).add
        (((cq s j).hasFDerivAt.sub ((d3.mul (d2 j)).const_mul (sg s σ))).smul_const (eq' s j)))
  refine ⟨_, hD, fun ℓ => ?_⟩
  have pz : p z = fun j => cp s j z := rfl
  refine squeeze_algebra s σ ℓ (E := Complex.exp (-a (p z))) (F := Complex.exp (a (p z)))
    (x := fun i => cu i z) (y := fun i => cU i z) (g := g (p z)) (h := h)
    (by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]) hh
    (fun w i => ?_) (fun w i => ?_) (fun w j => ?_) fun w j => ?_
  · simp [pz, Finset.mul_sum]; simp only [Fin.sum_univ_three]; ring
  · simp [pz, Finset.mul_sum]; simp only [Fin.sum_univ_three]; ring
  · simp
  · simp [pz, charge]; ring

/-- Composition of symplectic derivatives. -/
lemma symplectic_comp {σ : ℂ} {D₁ D₂ : Phase →L[ℂ] Phase}
    (h1 : ∀ ℓ : Phase →L[ℂ] ℂ, D₁ (jay σ (ℓ.comp D₁)) = jay σ ℓ)
    (h2 : ∀ ℓ : Phase →L[ℂ] ℂ, D₂ (jay σ (ℓ.comp D₂)) = jay σ ℓ) (ℓ : Phase →L[ℂ] ℂ) :
    (D₂.comp D₁) (jay σ (ℓ.comp (D₂.comp D₁))) = jay σ ℓ := by
  rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_apply, h1, h2]

/-- A symplectic map carries the solutions of Hamilton's equations for `H ∘ Φ` to those for `H`. -/
lemma transport {σ : ℂ} {K H : Phase → ℂ} {Φ : Phase → Phase} {D : Phase →L[ℂ] Phase} {γ : ℝ → Phase}
    {t : ℝ} (hΦ : HasFDerivAt Φ D (γ t)) (symp : ∀ ℓ : Phase →L[ℂ] ℂ, D (jay σ (ℓ.comp D)) = jay σ ℓ)
    (e : K = H ∘ Φ) (hH : DifferentiableAt ℂ H (Φ (γ t)))
    (hγ : HasDerivAt γ (jay σ (fderiv ℂ K (γ t))) t) :
    HasDerivAt (fun t => Φ (γ t)) (jay σ (fderiv ℂ H (Φ (γ t)))) t := by
  have h1 : fderiv ℂ K (γ t) = (fderiv ℂ H (Φ (γ t))).comp D := by
    rw [e]; exact (hH.hasFDerivAt.comp (γ t) hΦ).fderiv
  have h2 := (hΦ.restrictScalars ℝ).comp_hasDerivAt t hγ
  rw [h1] at h2
  refine h2.congr_deriv ?_
  change D (jay σ ((fderiv ℂ H (Φ (γ t))).comp D)) = _
  rw [symp]

/-- On the zero level a positive factor of the Hamiltonian only changes the time. -/
lemma jay_mul_of_zero {σ : ℂ} {f H : Phase → ℂ} {z : Phase} (hf : DifferentiableAt ℂ f z)
    (hH : DifferentiableAt ℂ H z) (h0 : H z = 0) :
    jay σ (fderiv ℂ (fun w => f w * H w) z) = f z • jay σ (fderiv ℂ H z) := by
  have h : fderiv ℂ (fun w => f w * H w) z = _ := (hf.hasFDerivAt.mul hH.hasFDerivAt).fderiv
  have h' : fderiv ℂ (fun w => f w * H w) z = f z • fderiv ℂ H z :=
    ContinuousLinearMap.ext fun v => by rw [h, h0]; simp
  rw [h', map_smul]

end ThreeBody.KS

import ThreeBody.KSPhase
import ThreeBody.KSRegular

/-!
# The regularised equations are Hamilton's equations

A close pair (relative position `x`, momentum `p`) and a distant body (position `r`, momentum `P`)
with the energy `|p|²/(2μ) - k/|x| + |P|²/(2ν) + V(x, r) = -η`.  Put `x = ks u`, `u = l ũ`,
`U = Ũ / l`, `r = A r̃`, `P = B P̃`, where `8 μ η l⁴ = 1`, and multiply the energy by
`8 π μ l² |x|`.  The result is `oscillator + pert`, and every collision-free motion of the pair becomes
a solution of Hamilton's equations for this function, on its zero level.
-/

open Set Matrix

namespace ThreeBody.KS

/-- `bil` as a continuous bilinear map. -/
noncomputable def bilB : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℂ (bil : (Fin 4 → ℂ) → (Fin 4 → ℂ) → Fin 3 → ℂ)
      (fun u v w => by ext i; fin_cases i <;> simp [bil] <;> ring)
      (fun c u v => by ext i; fin_cases i <;> simp [bil] <;> ring)
      (fun u v w => by ext i; fin_cases i <;> simp [bil] <;> ring)
      (fun c u v => by ext i; fin_cases i <;> simp [bil] <;> ring))

lemma bilB_apply (u v : Fin 4 → ℂ) : bilB u v = bil u v := rfl

noncomputable def uL : Phase →L[ℂ] (Fin 4 → ℂ) := ContinuousLinearMap.pi cu
noncomputable def rL : Phase →L[ℂ] (Fin 3 → ℂ) := ContinuousLinearMap.pi cr

/-- The position `(x, r)` in the original variables. -/
noncomputable def place (l A : ℝ) (z : Phase) : Slow :=
  (bil ((l : ℂ) • uL z) ((l : ℂ) • uL z), (A : ℂ) • rL z)

/-- The perturbation of the oscillator. -/
noncomputable def pert (l A B μ ν k : ℝ) (V : Slow → ℂ) (z : Phase) : ℂ :=
  (8 * Real.pi * μ * l ^ 2 : ℂ) * ((l ^ 2 * ∑ i, cu i z ^ 2)
    * (B ^ 2 / (2 * ν) * ∑ j, cP j z ^ 2 + V (place l A z)) - k)

lemma hasFDerivAt_place (l A : ℝ) (z : Phase) : ∃ L : Phase →L[ℂ] Slow,
    HasFDerivAt (place l A) L z ∧
    ∀ v, L v = ((2 * l ^ 2 : ℂ) • bil (uL z) (uL v), (A : ℂ) • rL v) := by
  have h1 : HasFDerivAt (fun z => (l : ℂ) • uL z) ((l : ℂ) • uL) z :=
    uL.hasFDerivAt.const_smul (l : ℂ)
  have h2 := bilB.hasFDerivAt_of_bilinear h1 h1
  have h3 : HasFDerivAt (fun z => (A : ℂ) • rL z) ((A : ℂ) • rL) z :=
    rL.hasFDerivAt.const_smul (A : ℂ)
  refine ⟨_, h2.prodMk h3, fun v => Prod.ext ?_ rfl⟩
  change bil ((l : ℂ) • uL z) ((l : ℂ) • uL v) + bil ((l : ℂ) • uL v) ((l : ℂ) • uL z) = _
  ext i
  fin_cases i <;> simp [bil] <;> ring

/-- The derivative of the perturbation on the basis, when `dV = Gx dx + Gr dr`. -/
lemma hasFDerivAt_pert (l A B μ ν k : ℝ) {V : Slow → ℂ} {V' : Slow →L[ℂ] ℂ} {z : Phase}
    {gx gr : Fin 3 → ℂ} (hV : HasFDerivAt V V' (place l A z))
    (hV' : ∀ w, V' w = gx ⬝ᵥ w.1 + gr ⬝ᵥ w.2) :
    ∃ L : Phase →L[ℂ] ℂ, HasFDerivAt (pert l A B μ ν k V) L z ∧
      (∀ i, L (eu i) = (8 * Real.pi * μ * l ^ 2 : ℂ) * (l ^ 2 * (2 * cu i z
        * (B ^ 2 / (2 * ν) * ∑ j, cP j z ^ 2 + V (place l A z))
        + (∑ i, cu i z ^ 2) * (2 * l ^ 2 * lift gx (uL z) i)))) ∧
      (∀ i, L (eU i) = 0) ∧
      (∀ j, L (er j) = (8 * Real.pi * μ * l ^ 2 : ℂ) * (l ^ 2 * (∑ i, cu i z ^ 2) * (A * gr j))) ∧
      ∀ j, L (eP j) = (8 * Real.pi * μ * l ^ 2 : ℂ)
        * (l ^ 2 * (∑ i, cu i z ^ 2) * (B ^ 2 / ν * cP j z)) := by
  obtain ⟨M, hM, eM⟩ := hasFDerivAt_place l A z
  have hN : HasFDerivAt (fun z : Phase => ∑ i, cu i z ^ 2) (∑ i, (2 * cu i z) • cu i) z :=
    HasFDerivAt.fun_sum fun i _ => ((cu i).hasFDerivAt.pow 2).congr_fderiv (by simp)
  have hP : HasFDerivAt (fun z : Phase => ∑ j, cP j z ^ 2) (∑ j, (2 * cP j z) • cP j) z :=
    HasFDerivAt.fun_sum fun i _ => ((cP i).hasFDerivAt.pow 2).congr_fderiv (by simp)
  have h := (((hN.const_mul (l ^ 2 : ℂ)).mul ((hP.const_mul (B ^ 2 / (2 * ν) : ℂ)).add
    (hV.comp z hM))).sub_const (k : ℂ)).const_mul (8 * Real.pi * μ * l ^ 2 : ℂ)
  have u1 (i) : uL (eu i) = Pi.single i 1 := by
    ext j; simp [uL, Pi.single_apply]
  have u2 (i) : uL (eU i) = 0 := by ext j; simp [uL]
  have u3 (i) : uL (er i) = 0 := by ext j; simp [uL]
  have u4 (i) : uL (eP i) = 0 := by ext j; simp [uL]
  have r1 (i) : rL (eu i) = 0 := by ext j; simp [rL]
  have r2 (i) : rL (eU i) = 0 := by ext j; simp [rL]
  have r3 (i) : rL (er i) = Pi.single i 1 := by ext j; simp [rL, Pi.single_apply]
  have r4 (i) : rL (eP i) = 0 := by ext j; simp [rL]
  have b0 : bil (uL z) 0 = 0 := by ext i; fin_cases i <;> simp [bil]
  have key (i) : gx ⬝ᵥ bil (uL z) (Pi.single i 1) = lift gx (uL z) i := by
    rw [← lift_dot, dotProduct_single, mul_one]
  refine ⟨_, h, fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
  · simp [hV', eM, u1, r1, key]; ring
  · simp [hV', eM, u2, r2, b0]
  · simp [hV', eM, u3, r3, b0]
  · simp [hV', eM, u4, r4, b0]; ring_nf; simp

/-- The point of the phase space with the given original variables. -/
noncomputable def point (l A B : ℝ) (u U : Fin 4 → ℝ) (r P : Fin 3 → ℝ) : Phase :=
  ∑ i, (((u i / l : ℝ) : ℂ) • eu i + ((l * U i : ℝ) : ℂ) • eU i)
    + ∑ j, (((r j / A : ℝ) : ℂ) • er j + ((P j / B : ℝ) : ℂ) • eP j)

section Point

variable (l A B : ℝ) (u U : Fin 4 → ℝ) (r P : Fin 3 → ℝ)

@[simp] lemma cu_point (i : Fin 4) : cu i (point l A B u U r P) = ((u i / l : ℝ) : ℂ) := by
  simp [point, map_sum]
@[simp] lemma cU_point (i : Fin 4) : cU i (point l A B u U r P) = ((l * U i : ℝ) : ℂ) := by
  simp [point, map_sum]
@[simp] lemma cr_point (j : Fin 3) : cr j (point l A B u U r P) = ((r j / A : ℝ) : ℂ) := by
  simp [point, map_sum]
@[simp] lemma cP_point (j : Fin 3) : cP j (point l A B u U r P) = ((P j / B : ℝ) : ℂ) := by
  simp [point, map_sum]

lemma place_point (hl : l ≠ 0) (hA : A ≠ 0) : place l A (point l A B u U r P)
    = (fun j => ((ks u j : ℝ) : ℂ), fun j => (r j : ℂ)) := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  have e : (l : ℂ) • uL (point l A B u U r P) = fun i => (u i : ℂ) := by
    ext i; simp [uL]; field_simp
  refine Prod.ext ?_ ?_
  · rw [place, e]
    ext j; fin_cases j <;> simp [bil, ks]
  · ext j; simp [place, rL]; field_simp

end Point

lemma hasDerivAt_point {l A B : ℝ} {u U : ℝ → Fin 4 → ℝ} {r P : ℝ → Fin 3 → ℝ}
    {u' U' : Fin 4 → ℝ} {r' P' : Fin 3 → ℝ} {t : ℝ} (hu : HasDerivAt u u' t)
    (hU : HasDerivAt U U' t) (hr : HasDerivAt r r' t) (hP : HasDerivAt P P' t) :
    HasDerivAt (fun t => point l A B (u t) (U t) (r t) (P t)) (point l A B u' U' r' P') t := by
  have h1 := hasDerivAt_pi.mp hu
  have h2 := hasDerivAt_pi.mp hU
  have h3 := hasDerivAt_pi.mp hr
  have h4 := hasDerivAt_pi.mp hP
  exact (HasDerivAt.fun_sum fun i _ => (((h1 i).div_const l).ofReal_comp.smul_const _).add
    (((h2 i).const_mul l).ofReal_comp.smul_const _)).add
    (HasDerivAt.fun_sum fun j _ => (((h3 j).div_const A).ofReal_comp.smul_const _).add
    (((h4 j).div_const B).ofReal_comp.smul_const _))

/-- Recognising a Hamiltonian vector as a real point. -/
lemma jay_eq_point {σ : ℂ} {l A B : ℝ} {b : Phase →L[ℂ] ℂ} {u' U' : Fin 4 → ℝ} {r' P' : Fin 3 → ℝ}
    (h1 : ∀ i, b (eU i) = ((u' i / l : ℝ) : ℂ)) (h2 : ∀ i, b (eu i) = ((-(l * U' i) : ℝ) : ℂ))
    (h3 : ∀ j, σ * b (eP j) = ((r' j / A : ℝ) : ℂ))
    (h4 : ∀ j, σ * b (er j) = ((-(P' j / B) : ℝ) : ℂ)) : jay σ b = point l A B u' U' r' P' := by
  rw [jay_apply, point, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, h2, sub_eq_add_neg, ← neg_smul, Complex.ofReal_neg, neg_neg]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, smul_smul, smul_smul, h3, h4, sub_eq_add_neg, ← neg_smul, Complex.ofReal_neg,
      neg_neg]

lemma scalar_fast {l B μ ν η v u N q g π : ℝ} (hl : l ≠ 0) (hB : B ≠ 0)
    (unit : 8 * μ * η * l ^ 4 = 1) :
    2 * π * (u / l) + 8 * π * μ * l ^ 2 * (l ^ 2 * (2 * (u / l)
      * (B ^ 2 / (2 * ν) * (q / B ^ 2) + v) + N / l ^ 2 * (2 * l ^ 2 * (g / l))))
    = -(l * (8 * π * μ * l ^ 2 * (-(2 * (η + q / (2 * ν) + v)) * u - 2 * N * g))) := by
  have e3 : B ^ 2 / (2 * ν) * (q / B ^ 2) = q / (2 * ν) := by field_simp
  have e4 : 2 * π * (u / l) = 16 * π * μ * η * l ^ 3 * u := by
    field_simp
    linear_combination (-(2 * π * u)) * unit
  rw [e3, e4]
  generalize q / (2 * ν) = w
  field_simp
  ring

lemma sum_cu_point {l A B : ℝ} (u U : Fin 4 → ℝ) (r P : Fin 3 → ℝ) :
    (∑ i, cu i (point l A B u U r P) ^ 2 : ℂ) = ((u ⬝ᵥ u / l ^ 2 : ℝ) : ℂ) := by
  simp only [cu_point, dotProduct, Finset.sum_div]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_cP_point {l A B : ℝ} (u U : Fin 4 → ℝ) (r P : Fin 3 → ℝ) :
    (∑ j, cP j (point l A B u U r P) ^ 2 : ℂ) = ((P ⬝ᵥ P / B ^ 2 : ℝ) : ℂ) := by
  simp only [cP_point, dotProduct, Finset.sum_div]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by ring

lemma lift_point {l A B : ℝ} (u U : Fin 4 → ℝ) (r P g : Fin 3 → ℝ) (i : Fin 4) :
    lift (fun j => (g j : ℂ)) (uL (point l A B u U r P)) i = ((lift g u i / l : ℝ) : ℂ) := by
  have e : uL (point l A B u U r P) = fun i => ((u i / l : ℝ) : ℂ) := by ext i; simp [uL]
  rw [e]
  fin_cases i <;> simp [lift] <;> ring

lemma d_oscillator (z : Phase) :
    (∀ i, fderiv ℂ oscillator z (eu i) = 2 * Real.pi * cu i z) ∧
    (∀ i, fderiv ℂ oscillator z (eU i) = 2 * Real.pi * cU i z) ∧
    (∀ j, fderiv ℂ oscillator z (er j) = 0) ∧ ∀ j, fderiv ℂ oscillator z (eP j) = 0 := by
  rw [(hasFDerivAt_oscillator z).fderiv]
  exact ⟨fun i => by simp; ring, fun i => by simp; ring, fun j => by simp, fun j => by simp⟩

/-- The Hamiltonian vector field of `oscillator + pert` at a real point. -/
lemma vector_field {l A B μ ν k η v : ℝ} (hl : l ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hμ : μ ≠ 0)
    (unit : 8 * μ * η * l ^ 4 = 1) {V : Slow → ℂ} {V' : Slow →L[ℂ] ℂ} (u U : Fin 4 → ℝ)
    (r P gx gr : Fin 3 → ℝ)
    (hV : HasFDerivAt V V' (fun j => ((ks u j : ℝ) : ℂ), fun j => (r j : ℂ)))
    (hV' : ∀ w, V' w = ∑ j, (gx j : ℂ) * w.1 j + ∑ j, (gr j : ℂ) * w.2 j)
    (hv : V (fun j => ((ks u j : ℝ) : ℂ), fun j => (r j : ℂ)) = v) :
    jay (1 / (A * B : ℝ) : ℝ) (fderiv ℂ oscillator (point l A B u U r P)
        + fderiv ℂ (pert l A B μ ν k V) (point l A B u U r P))
      = point l A B ((8 * Real.pi * μ * l ^ 2) • (1 / (4 * μ)) • U)
        ((8 * Real.pi * μ * l ^ 2) • (-(2 * (η + P ⬝ᵥ P / (2 * ν) + v)) • u
          - (2 * (u ⬝ᵥ u)) • lift gx u))
        ((8 * Real.pi * μ * l ^ 2) • (u ⬝ᵥ u) • ν⁻¹ • P)
        ((8 * Real.pi * μ * l ^ 2) • (u ⬝ᵥ u) • -gr) := by
  have hp : place l A (point l A B u U r P)
      = (fun j => ((ks u j : ℝ) : ℂ), fun j => (r j : ℂ)) := place_point l A B u U r P hl hA
  obtain ⟨L, hL, L1, L2, L3, L4⟩ := hasFDerivAt_pert l A B μ ν k (V := V) (V' := V')
    (z := point l A B u U r P) (gx := fun j => (gx j : ℂ)) (gr := fun j => (gr j : ℂ))
    (by rw [hp]; exact hV) hV'
  obtain ⟨o1, o2, o3, o4⟩ := d_oscillator (point l A B u U r P)
  rw [hL.fderiv]
  have ad (f g : Phase →L[ℂ] ℂ) (w : Phase) : (f + g) w = f w + g w := rfl
  refine jay_eq_point (fun i => ?_) (fun i => ?_) (fun j => ?_) (fun j => ?_)
  · rw [ad, o2, L2, cU_point, add_zero]
    have e : ((8 * Real.pi * μ * l ^ 2) • (1 / (4 * μ)) • U) i / l = 2 * Real.pi * (l * U i) := by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp; ring
    rw [e]; push_cast; ring
  · rw [ad, o1, L1, hp, hv, sum_cu_point, sum_cP_point, lift_point, cu_point]
    have e := scalar_fast (l := l) (B := B) (μ := μ) (ν := ν) (η := η) (v := v) (u := u i)
      (N := u ⬝ᵥ u) (q := P ⬝ᵥ P) (g := lift gx u i) (π := Real.pi) hl hB unit
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← e]; push_cast; rfl
  · rw [ad, o4, L4, sum_cu_point, cP_point, zero_add]
    have e : ((8 * Real.pi * μ * l ^ 2) • (u ⬝ᵥ u) • ν⁻¹ • P) j / A
        = 1 / (A * B) * (8 * Real.pi * μ * l ^ 2 * (l ^ 2 * (u ⬝ᵥ u / l ^ 2)
          * (B ^ 2 / ν * (P j / B)))) := by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e]; push_cast; rfl
  · rw [ad, o3, L3, sum_cu_point, zero_add]
    have e : -(((8 * Real.pi * μ * l ^ 2) • (u ⬝ᵥ u) • -gr) j / B)
        = 1 / (A * B) * (8 * Real.pi * μ * l ^ 2 * (l ^ 2 * (u ⬝ᵥ u / l ^ 2)
          * (A * gr j))) := by
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp
    rw [e]; push_cast; rfl

end ThreeBody.KS

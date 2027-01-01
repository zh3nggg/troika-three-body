import ThreeBody.Squeeze
import ThreeBody.InvDifference
import ThreeBody.KSRegion
import ThreeBody.KSHamiltonian

/-!
# A frame in which the frequency of the pair is constant

In the regularised Hamiltonian `oscillator + pert` the frequency of the fast oscillator depends on the
slow variables in order `1 / J²`.  Two symplectic squeezing maps, one controlled by the kinetic energy
and one by the Kepler potential of the third body, remove this dependence up to order `1 / J⁴`, after
division by a factor close to one.  Both maps are explicit.
-/

open Set Matrix

open scoped ContDiff

namespace ThreeBody.KS

/-- The data of the problem. -/
structure Data where
  (l J μ ν η k g₁ β₁ g₂ β₂ : ℝ)
  hl : 0 < l
  hJ : 0 < J
  hμ : 0 < μ
  hν : 0 < ν
  hη : 0 < η
  unit : 8 * μ * η * l ^ 4 = 1

namespace Data

variable (d : Data)

/-- Generators: a quarter of the outer energy over `η`. -/
noncomputable def aP (p : C3) : ℂ := (p ⬝ᵥ p) / (8 * d.ν * d.η * d.J ^ 2)
noncomputable def gP (p : C3) (j : Fin 3) : ℂ := p j / (4 * d.ν * d.η * d.J ^ 2)
noncomputable def aR (r : C3) : ℂ := -((d.g₁ + d.g₂) / (4 * d.η * d.J ^ 2)) * inv r
noncomputable def gR (r : C3) (j : Fin 3) : ℂ :=
  (d.g₁ + d.g₂) / (4 * d.η * d.J ^ 2) * (inv r ^ 3 * r j)

noncomputable def σ : ℂ := ((d.J⁻¹ : ℝ) : ℂ)

/-- The map from the new to the old variables, in two steps. -/
noncomputable def step₁ (z : Phase) : Phase := squeeze false d.σ d.aR d.gR z
noncomputable def step₂ (z : Phase) : Phase := squeeze true d.σ d.aP d.gP z
noncomputable def old (z : Phase) : Phase := d.step₂ (d.step₁ z)

/-- The map from the old to the new variables. -/
noncomputable def new (z : Phase) : Phase :=
  squeeze false d.σ (fun p => -d.aR p) (fun p j => -d.gR p j)
    (squeeze true d.σ (fun p => -d.aP p) (fun p j => -d.gP p j) z)

lemma old_new (z : Phase) : d.old (d.new z) = z := by
  have h1 (w : Phase) : squeeze false d.σ d.aR d.gR
      (squeeze false d.σ (fun p => -d.aR p) (fun p j => -d.gR p j) w) = w := by
    simpa only [neg_neg] using squeeze_squeeze false d.σ (fun p => -d.aR p) (fun p j => -d.gR p j) w
  have h2 (w : Phase) : squeeze true d.σ d.aP d.gP
      (squeeze true d.σ (fun p => -d.aP p) (fun p j => -d.gP p j) w) = w := by
    simpa only [neg_neg] using squeeze_squeeze true d.σ (fun p => -d.aP p) (fun p j => -d.gP p j) w
  rw [old, new, step₁, step₂, h1, h2]

/-- Four times the total exponent. -/
noncomputable def S (z : Phase) : ℂ := 4 * (d.aP (fun j => cP j (d.step₁ z)) + d.aR fun j => cr j z)
/-- The same without the intermediate shift; it depends only on the slow variables. -/
noncomputable def S₀ (z : Phase) : ℂ := 4 * (d.aP (fun j => cP j z) + d.aR fun j => cr j z)

noncomputable def V : C3 × C3 → ℂ := newtonV d.g₁ d.β₁ d.g₂ d.β₂
noncomputable def per : Phase → ℂ := pert d.l (d.J ^ 2) d.J⁻¹ d.μ d.ν d.k d.V
noncomputable def ck : ℝ := 8 * Real.pi * d.μ * d.l ^ 2 * d.k

/-- The energy of the outer motion, over `η`. -/
noncomputable def G (z : Phase) : ℂ :=
  ((∑ j, cP j z ^ 2) / (2 * d.ν * d.J ^ 2) + d.V (place d.l (d.J ^ 2) z)) / d.η

noncomputable def nn (z : Phase) : ℂ := ∑ i, cu i z ^ 2

/-- The perturbation in the new variables. -/
noncomputable def X (z : Phase) : ℂ :=
  Real.pi * nn z * (Complex.exp (-d.S z) * (1 + d.G (d.old z)) - 1)
    - d.ck * Complex.exp (-d.S z / 2)

lemma S_eq (z : Phase) : d.S z = 4 * (d.aP (fun j => cp true j (squeeze false d.σ d.aR d.gR z))
    + d.aR fun j => cp false j z) := rfl

lemma cu_old (i : Fin 4) (z : Phase) : cu i (d.old z) = Complex.exp (-d.S z / 4) * cu i z := by
  have e : -d.S z / 4 = -d.aP (fun j => cp true j (squeeze false d.σ d.aR d.gR z))
      + -d.aR (fun j => cp false j z) := by rw [S_eq]; ring
  rw [old, step₂, cu_squeeze, step₁, cu_squeeze, ← mul_assoc, e, Complex.exp_add]

lemma cU_old (i : Fin 4) (z : Phase) : cU i (d.old z) = Complex.exp (d.S z / 4) * cU i z := by
  have e : d.S z / 4 = d.aP (fun j => cp true j (squeeze false d.σ d.aR d.gR z))
      + d.aR (fun j => cp false j z) := by rw [S_eq]; ring
  rw [old, step₂, cU_squeeze, step₁, cU_squeeze, ← mul_assoc, e, Complex.exp_add]

lemma exp_quarter_sq (x : ℂ) : Complex.exp (x / 4) ^ 2 = Complex.exp (x / 2) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma per_eq (z : Phase) : d.per z = Real.pi * nn z * d.G z - d.ck := by
  have hη := d.hη.ne'
  have hν := d.hν.ne'
  have hJ := d.hJ.ne'
  have e : (8 * d.μ * d.η * d.l ^ 4 : ℂ) = 1 := by exact_mod_cast d.unit
  have h1 : (d.η : ℂ) ≠ 0 := by exact_mod_cast hη
  have h2 : (d.ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have h3 : (d.J : ℂ) ≠ 0 := by exact_mod_cast hJ
  rw [per, pert, G, nn, ck]
  generalize d.V (place d.l (d.J ^ 2) z) = v
  generalize ∑ j, cP j z ^ 2 = p
  generalize ∑ i, cu i z ^ 2 = n
  push_cast
  field_simp
  linear_combination (n * (p + 2 * d.ν * d.J ^ 2 * v)) * e

lemma sum_sq_scale {c : ℂ} {f g : Fin 4 → ℂ} (h : ∀ i, f i = c * g i) :
    ∑ i, f i ^ 2 = c ^ 2 * ∑ i, g i ^ 2 := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [h, mul_pow]

noncomputable def nU (z : Phase) : ℂ := ∑ i, cU i z ^ 2

lemma oscillator_eq (w : Phase) : oscillator w = Real.pi * (nn w + nU w) := by
  rw [oscillator, Finset.sum_add_distrib, nn, nU]

lemma nn_old (z : Phase) : nn (d.old z) = Complex.exp (-d.S z / 2) * nn z := by
  rw [← exp_quarter_sq]; exact sum_sq_scale fun i => d.cu_old i z

lemma nU_old (z : Phase) : nU (d.old z) = Complex.exp (d.S z / 2) * nU z := by
  rw [← exp_quarter_sq]; exact sum_sq_scale fun i => d.cU_old i z

lemma old_algebra (s n m g c p : ℂ) : p * (Complex.exp (-s / 2) * n + Complex.exp (s / 2) * m)
    + (p * (Complex.exp (-s / 2) * n) * g - c)
      = Complex.exp (s / 2) * (p * (n + m) + (p * n * (Complex.exp (-s) * (1 + g) - 1)
        - c * Complex.exp (-s / 2))) := by
  have e1 : Complex.exp (s / 2) * Complex.exp (-s) = Complex.exp (-s / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (s / 2) * Complex.exp (-s / 2) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  linear_combination (-(p * n * (1 + g))) * e1 + c * e2

/-- **The regularised Hamiltonian in the new variables.** -/
theorem old_eq (z : Phase) :
    oscillator (d.old z) + d.per (d.old z) = Complex.exp (d.S z / 2) * (oscillator z + d.X z) := by
  rw [per_eq, oscillator_eq, oscillator_eq, nn_old, nU_old, X]
  exact old_algebra _ _ _ _ _ _

end Data

end ThreeBody.KS

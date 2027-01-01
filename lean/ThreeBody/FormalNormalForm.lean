import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# One fast phase: the formal approximate symmetry

`L` is a real Lie algebra (think of vector fields), `R ∈ L` generates a periodic flow, `P` is the
average along it and `G` solves `⁅R, G x⁆ = x - P x`.  For every `X ∈ L` we construct a sequence
`R = R₀, R₁, R₂, …` with `⁅Rₙ₊₁, R⁆ + ⁅Rₙ, X⁆ = 0`, that is, a formal series commuting with `R + X`.
The construction is by a recursion on the coefficients (a Lie transform in the manner of Deprit); no
convergence is needed.
-/

open Finset

namespace ThreeBody.FastPhase

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

omit [LieAlgebra ℝ L] in
lemma triple_assoc (F : ℕ → ℕ → ℕ → L) (n : ℕ) :
    ∑ p ∈ antidiagonal n, ∑ i ∈ antidiagonal p.2, F p.1 i.1 i.2
      = ∑ p ∈ antidiagonal n, ∑ i ∈ antidiagonal p.1, F i.1 i.2 p.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
  all_goals simp only [mem_sigma, mem_antidiagonal] at h ⊢
  all_goals obtain ⟨h1, h2⟩ := h
  all_goals subst h2
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, trivial⟩
  · rfl
  · rfl

omit [LieAlgebra ℝ L] in
lemma triple_comm (F : ℕ → ℕ → ℕ → L) (n : ℕ) :
    ∑ p ∈ antidiagonal n, ∑ i ∈ antidiagonal p.2, F p.1 i.1 i.2
      = ∑ p ∈ antidiagonal n, ∑ i ∈ antidiagonal p.2, F i.1 p.1 i.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
    (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
  all_goals simp only [mem_sigma, mem_antidiagonal] at h ⊢
  all_goals obtain ⟨h1, h2⟩ := h
  all_goals subst h2
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, trivial⟩
  · rfl
  · rfl

/-- Bracket of formal power series with coefficients in `L`. -/
def br (f g : ℕ → L) (n : ℕ) : L := ∑ p ∈ antidiagonal n, ⁅f p.1, g p.2⁆

/-- Derivative of a formal power series. -/
def D (f : ℕ → L) (n : ℕ) : L := ((n : ℝ) + 1) • f (n + 1)

omit [LieAlgebra ℝ L] in
lemma br_add_right (f g h : ℕ → L) : br f (g + h) = br f g + br f h := by
  funext n; simp [br, sum_add_distrib]

omit [LieAlgebra ℝ L] in
lemma br_jacobi (f g h : ℕ → L) : br f (br g h) = br (br f g) h + br g (br f h) := by
  funext n
  simp only [br, Pi.add_apply, lie_sum, sum_lie]
  rw [← triple_assoc (fun a b c => ⁅⁅f a, g b⁆, h c⁆),
    ← triple_comm (fun a b c => ⁅g b, ⁅f a, h c⁆⁆), ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [lie_lie]; abel

lemma D_br (f g : ℕ → L) : D (br f g) = br (D f) g + br f (D g) := by
  funext n
  simp only [D, br, Pi.add_apply]
  have h1 : ∑ p ∈ antidiagonal (n + 1), (p.1 : ℝ) • ⁅f p.1, g p.2⁆
      = ∑ p ∈ antidiagonal n, ⁅((p.1 : ℝ) + 1) • f (p.1 + 1), g p.2⁆ := by
    rw [Nat.sum_antidiagonal_succ]; simp
  have h2 : ∑ p ∈ antidiagonal (n + 1), (p.2 : ℝ) • ⁅f p.1, g p.2⁆
      = ∑ p ∈ antidiagonal n, ⁅f p.1, ((p.2 : ℝ) + 1) • g (p.2 + 1)⁆ := by
    rw [Nat.sum_antidiagonal_succ']; simp
  rw [← h1, ← h2, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← add_smul]
  congr 1
  have := mem_antidiagonal.mp hp
  exact_mod_cast this.symm

/-- A solution of the linear equation `Z' = [W, Z]` with `Z(0) = 0` vanishes. -/
lemma eq_zero_of_D {W Z : ℕ → L} (h : D Z = br W Z) (h0 : Z 0 = 0) : Z = 0 := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have h1 := congrFun h n
      have h2 : br W Z n = 0 := sum_eq_zero fun p hp => by
        rw [ih p.2 (by have := mem_antidiagonal.mp hp; omega)]; simp
      rw [h2, D] at h1
      exact (smul_eq_zero.mp h1).resolve_left (by positivity)

/-- The solution of `Y' = [W, Y]`, `Y(0) = y`. -/
noncomputable def evol (W : ℕ → L) (y : L) : ℕ → L
  | 0 => y
  | k + 1 => ((k : ℝ) + 1)⁻¹ • ∑ j : Fin (k + 1), ⁅W (k - j), evol W y j⁆

lemma evol_zero (W : ℕ → L) (y : L) : evol W y 0 = y := by rw [evol]

lemma evol_succ (W : ℕ → L) (y : L) (k : ℕ) :
    evol W y (k + 1) = ((k : ℝ) + 1)⁻¹ • br W (evol W y) k := by
  rw [evol, br, Fin.sum_univ_eq_sum_range (fun j => ⁅W (k - j), evol W y j⁆) (k + 1),
    ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

lemma D_evol (W : ℕ → L) (y : L) : D (evol W y) = br W (evol W y) := by
  funext k
  rw [D, evol_succ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

lemma evol_congr {W W' : ℕ → L} (y : L) {k : ℕ} (h : ∀ j < k, W j = W' j) :
    evol W y k = evol W' y k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [evol_zero, evol_zero]
    | succ k =>
      rw [evol_succ, evol_succ]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      have := mem_antidiagonal.mp hp
      rw [h p.1 (by omega), ih p.2 (by omega) fun j hj => h j (by omega)]

/-- `evol` respects brackets, in the special case needed here. -/
lemma br_evol_eq_zero (W : ℕ → L) {y z : L} (h : ⁅y, z⁆ = 0) : br (evol W y) (evol W z) = 0 := by
  refine eq_zero_of_D (W := W) ?_ ?_
  · rw [D_br, D_evol, D_evol, br_jacobi W]
  · simp [br, evol_zero, h]

section construction

variable (P G : L → L) (X : L)

/-- The right-hand side of the homological equation at each order. -/
noncomputable def B : ℕ → L
  | 0 => X
  | n + 1 => -⁅-G (B n), X⁆
      - ∑ i : Fin (n + 1), evol (fun j => if _ : j < n + 1 then -G (B j) else 0) (P (B i)) (n - i + 1)
termination_by n => n
decreasing_by all_goals omega

/-- The generator of the transformation. -/
noncomputable def W (n : ℕ) : L := -G (B P G X n)

lemma B_zero : B P G X 0 = X := by rw [B]

lemma B_succ (n : ℕ) : B P G X (n + 1) = -⁅W P G X n, X⁆
    - ∑ p ∈ antidiagonal n, evol (W P G X) (P (B P G X p.1)) (p.2 + 1) := by
  rw [B, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range (fun i => evol (W P G X) (P (B P G X i)) (n - i + 1)) (n + 1)]
  congr 1
  refine sum_congr rfl fun i _ => evol_congr _ fun j hj => ?_
  rw [dite_eq_left (by omega)]; rfl

/-- The coefficients of the approximate symmetry. -/
noncomputable def sym (R : L) : ℕ → L := evol (W P G X) R

variable {P G} {R : L} (hG : ∀ x, ⁅R, G x⁆ = x - P x) (hP : ∀ x, ⁅R, P x⁆ = 0)
include hG hP

/-- The formal series commutes with `R + X`. -/
theorem sym_commutes (n : ℕ) :
    ⁅sym P G X R (n + 1), R⁆ + ⁅sym P G X R n, X⁆ = 0 := by
  set w := W P G X with hw
  set H : ℕ → L := fun n => if n = 0 then R else if n = 1 then X else 0 with hH
  set Q : ℕ → L := fun n => ∑ p ∈ antidiagonal n, evol w (P (B P G X p.1)) p.2 with hQ
  have bH (f : ℕ → L) (n : ℕ) : br f H (n + 1) = ⁅f (n + 1), R⁆ + ⁅f n, X⁆ := by
    rw [br, Nat.sum_antidiagonal_succ']
    have : ∑ p ∈ antidiagonal n, ⁅f p.1, H (p.2 + 1)⁆ = ⁅f n, X⁆ := by
      rw [sum_eq_single (n, 0)]
      · simp [hH]
      · intro p hp hne
        have : p.2 ≠ 0 := fun h => hne (by
          have := mem_antidiagonal.mp hp
          ext <;> simp <;> omega)
        simp [hH, this]
      · simp
    rw [this]; simp [hH]
  -- the choice of `w`
  have key : D H = br w H + Q := by
    funext n
    have hom (n : ℕ) : ⁅w n, R⁆ = B P G X n - P (B P G X n) := by
      rw [hw, W, neg_lie, lie_skew, hG]
    cases n with
    | zero => simp [D, br, hQ, hH, evol_zero, hom, B_zero]
    | succ n =>
      have h1 : D H (n + 1) = 0 := by simp [D, hH]
      have h2 : Q (n + 1) = P (B P G X (n + 1))
          + ∑ p ∈ antidiagonal n, evol w (P (B P G X p.1)) (p.2 + 1) := by
        simp only [hQ]
        rw [Nat.sum_antidiagonal_succ', evol_zero, add_comm]
      rw [h1, Pi.add_apply, bH, hom, h2, B_succ]
      abel
  have hRQ : br (evol w R) Q = 0 := by
    funext n
    simp only [br, hQ, lie_sum]
    rw [triple_comm (fun a b c => ⁅evol w R a, evol w (P (B P G X b)) c⁆)]
    exact sum_eq_zero fun p _ => congrFun (br_evol_eq_zero w (hP (B P G X p.1))) p.2
  have hC : br (evol w R) H = 0 := by
    refine eq_zero_of_D (W := w) ?_ ?_
    · rw [D_br, D_evol, key, br_add_right, hRQ, add_zero, br_jacobi w]
    · simp [br, evol_zero, hH]
  rw [← bH]; exact congrFun hC (n + 1)

end construction

end ThreeBody.FastPhase

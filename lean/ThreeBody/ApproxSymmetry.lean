import ThreeBody.FormalNormalForm
import ThreeBody.WeightedSums

/-!
# One fast phase: an exponentially accurate symmetry

`L` is a real Lie algebra with a decreasing chain of seminorms `ν 0 ≥ ν 1 ≥ …` such that the bracket
loses one step and a factor `Λ`.  (Example: analytic vector fields on shrinking domains.)  `R`
generates a periodic flow with average `P` and homological inverse `G` of norm `A`.  If
`16 Λ A τ ε ≤ 1` and `X` has size `ε`, there is `R'` within `5 ε` of `R` which commutes with `R + X`
up to `5 Λ τ ε² τ⁻ᴺ`, where `N + 1` is the length of the chain.

**Remark.**  This statement alone has no content: `R' = R + X` satisfies it trivially.  The content is
in the construction (`R'` is a truncated Lie transform of `R`) and is stated in
`ThreeBody.AdiabaticInvariant`, where `R' - R` is shown to be a sum of brackets.
-/

open Finset

namespace ThreeBody.FastPhase

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A chain of `M + 1` seminorms with a bracket estimate that loses one step. -/
structure Chain (ν : ℕ → L → ℝ) (Λ : ℝ) (M : ℕ) : Prop where
  nonneg : ∀ n x, 0 ≤ ν n x
  add : ∀ n x y, ν n (x + y) ≤ ν n x + ν n y
  smul : ∀ n (c : ℝ) x, ν n (c • x) = |c| * ν n x
  anti : ∀ {n m} x, n ≤ m → ν m x ≤ ν n x
  bracket : ∀ n < M, ∀ x y, ν (n + 1) ⁅x, y⁆ ≤ Λ * (ν n x * ν n y)
  const : 0 ≤ Λ

namespace Chain

variable {ν : ℕ → L → ℝ} {Λ : ℝ} {M : ℕ} (hν : Chain ν Λ M)
include hν

lemma zero (n : ℕ) : ν n 0 = 0 := by simpa using hν.smul n 0 0

lemma neg (n : ℕ) (x : L) : ν n (-x) = ν n x := by simpa using hν.smul n (-1) x

lemma sub (n : ℕ) (x y : L) : ν n (x - y) ≤ ν n x + ν n y := by
  rw [sub_eq_add_neg, ← hν.neg n y]; exact hν.add _ _ _

lemma sum {ι : Type*} (s : Finset ι) (f : ι → L) (n : ℕ) :
    ν n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hν.zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]; exact (hν.add _ _ _).trans (by linarith)

lemma bracket' {n i j : ℕ} (h : n < M) (hi : i ≤ n) (hj : j ≤ n) (x y : L) :
    ν (n + 1) ⁅x, y⁆ ≤ Λ * (ν i x * ν j y) :=
  (hν.bracket n h x y).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hν.anti x hi) (hν.anti y hj) (hν.nonneg _ _) (hν.nonneg _ _)) hν.const)

/-- The factor `1 / (k + 1)` in the recursion is not needed. -/
lemma evol_le (w : ℕ → L) (y : L) (n k : ℕ) :
    ν n (evol w y (k + 1)) ≤ ∑ p ∈ antidiagonal k, ν n ⁅w p.1, evol w y p.2⁆ := by
  rw [evol_succ, hν.smul]
  have h1 : |((k : ℝ) + 1)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  exact (mul_le_of_le_one_left (hν.nonneg _ _) h1).trans (hν.sum _ _ _)

/-- The transform of an element `y` of order `m`, without its leading term. -/
lemma evol_tail (w : ℕ → L) (y : L) {m K : ℕ} (hK : m + K ≤ M) {τ : ℝ} (hτ : 0 ≤ τ)
    (small : Λ * τ * ∑ k ∈ range K, τ ^ k * ν k (w k) ≤ 1 / 8) :
    ∑ k ∈ range K, τ ^ (k + 1) * ν (m + k + 1) (evol w y (k + 1)) ≤ ν m y / 7 := by
  have h := weighted (u := fun k => ν (m + k) (evol w y k)) (a := fun k => ν k (w k))
    (g := fun _ => 0) (K := K) (fun _ => hν.nonneg _ _) (fun _ => hν.nonneg _ _) hν.const hτ
    (fun k hk => by
      rw [zero_add, mul_sum]
      refine (hν.evol_le w y _ k).trans (sum_le_sum fun p hp => ?_)
      have := mem_antidiagonal.mp hp
      exact hν.bracket' (n := m + k) (by omega) (by omega) (by omega) _ _) small
  rw [sum_range_succ'] at h
  simp only [evol_zero, add_zero, pow_zero, one_mul, mul_zero, sum_const_zero] at h
  have e : ∑ k ∈ range K, τ ^ (k + 1) * ν (m + k + 1) (evol w y (k + 1))
      = ∑ k ∈ range K, τ ^ (k + 1) * ν (m + (k + 1)) (evol w y (k + 1)) := rfl
  rw [e]; linarith

variable {P G : L → L} {X : L} {A ε τ : ℝ} (nP : ∀ n x, ν n (P x) ≤ ν n x)
  (nG : ∀ n x, ν n (G x) ≤ A * ν n x) (hX : ν 0 X ≤ ε) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
  (hs : 16 * Λ * A * τ * ε ≤ 1)
include nP nG hX hA hε hτ hs

omit nP hX hε in
lemma kernel_small {K : ℕ} (h : ∑ n ∈ range K, τ ^ n * ν n (B P G X n) ≤ 2 * ε) :
    Λ * τ * ∑ k ∈ range K, τ ^ k * ν k (W P G X k) ≤ 1 / 8 := by
  have h1 : ∑ k ∈ range K, τ ^ k * ν k (W P G X k) ≤ A * ∑ n ∈ range K, τ ^ n * ν n (B P G X n) := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [W, hν.neg]
    have := mul_le_mul_of_nonneg_left (nG k (B P G X k)) (pow_nonneg hτ k)
    linarith
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h hA))
    (mul_nonneg hν.const hτ)
  linarith

/-- The right-hand sides of the homological equations stay small. -/
lemma sum_B : ∀ m ≤ M + 1, ∑ n ∈ range m, τ ^ n * ν n (B P G X n) ≤ 2 * ε := by
  intro m
  induction m with
  | zero => intro _; simpa using hε
  | succ m ih =>
    intro hm
    have hS := ih (by omega)
    set S := ∑ n ∈ range m, τ ^ n * ν n (B P G X n) with hSdef
    set F : ℕ → ℕ → ℝ := fun i j => ν (i + j + 1) (evol (W P G X) (P (B P G X i)) (j + 1)) with hF
    have step : ∀ n < m, ν (n + 1) (B P G X (n + 1))
        ≤ Λ * A * ε * ν n (B P G X n) + ∑ p ∈ antidiagonal n, F p.1 p.2 := by
      intro n hn
      rw [B_succ]
      refine (hν.sub _ _ _).trans (add_le_add ?_ ((hν.sum _ _ _).trans (le_of_eq ?_)))
      · rw [hν.neg]
        refine (hν.bracket' (n := n) (by omega) le_rfl (Nat.zero_le n) _ _).trans ?_
        have h1 : ν n (W P G X n) ≤ A * ν n (B P G X n) := by rw [W, hν.neg]; exact nG _ _
        have h2 := mul_le_mul h1 hX (hν.nonneg _ _) (mul_nonneg hA (hν.nonneg n (B P G X n)))
        have := mul_le_mul_of_nonneg_left h2 hν.const
        linarith
      · refine sum_congr rfl fun p hp => ?_
        rw [hF, ← mem_antidiagonal.mp hp]
    have h1 : ∑ n ∈ range m, τ ^ (n + 1) * ν (n + 1) (B P G X (n + 1))
        ≤ τ * (Λ * A * ε) * S + ∑ n ∈ range m, ∑ p ∈ antidiagonal n,
            τ ^ p.1 * (τ ^ (p.2 + 1) * F p.1 p.2) := by
      rw [hSdef, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun n hn => ?_
      refine (mul_le_mul_of_nonneg_left (step n (mem_range.mp hn)) (by positivity)).trans
        (le_of_eq ?_)
      have : ∑ p ∈ antidiagonal n, τ ^ p.1 * (τ ^ (p.2 + 1) * F p.1 p.2)
          = τ ^ (n + 1) * ∑ p ∈ antidiagonal n, F p.1 p.2 := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp => ?_
        rw [← mem_antidiagonal.mp hp, pow_succ, pow_succ, pow_add]; ring
      rw [this]; ring
    have h2 : ∑ n ∈ range m, ∑ p ∈ antidiagonal n, τ ^ p.1 * (τ ^ (p.2 + 1) * F p.1 p.2)
        ≤ S / 7 := by
      rw [sum_swap (fun i j => τ ^ i * (τ ^ (j + 1) * F i j)), hSdef, sum_div]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [← mul_sum, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (hν.evol_tail (W P G X) (P (B P G X i)) (m := i) (K := m - i) (by omega) hτ ?_).trans
        (by linarith [nP i (B P G X i)])
      refine hν.kernel_small nG hA hτ hs (le_trans ?_ hS)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
        fun j _ _ => mul_nonneg (pow_nonneg hτ j) (hν.nonneg _ _)
    rw [sum_range_succ', pow_zero, one_mul, B_zero]
    have h3 : 0 ≤ S := sum_nonneg fun j _ => mul_nonneg (pow_nonneg hτ j) (hν.nonneg _ _)
    have h4 := mul_le_mul_of_nonneg_right hs h3
    linarith

variable {R : L} (hG : ∀ x, ⁅R, G x⁆ = x - P x) (hP : ∀ x, ⁅R, P x⁆ = 0)
include hG hP

/-- All corrections together are small, with geometric weights. -/
lemma sum_sym : ∑ n ∈ range M, τ ^ (n + 1) * ν (n + 1) (sym P G X R (n + 1)) ≤ 5 * τ * ε := by
  have hS := hν.sum_B nP nG hX hA hε hτ hs M (by omega)
  have h := weighted (u := fun n => if n = 0 then 0 else ν n (sym P G X R n))
    (a := fun k => ν k (W P G X k)) (g := fun k => 2 * ν k (B P G X k)) (K := M)
    (fun n => by split_ifs; exacts [le_rfl, hν.nonneg _ _]) (fun _ => hν.nonneg _ _)
    hν.const hτ
    (fun k hk => by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      have hsum : ∑ p ∈ antidiagonal k, (if p.2 = 0 then 2 * ν k (B P G X k) else 0)
          = 2 * ν k (B P G X k) := by
        rw [sum_eq_single (k, 0)]
        · simp
        · intro p hp hne
          have hp' := mem_antidiagonal.mp hp
          have : p.2 ≠ 0 := fun h => hne (by ext <;> simp <;> omega)
          simp [this]
        · simp
      rw [← hsum, mul_sum, ← sum_add_distrib]
      refine (hν.evol_le _ _ _ k).trans (sum_le_sum fun p hp => ?_)
      have hp' := mem_antidiagonal.mp hp
      by_cases h0 : p.2 = 0
      · have h1 : p.1 = k := by omega
        rw [h0, h1, evol_zero, W, neg_lie, lie_skew, hG]
        simp only [ite_true, mul_zero, add_zero]
        have := hν.sub (k + 1) (B P G X k) (P (B P G X k))
        have := nP (k + 1) (B P G X k)
        have := hν.anti (B P G X k) (Nat.le_succ k)
        linarith
      · simp only [h0, ite_false, zero_add]
        exact hν.bracket' hk (by omega) (by omega) _ _)
    (hν.kernel_small nG hA hτ hs hS)
  rw [sum_range_succ'] at h
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, mul_zero, add_zero,
    zero_add] at h
  have e : ∑ k ∈ range M, τ ^ k * (2 * ν k (B P G X k))
      = 2 * ∑ k ∈ range M, τ ^ k * ν k (B P G X k) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left hS hτ
  have := mul_nonneg hτ hε
  linarith

/-- **Approximate symmetry, discrete form.** -/
theorem exists_symmetry {N : ℕ} (hN : 1 ≤ N) (hM : N + 1 = M) (h1 : 1 ≤ τ) :
    ∃ R' : L, ν M (R' - R) ≤ 5 * ε ∧ ν M ⁅R', R + X⁆ ≤ 5 * Λ * τ * ε ^ 2 / τ ^ N := by
  have hsum := hν.sum_sym nP nG hX hA hε hτ hs hG hP
  have τpos : 0 < τ := by linarith
  refine ⟨∑ n ∈ range (N + 1), sym P G X R n, ?_, ?_⟩
  · have e : ∑ n ∈ range (N + 1), sym P G X R n - R = ∑ n ∈ range N, sym P G X R (n + 1) := by
      rw [sum_range_succ', sym, evol_zero, add_sub_cancel_right]
    rw [e]
    have h2 : τ * ν M (∑ n ∈ range N, sym P G X R (n + 1)) ≤ τ * (5 * ε) := by
      refine (mul_le_mul_of_nonneg_left (hν.sum _ _ _) hτ).trans ?_
      rw [mul_sum]
      refine le_trans ?_ (hsum.trans (le_of_eq (by ring)))
      refine (sum_le_sum fun n hn => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega : N ≤ M)) fun j _ _ => mul_nonneg (pow_nonneg hτ _) (hν.nonneg _ _))
      have hn' := mem_range.mp hn
      exact mul_le_mul (le_self_pow₀ h1 (Nat.succ_ne_zero n)) (hν.anti _ (by omega))
        (hν.nonneg _ _) (by positivity)
    exact le_of_mul_le_mul_left h2 τpos
  · have e : ∀ n, ⁅∑ k ∈ range (n + 1), sym P G X R k, R + X⁆ = ⁅sym P G X R n, X⁆ := by
      intro n
      induction n with
      | zero => simp [sym, evol_zero]
      | succ n ih =>
        rw [sum_range_succ, add_lie, ih, lie_add, add_left_comm, add_comm ⁅sym P G X R n, X⁆,
          ← add_assoc, add_comm, ← add_assoc]
        have := sym_commutes X hG hP n
        rw [add_comm ⁅sym P G X R n, X⁆ ⁅sym P G X R (n + 1), R⁆] at *
        simp [this]
    rw [e, ← hM]
    refine (hν.bracket' (n := N) (by omega) le_rfl (Nat.zero_le _) _ _).trans ?_
    obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    have h3 : τ ^ (K + 1) * ν (K + 1) (sym P G X R (K + 1)) ≤ 5 * τ * ε :=
      (single_le_sum (f := fun n => τ ^ (n + 1) * ν (n + 1) (sym P G X R (n + 1)))
        (fun j _ => mul_nonneg (pow_nonneg hτ _) (hν.nonneg _ _))
        (mem_range.mpr (by omega : K < M))).trans hsum
    rw [le_div_iff₀ (by positivity)]
    have h4 := mul_le_mul h3 hX (hν.nonneg _ _) (by positivity)
    have := mul_le_mul_of_nonneg_left h4 hν.const
    linarith

end Chain

end ThreeBody.FastPhase

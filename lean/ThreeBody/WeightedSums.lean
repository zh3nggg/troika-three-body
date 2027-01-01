import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Two elementary estimates for weighted partial sums -/

open Finset

namespace ThreeBody.FastPhase

lemma sum_swap (F : ℕ → ℕ → ℝ) (K : ℕ) : ∑ k ∈ range K, ∑ p ∈ antidiagonal k, F p.1 p.2
    = ∑ i ∈ range K, ∑ j ∈ range (K - i), F i j := by
  rw [← sum_range_diag_flip]
  exact sum_congr rfl fun k _ => Nat.sum_antidiagonal_eq_sum_range_succ F k

lemma conv_le {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (K : ℕ) :
    ∑ k ∈ range K, ∑ p ∈ antidiagonal k, a p.1 * b p.2
      ≤ (∑ k ∈ range K, a k) * ∑ k ∈ range K, b k := by
  rw [sum_swap (fun i j => a i * b j), sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) fun j _ _ => hb j) (ha i)

/-- A linear recursion with small kernel, in weighted partial sums. -/
lemma weighted {u a g : ℕ → ℝ} {Λ τ : ℝ} {K : ℕ} (hu : ∀ n, 0 ≤ u n) (ha : ∀ n, 0 ≤ a n)
    (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (rec : ∀ k < K, u (k + 1) ≤ g k + Λ * ∑ p ∈ antidiagonal k, a p.1 * u p.2)
    (small : Λ * τ * ∑ k ∈ range K, τ ^ k * a k ≤ 1 / 8) :
    ∑ k ∈ range (K + 1), τ ^ k * u k ≤ 8 / 7 * (u 0 + τ * ∑ k ∈ range K, τ ^ k * g k) := by
  have h1 : ∑ k ∈ range K, τ ^ (k + 1) * u (k + 1) ≤ τ * ∑ k ∈ range K, τ ^ k * g k
      + Λ * τ * ∑ k ∈ range K, ∑ p ∈ antidiagonal k, (τ ^ p.1 * a p.1) * (τ ^ p.2 * u p.2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    refine (mul_le_mul_of_nonneg_left (rec k (mem_range.mp hk)) (by positivity)).trans (le_of_eq ?_)
    have : ∑ p ∈ antidiagonal k, (τ ^ p.1 * a p.1) * (τ ^ p.2 * u p.2)
        = τ ^ k * ∑ p ∈ antidiagonal k, a p.1 * u p.2 := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [← mem_antidiagonal.mp hp, pow_add]; ring
    rw [this]; ring
  have h2 := conv_le (a := fun k => τ ^ k * a k) (b := fun k => τ ^ k * u k)
    (fun n => mul_nonneg (pow_nonneg hτ n) (ha n)) (fun n => mul_nonneg (pow_nonneg hτ n) (hu n)) K
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hΛ hτ)
  have h4 : 0 ≤ ∑ k ∈ range K, τ ^ k * u k :=
    sum_nonneg fun n _ => mul_nonneg (pow_nonneg hτ n) (hu n)
  have h5 := mul_le_mul_of_nonneg_right small h4
  have h6 : ∑ k ∈ range K, τ ^ k * u k ≤ ∑ k ∈ range (K + 1), τ ^ k * u k := by
    rw [sum_range_succ]; have := mul_nonneg (pow_nonneg hτ K) (hu K); linarith
  have h7 : ∑ k ∈ range (K + 1), τ ^ k * u k
      = ∑ k ∈ range K, τ ^ (k + 1) * u (k + 1) + u 0 := by rw [sum_range_succ']; simp
  have h8 : Λ * τ * ((∑ k ∈ range K, τ ^ k * a k) * ∑ k ∈ range K, τ ^ k * u k)
      = Λ * τ * (∑ k ∈ range K, τ ^ k * a k) * ∑ k ∈ range K, τ ^ k * u k := by ring
  linarith

end ThreeBody.FastPhase

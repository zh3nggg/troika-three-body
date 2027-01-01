import ThreeBody.ApproxSymmetry
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One fast phase: exponentially small symmetry defect, explicit constants

Let `N s`, `1/2 ≤ s ≤ 1`, be a scale of seminorms on a real Lie algebra with the Cauchy estimate
`N s ⁅x, y⁆ ≤ C / (t - s) * (N t x * N t y)` for `s < t`.  Let `R` generate a periodic flow with
average `P` and homological inverse `G` (`⁅R, G x⁆ = x - P x`, `⁅R, P x⁆ = 0`, `‖P‖ ≤ 1`, `‖G‖ ≤ A`).

If `X` has size `ε` with `128 C A ε ≤ 1`, there is `R'` with
`N (1/2) (R' - R) ≤ 5 ε` and `N (1/2) ⁅R', R + X⁆ ≤ 5 ε / (4 A) * 2 ^ (-1 / (64 C A ε))`.

There are no small divisors, because there is only one fast phase, and nothing at all is assumed
about the remaining, slow, directions.

**Remark.**  This statement alone has no content: `R' = R + X` satisfies it trivially.  The content is
in the construction (`R'` is a truncated Lie transform of `R`) and is stated in
`ThreeBody.AdiabaticInvariant`, where `R' - R` is shown to be a sum of brackets.
-/

open Finset Real

namespace ThreeBody.FastPhase

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A scale of seminorms with the Cauchy estimate for the bracket. -/
structure Scale (N : ℝ → L → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ s x, 0 ≤ N s x
  add : ∀ s x y, N s (x + y) ≤ N s x + N s y
  smul : ∀ s (c : ℝ) x, N s (c • x) = |c| * N s x
  mono : ∀ {s t} x, 1 / 2 ≤ s → s ≤ t → t ≤ 1 → N s x ≤ N t x
  cauchy : ∀ {s t}, 1 / 2 ≤ s → s < t → t ≤ 1 → ∀ x y, N s ⁅x, y⁆ ≤ C / (t - s) * (N t x * N t y)
  pos : 0 < C

/-- The chain of seminorms on `M + 1` equidistant levels. -/
lemma Scale.chain {N : ℝ → L → ℝ} {C : ℝ} (h : Scale N C) {M : ℕ} (hM : 0 < M) :
    Chain (fun n => N (1 - (min n M : ℕ) / (2 * M))) (2 * M * C) M where
  nonneg n x := h.nonneg _ x
  add n x y := h.add _ x y
  smul n c x := h.smul _ c x
  anti := by
    intro n m x hnm
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 : ((min n M : ℕ) : ℝ) ≤ (min m M : ℕ) := by exact_mod_cast min_le_min_right M hnm
    have h2 : ((min m M : ℕ) : ℝ) ≤ M := by exact_mod_cast min_le_right m M
    refine h.mono x ?_ ?_ ?_
    · have : ((min m M : ℕ) : ℝ) / (2 * M) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    · have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * M)
      linarith
    · have : (0 : ℝ) ≤ ((min n M : ℕ) : ℝ) / (2 * M) := by positivity
      linarith
  bracket := by
    intro n hn x y
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hn' : (n : ℝ) + 1 ≤ M := by exact_mod_cast hn
    have e1 : min (n + 1) M = n + 1 := min_eq_left hn
    have e2 : min n M = n := min_eq_left hn.le
    simp only [e1, e2]
    have gap : (1 - (n : ℝ) / (2 * M)) - (1 - ((n + 1 : ℕ) : ℝ) / (2 * M)) = 1 / (2 * M) := by
      push_cast; field_simp; ring
    have hpos : (0 : ℝ) < 1 / (2 * M) := by positivity
    have key := h.cauchy (s := 1 - ((n + 1 : ℕ) : ℝ) / (2 * M)) (t := 1 - (n : ℝ) / (2 * M)) ?_
      (by linarith) ?_ x y
    · rw [gap] at key
      have e3 : C / (1 / (2 * (M : ℝ))) = 2 * M * C := by field_simp
      rwa [e3] at key
    · have : ((n + 1 : ℕ) : ℝ) / (2 * M) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; push_cast; linarith
      linarith
    · have : (0 : ℝ) ≤ (n : ℝ) / (2 * M) := by positivity
      linarith
  const := by have := h.pos; positivity

/-- **Exponentially accurate symmetry for systems with one fast phase.** -/
theorem exists_exponentially_accurate_symmetry {N : ℝ → L → ℝ} {C A ε : ℝ} (h : Scale N C)
    {P G : L → L} {R X : L} (hG : ∀ x, ⁅R, G x⁆ = x - P x) (hP : ∀ x, ⁅R, P x⁆ = 0)
    (nP : ∀ s x, N s (P x) ≤ N s x) (nG : ∀ s x, N s (G x) ≤ A * N s x) (hX : N 1 X ≤ ε)
    (hA : 0 < A) (hε : 0 < ε) (small : 128 * C * A * ε ≤ 1) :
    ∃ R' : L, N (1 / 2) (R' - R) ≤ 5 * ε ∧
      N (1 / 2) ⁅R', R + X⁆ ≤ 5 * ε / (4 * A) * 2 ^ (-(1 / (64 * C * A * ε))) := by
  have hC := h.pos
  set x := 1 / (64 * C * A * ε) with hx
  have hx2 : 2 ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; linarith
  have fl := Nat.floor_le (by linarith : 0 ≤ x)
  have fl' := Nat.lt_floor_add_one x
  have hM2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx2)
  obtain ⟨n, hn⟩ : ∃ n, ⌊x⌋₊ = n + 1 := ⟨⌊x⌋₊ - 1, by omega⟩
  rw [hn] at fl fl' hM2
  have hM : 0 < n + 1 := by omega
  have hMx : 64 * C * A * ε * ((n + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [hx, le_div_iff₀ (by positivity)] at fl; linarith
  have lev0 : (1 : ℝ) - ((min 0 (n + 1) : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) = 1 := by simp
  have levM : (1 : ℝ) - ((min (n + 1) (n + 1) : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) = 1 / 2 := by
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [min_self]; field_simp; ring
  obtain ⟨R', h1, h2⟩ := (h.chain hM).exists_symmetry (τ := 2) (ε := ε) (A := A) (X := X)
    (fun _ => nP _) (fun _ => nG _) (by rw [lev0]; exact hX) hA.le hε.le (by norm_num)
    (by linarith) hG hP (N := n) (by omega) rfl (by norm_num)
  rw [levM] at h1 h2
  refine ⟨R', h1, h2.trans ?_⟩
  have h3 : (2 : ℝ) ^ x ≤ 4 * 2 ^ n := by
    have e : (4 : ℝ) * 2 ^ n = 2 ^ ((n + 2 : ℕ) : ℝ) := by rw [rpow_natCast]; ring
    rw [e]
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast at fl' ⊢; linarith
  have p1 : (0 : ℝ) < 2 ^ x := rpow_pos_of_pos (by norm_num) _
  rw [rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) p1]
  have h4 : 5 * (2 * ((n + 1 : ℕ) : ℝ) * C) * 2 * ε ^ 2 ≤ 5 * ε / (16 * A) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hMx (by positivity : 0 ≤ 5 * ε)
    linarith
  calc 5 * (2 * ((n + 1 : ℕ) : ℝ) * C) * 2 * ε ^ 2 * 2 ^ x
      ≤ 5 * ε / (16 * A) * (4 * 2 ^ n) := by gcongr
    _ = 5 * ε / (4 * A) * 2 ^ n := by field_simp; ring

end ThreeBody.FastPhase

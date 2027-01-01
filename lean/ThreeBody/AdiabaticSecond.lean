import ThreeBody.AdiabaticInvariant

/-!
# The adiabatic invariant to second order

In `ThreeBody.AdiabaticInvariant` the corrected action `I'` is compared with `I`.  Here it is compared
with `I + X - P X`, where `P X` is the average of the perturbation: the values differ by at most
`30 κ A ε²`.  Since `I + X` is conserved, **the average `P X` is conserved up to second order** for
exponentially long times.  Nothing is assumed about the size of `I`.
-/

open Finset Real

namespace ThreeBody.FastPhase

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

lemma IsValue.neg {ν : L → ℝ} {κ : ℝ} {V : L → ℝ} (hV : IsValue ν κ V) (x : L) : V (-x) = V x := by
  simpa using hV.smul (-1) x

lemma IsValue.sub {ν : L → ℝ} {κ : ℝ} {V : L → ℝ} (hV : IsValue ν κ V) (x y : L) :
    V (x - y) ≤ V x + V y := by
  rw [sub_eq_add_neg, ← hV.neg y]; exact hV.add _ _

/-- The factor `1 / (k + 1)` is not needed for values either. -/
lemma IsValue.evol_le' {ν : L → ℝ} {κ : ℝ} {V : L → ℝ} (hV : IsValue ν κ V) (w : ℕ → L) (y : L)
    (k : ℕ) : V (evol w y (k + 1)) ≤ ∑ p ∈ antidiagonal k, V ⁅w p.1, evol w y p.2⁆ := by
  rw [evol_succ, hV.smul]
  have h1 : |((k : ℝ) + 1)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  exact (mul_le_of_le_one_left (hV.nonneg _) h1).trans (hV.sum _ _)

namespace Chain

variable {ν : ℕ → L → ℝ} {Λ : ℝ} {M : ℕ} (hν : Chain ν Λ M)
  {P G : L → L} {R X : L} {A ε τ : ℝ} (nP : ∀ n x, ν n (P x) ≤ ν n x)
  (nG : ∀ n x, ν n (G x) ≤ A * ν n x) (hX : ν 0 X ≤ ε) (hA : 0 ≤ A) (hε : 0 ≤ ε) (h1 : 1 ≤ τ)
  (hs : 16 * Λ * A * τ * ε ≤ 1) (hG : ∀ x, ⁅R, G x⁆ = x - P x) (hP : ∀ x, ⁅R, P x⁆ = 0)
include hν nP nG hX hA hε h1 hs

lemma plain_B {N : ℕ} (hN : N ≤ M) : ∑ n ∈ range N, ν n (B P G X n) ≤ 2 * ε := by
  have hτ : 0 ≤ τ := by linarith
  refine le_trans (sum_le_sum fun n _ => ?_) (hν.sum_B nP nG hX hA hε hτ hs N (by omega))
  exact le_mul_of_one_le_left (hν.nonneg _ _) (one_le_pow₀ h1)

lemma plain_W {N : ℕ} (hN : N ≤ M) : ∑ n ∈ range N, ν M (W P G X n) ≤ 2 * A * ε := by
  have h := mul_le_mul_of_nonneg_left (hν.plain_B nP nG hX hA hε h1 hs hN) hA
  rw [mul_sum] at h
  refine le_trans (sum_le_sum fun n hn => ?_) (h.trans (le_of_eq (by ring)))
  have hn' := mem_range.mp hn
  refine (hν.anti _ (by omega : n ≤ M)).trans ?_
  rw [W, hν.neg]; exact nG _ _

/-- All orders of the transform of `P (B i)` together. -/
lemma plain_evol {N i : ℕ} (hi : i + N ≤ M) :
    ∑ q ∈ range N, ν M (evol (W P G X) (P (B P G X i)) q) ≤ 2 * ν i (B P G X i) := by
  have hτ : 0 ≤ τ := by linarith
  have h0 := hν.nonneg i (P (B P G X i))
  have hp := nP i (B P G X i)
  cases N with
  | zero => simpa using hν.nonneg i (B P G X i)
  | succ K =>
    have h := hν.evol_tail (W P G X) (P (B P G X i)) (m := i) (K := K) (by omega) hτ
      (hν.kernel_small nG hA hτ hs (hν.sum_B nP nG hX hA hε hτ hs K (by omega)))
    rw [sum_range_succ', evol_zero]
    have h2 : ∑ q ∈ range K, ν M (evol (W P G X) (P (B P G X i)) (q + 1))
        ≤ ν i (P (B P G X i)) / 7 := by
      refine le_trans (sum_le_sum fun q hq => ?_) h
      have hq' := mem_range.mp hq
      refine (hν.anti _ (by omega : i + q + 1 ≤ M)).trans ?_
      exact le_mul_of_one_le_left (hν.nonneg _ _) (one_le_pow₀ h1)
    have h3 := hν.anti (P (B P G X i)) (by omega : i ≤ M)
    linarith

/-- The values of the higher right-hand sides are of second order, although nothing is assumed about
the values of `X`. -/
lemma value_B {κ : ℝ} {V : L → ℝ} (hV : IsValue (ν M) κ V) {N : ℕ} (hN : N + 1 ≤ M) :
    ∑ n ∈ range N, V (B P G X (n + 1)) ≤ κ * (10 * A * ε ^ 2) := by
  set w := W P G X with hw
  have sW : ∑ j ∈ range N, ν M (w j) ≤ 2 * A * ε := hν.plain_W nP nG hX hA hε h1 hs (by omega)
  have sB := hν.plain_B nP nG hX hA hε h1 hs (N := N) (by omega)
  have hX' : ν M X ≤ ε := (hν.anti X (Nat.zero_le _)).trans hX
  have step (n : ℕ) : V (B P G X (n + 1)) ≤ κ * (ν M (w n) * ε)
      + ∑ p ∈ antidiagonal n, V (evol w (P (B P G X p.1)) (p.2 + 1)) := by
    rw [B_succ]
    refine (hV.sub _ _).trans (add_le_add ?_ (hV.sum _ _))
    rw [hV.neg]
    exact (hV.bracket _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hX' (hν.nonneg _ _)) hV.const)
  have t1 : ∑ n ∈ range N, κ * (ν M (w n) * ε) ≤ κ * (2 * A * ε * ε) := by
    rw [← mul_sum, ← sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sW hε) hV.const
  have t2 : ∑ n ∈ range N, ∑ p ∈ antidiagonal n, V (evol w (P (B P G X p.1)) (p.2 + 1))
      ≤ κ * (2 * A * ε * (2 * (2 * ε))) := by
    rw [sum_swap (fun i j => V (evol w (P (B P G X i)) (j + 1)))]
    have t3 : ∀ i ∈ range N, ∑ j ∈ range (N - i), V (evol w (P (B P G X i)) (j + 1))
        ≤ κ * (2 * A * ε * (2 * ν i (B P G X i))) := by
      intro i hi
      have hi' := mem_range.mp hi
      refine (sum_le_sum fun j _ => hV.evol_le w _ j).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hV.const
      refine (conv_le (a := fun j => ν M (w j)) (b := fun q => ν M (evol w (P (B P G X i)) q))
        (fun _ => hν.nonneg _ _) (fun _ => hν.nonneg _ _) (N - i)).trans ?_
      exact mul_le_mul (hν.plain_W nP nG hX hA hε h1 hs (by omega))
        (hν.plain_evol nP nG hX hA hε h1 hs (by omega)) (sum_nonneg fun _ _ => hν.nonneg _ _)
        (by positivity)
    refine (sum_le_sum t3).trans ?_
    rw [← mul_sum, ← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hV.const
  refine (sum_le_sum fun n _ => step n).trans ?_
  rw [sum_add_distrib]
  linarith

include hG hP

/-- **Approximate first integral to second order, discrete form.** -/
theorem exists_integral_second {N : ℕ} (hN : 1 ≤ N) (hM : N + 1 = M) :
    ∃ R' : L, ∀ (κ : ℝ) (V : L → ℝ), IsValue (ν M) κ V → (∀ x, V (P x) ≤ V x) →
      V (R' - (R + X - P X)) ≤ κ * (30 * A * ε ^ 2) ∧
      V ⁅R', R + X⁆ ≤ κ * (5 * τ * ε / τ ^ N * ε) := by
  have hτ : 0 ≤ τ := by linarith
  have τpos : 0 < τ := by linarith
  have hR := hν.sum_sym nP nG hX hA hε hτ hs hG hP
  set r := sym P G X R with hr
  set w := W P G X with hw
  have sW : ∑ j ∈ range N, ν M (w j) ≤ 2 * A * ε := hν.plain_W nP nG hX hA hε h1 hs (by omega)
  have sR : ∑ i ∈ range N, ν M (r (i + 1)) ≤ 5 * ε := by
    have e2 : τ * ∑ i ∈ range N, ν M (r (i + 1)) ≤ τ * (5 * ε) := by
      rw [mul_sum]
      refine le_trans ?_ (hR.trans (le_of_eq (by ring)))
      refine (sum_le_sum fun n hn => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega : N ≤ M)) fun j _ _ => mul_nonneg (pow_nonneg hτ _) (hν.nonneg _ _))
      have hn' := mem_range.mp hn
      exact mul_le_mul (le_self_pow₀ h1 (Nat.succ_ne_zero n)) (hν.anti _ (by omega))
        (hν.nonneg _ _) (by positivity)
    exact le_of_mul_le_mul_left e2 τpos
  have hom (n : ℕ) : ⁅w n, R⁆ = B P G X n - P (B P G X n) := by
    rw [hw, W, neg_lie, lie_skew, hG]
  refine ⟨∑ n ∈ range (N + 1), r n, fun κ V hV hVP => ⟨?_, ?_⟩⟩
  · set u : ℕ → ℝ := fun q => if q = 0 then 0 else ν M (r q) with hu
    have u0 (q) : 0 ≤ u q := by simp only [hu]; split_ifs; exacts [le_rfl, hν.nonneg _ _]
    have r1 : r 1 = X - P X := by
      change evol w R (0 + 1) = _
      rw [evol_succ]
      simp [br, evol_zero, hom, B_zero]
    -- the later terms
    have later (n : ℕ) : V (r (n + 2)) ≤ 2 * V (B P G X (n + 1))
        + κ * ∑ p ∈ antidiagonal (n + 1), ν M (w p.1) * u p.2 := by
      refine (hV.evol_le' w R (n + 1)).trans ?_
      have : ∀ p ∈ antidiagonal (n + 1), V ⁅w p.1, evol w R p.2⁆
          ≤ (if p = (n + 1, 0) then 2 * V (B P G X (n + 1)) else 0)
            + κ * (ν M (w p.1) * u p.2) := by
        intro p hp
        have hp' := mem_antidiagonal.mp hp
        by_cases h0 : p.2 = 0
        · have h2 : p = (n + 1, 0) := by ext <;> simp <;> omega
          subst h2
          simp only [evol_zero, hom, hu, ite_true, mul_zero, add_zero]
          linarith [hV.sub (B P G X (n + 1)) (P (B P G X (n + 1))), hVP (B P G X (n + 1))]
        · have h2 : p ≠ (n + 1, 0) := fun h => h0 (by rw [h])
          simp only [h2, h0, hu, ite_false, zero_add]
          exact hV.bracket _ _
      refine (sum_le_sum this).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq' (antidiagonal (n + 1))]
      simp
    obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    have e : ∑ n ∈ range (K + 1 + 1), r n - (R + X - P X) = ∑ n ∈ range K, r (n + 2) := by
      rw [sum_range_succ', sum_range_succ', zero_add, r1, hr, sym, evol_zero]; abel
    rw [e]
    have sB := hν.value_B nP nG hX hA hε h1 hs hV (N := K) (by omega)
    have sC : ∑ n ∈ range K, ∑ p ∈ antidiagonal (n + 1), ν M (w p.1) * u p.2
        ≤ 2 * A * ε * (5 * ε) := by
      have c1 : ∑ n ∈ range K, ∑ p ∈ antidiagonal (n + 1), ν M (w p.1) * u p.2
          ≤ ∑ n ∈ range (K + 1), ∑ p ∈ antidiagonal n, ν M (w p.1) * u p.2 := by
        rw [sum_range_succ' _ K]
        exact le_add_of_nonneg_right (sum_nonneg fun p _ => mul_nonneg (hν.nonneg _ _) (u0 _))
      refine c1.trans ((conv_le (a := fun j => ν M (w j)) (b := u) (fun _ => hν.nonneg _ _) u0
        (K + 1)).trans (mul_le_mul sW ?_ (sum_nonneg fun _ _ => u0 _) (by positivity)))
      rw [sum_range_succ']
      simp only [hu, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, add_zero]
      exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ K))
        fun _ _ _ => hν.nonneg _ _).trans sR
    refine (hV.sum _ _).trans ((sum_le_sum fun n _ => later n).trans ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have := mul_le_mul_of_nonneg_left sC hV.const
    linarith
  · have e : ∀ n, ⁅∑ k ∈ range (n + 1), r k, R + X⁆ = ⁅r n, X⁆ := by
      intro n
      induction n with
      | zero => simp [hr, sym, evol_zero]
      | succ n ih =>
        have := sym_commutes X hG hP n
        rw [sum_range_succ, add_lie, ih, lie_add, ← add_assoc, add_comm ⁅r n, X⁆, hr, this, zero_add]
    rw [e]
    refine (hV.bracket _ _).trans (mul_le_mul_of_nonneg_left ?_ hV.const)
    obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    have h3 : τ ^ (K + 1) * ν (K + 1) (r (K + 1)) ≤ 5 * τ * ε :=
      (single_le_sum (f := fun n => τ ^ (n + 1) * ν (n + 1) (r (n + 1)))
        (fun j _ => mul_nonneg (pow_nonneg hτ _) (hν.nonneg _ _))
        (mem_range.mpr (by omega : K < M))).trans hR
    refine mul_le_mul ((hν.anti (n := K + 1) _ (by omega)).trans ?_)
      ((hν.anti X (Nat.zero_le _)).trans hX) (hν.nonneg _ _) (by positivity)
    rw [le_div_iff₀ (by positivity)]; linarith

end Chain

/-- **Adiabatic invariant to second order**, one fast phase, explicit constants. -/
theorem exists_second_order_invariant {N : ℝ → L → ℝ} {C A ε : ℝ} (h : Scale N C)
    {P G : L → L} {I X : L} (hG : ∀ x, ⁅I, G x⁆ = x - P x) (hP : ∀ x, ⁅I, P x⁆ = 0)
    (nP : ∀ s x, N s (P x) ≤ N s x) (nG : ∀ s x, N s (G x) ≤ A * N s x) (hX : N 1 X ≤ ε)
    (hA : 0 < A) (hε : 0 < ε) (small : 128 * C * A * ε ≤ 1) :
    ∃ I' : L, ∀ (κ : ℝ) (V : L → ℝ), IsValue (N (1 / 2)) κ V → (∀ x, V (P x) ≤ V x) →
      V (I' - (I + X - P X)) ≤ 30 * κ * A * ε ^ 2 ∧
      V ⁅I', I + X⁆ ≤ 40 * κ * ε ^ 2 * 2 ^ (-(1 / (64 * C * A * ε))) := by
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
  obtain ⟨I', hI⟩ := (h.chain hM).exists_integral_second (τ := 2) (ε := ε) (A := A) (X := X)
    (fun _ => nP _) (fun _ => nG _) (by rw [lev0]; exact hX) hA.le hε.le (by norm_num)
    (by linarith) hG hP (N := n) (by omega) rfl
  rw [levM] at hI
  refine ⟨I', fun κ V hV hVP => ?_⟩
  obtain ⟨k1, k2⟩ := hI κ V hV hVP
  refine ⟨k1.trans (le_of_eq (by ring)), k2.trans ?_⟩
  have h3 : (2 : ℝ) ^ x ≤ 4 * 2 ^ n := by
    have e : (4 : ℝ) * 2 ^ n = 2 ^ ((n + 2 : ℕ) : ℝ) := by rw [rpow_natCast]; ring
    rw [e]
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast at fl' ⊢; linarith
  have p1 : (0 : ℝ) < 2 ^ x := rpow_pos_of_pos (by norm_num) _
  have h4 : 1 / (2 : ℝ) ^ n ≤ 4 * 2 ^ (-x) := by
    rw [rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) p1]; linarith
  have h5 := mul_le_mul_of_nonneg_left h4
    (mul_nonneg hV.const (by positivity : 0 ≤ 10 * ε ^ 2))
  calc κ * (5 * 2 * ε / 2 ^ n * ε) = κ * (10 * ε ^ 2) * (1 / 2 ^ n) := by ring
    _ ≤ κ * (10 * ε ^ 2) * (4 * 2 ^ (-x)) := h5
    _ = _ := by ring

end ThreeBody.FastPhase

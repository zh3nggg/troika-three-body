import ThreeBody.OneFastPhase
import ThreeBody.SelfConfinement
import Mathlib.Analysis.Calculus.MeanValue

/-!
# One fast phase and self-confinement: stability for exponentially long times

`L` is a Lie algebra of observables, normed by the size of their Hamiltonian vector fields, and
`H = I + X` where the flow of the action `I` is periodic.  Only the vector field of `X` has to be
small (size `ε`), **not the values of `X`**.  (If the values of `X` were small, `I` would be almost
constant simply because `I + X` is conserved.  The same happens on a region of bounded size.  The
theorem has content on long or unbounded regions, where the slow part of `X` changes a lot.)

The corrected action `I'` of the normal form differs from `I` by a sum of brackets.  The value of a
bracket is bounded by the product of the norms, `|{f, g}| ≤ κ ‖f‖ ‖g‖`, so the values of `I' - I` are
of order `ε`, and the values of `{I', H}` are exponentially small.

`action_stable`: if the good region `Z` is controlled by the action itself, in the sense that the
motion `γ` is in `Z` whenever `|I(γ t) - I(γ 0)| < d`, then the action stays close to its initial
value, and the motion stays in `Z`, for an exponentially long time.
-/

open Finset Real

namespace ThreeBody.FastPhase

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A seminorm (size of the value at a point) which is bounded on brackets. -/
structure IsValue (ν : L → ℝ) (κ : ℝ) (V : L → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ V x
  add : ∀ x y, V (x + y) ≤ V x + V y
  smul : ∀ (c : ℝ) x, V (c • x) = |c| * V x
  bracket : ∀ x y, V ⁅x, y⁆ ≤ κ * (ν x * ν y)
  const : 0 ≤ κ

namespace IsValue

variable {ν : L → ℝ} {κ : ℝ} {V : L → ℝ} (hV : IsValue ν κ V)
include hV

lemma sum {ι : Type*} (s : Finset ι) (f : ι → L) : V (∑ i ∈ s, f i) ≤ ∑ i ∈ s, V (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hV.smul 0 0).le
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]; exact (hV.add _ _).trans (by linarith)

lemma evol_le (w : ℕ → L) (y : L) (k : ℕ) :
    V (evol w y (k + 1)) ≤ κ * ∑ p ∈ antidiagonal k, ν (w p.1) * ν (evol w y p.2) := by
  rw [evol_succ, hV.smul, mul_sum]
  have h1 : |((k : ℝ) + 1)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  exact (mul_le_of_le_one_left (hV.nonneg _) h1).trans
    ((hV.sum _ _).trans (sum_le_sum fun p _ => hV.bracket _ _))

end IsValue

namespace Chain

variable {ν : ℕ → L → ℝ} {Λ : ℝ} {M : ℕ} (hν : Chain ν Λ M)
  {P G : L → L} {R X : L} {A ε τ : ℝ} (nP : ∀ n x, ν n (P x) ≤ ν n x)
  (nG : ∀ n x, ν n (G x) ≤ A * ν n x) (hX : ν 0 X ≤ ε) (hA : 0 ≤ A) (hε : 0 ≤ ε) (h1 : 1 ≤ τ)
  (hs : 16 * Λ * A * τ * ε ≤ 1) (hG : ∀ x, ⁅R, G x⁆ = x - P x) (hP : ∀ x, ⁅R, P x⁆ = 0)
include hν nP nG hX hA hε h1 hs hG hP

/-- **Approximate first integral, discrete form.** -/
theorem exists_integral {N : ℕ} (hN : 1 ≤ N) (hM : N + 1 = M) :
    ∃ R' : L, ∀ (κ : ℝ) (V : L → ℝ), IsValue (ν M) κ V →
      V (R' - R) ≤ κ * (2 * A * ε * (ν M R + 5 * ε)) ∧
      V ⁅R', R + X⁆ ≤ κ * (5 * τ * ε / τ ^ N * ε) := by
  have hτ : 0 ≤ τ := by linarith
  have τpos : 0 < τ := by linarith
  have hS := hν.sum_B nP nG hX hA hε hτ hs M (by omega)
  have hR := hν.sum_sym nP nG hX hA hε hτ hs hG hP
  set r := sym P G X R with hr
  set w := W P G X with hw
  -- plain sums
  have sW : ∑ j ∈ range N, ν M (w j) ≤ 2 * A * ε := by
    have e : ∑ j ∈ range N, ν M (w j) ≤ A * ∑ n ∈ range M, τ ^ n * ν n (B P G X n) := by
      rw [mul_sum]
      refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega : N ≤ M)) fun j _ _ =>
          mul_nonneg hA (mul_nonneg (pow_nonneg hτ j) (hν.nonneg _ _)))
      have hj' := mem_range.mp hj
      have a1 : ν M (w j) ≤ ν j (w j) := hν.anti _ (by omega)
      have a2 : ν j (w j) ≤ A * ν j (B P G X j) := by rw [hw, W, hν.neg]; exact nG _ _
      have a3 : ν j (B P G X j) ≤ τ ^ j * ν j (B P G X j) :=
        le_mul_of_one_le_left (hν.nonneg _ _) (one_le_pow₀ h1)
      exact (a1.trans a2).trans (mul_le_mul_of_nonneg_left a3 hA)
    have := mul_le_mul_of_nonneg_left hS hA
    linarith
  have sR : ∑ i ∈ range N, ν M (r i) ≤ ν M R + 5 * ε := by
    have e0 : ∑ i ∈ range N, ν M (r i) ≤ ∑ i ∈ range (N + 1), ν M (r i) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => hν.nonneg _ _
    have e1 : ∑ i ∈ range (N + 1), ν M (r i) = ∑ i ∈ range N, ν M (r (i + 1)) + ν M R := by
      rw [sum_range_succ', hr, sym, evol_zero]
    have e2 : τ * ∑ i ∈ range N, ν M (r (i + 1)) ≤ τ * (5 * ε) := by
      rw [mul_sum]
      refine le_trans ?_ (hR.trans (le_of_eq (by ring)))
      refine (sum_le_sum fun n hn => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega : N ≤ M)) fun j _ _ => mul_nonneg (pow_nonneg hτ _) (hν.nonneg _ _))
      have hn' := mem_range.mp hn
      exact mul_le_mul (le_self_pow₀ h1 (Nat.succ_ne_zero n)) (hν.anti _ (by omega))
        (hν.nonneg _ _) (by positivity)
    have := le_of_mul_le_mul_left e2 τpos
    linarith
  refine ⟨∑ n ∈ range (N + 1), r n, fun κ V hV => ⟨?_, ?_⟩⟩
  · have e : ∑ n ∈ range (N + 1), r n - R = ∑ n ∈ range N, r (n + 1) := by
      rw [sum_range_succ', hr, sym, evol_zero, add_sub_cancel_right]
    rw [e]
    calc V (∑ n ∈ range N, r (n + 1)) ≤ ∑ n ∈ range N, V (r (n + 1)) := hV.sum _ _
      _ ≤ ∑ n ∈ range N, κ * ∑ p ∈ antidiagonal n, ν M (w p.1) * ν M (r p.2) :=
          sum_le_sum fun n _ => hV.evol_le _ _ _
      _ = κ * ∑ n ∈ range N, ∑ p ∈ antidiagonal n, ν M (w p.1) * ν M (r p.2) := by rw [mul_sum]
      _ ≤ κ * ((∑ j ∈ range N, ν M (w j)) * ∑ i ∈ range N, ν M (r i)) :=
          mul_le_mul_of_nonneg_left (conv_le (a := fun j => ν M (w j)) (b := fun i => ν M (r i))
            (fun _ => hν.nonneg _ _) (fun _ => hν.nonneg _ _) N) hV.const
      _ ≤ κ * (2 * A * ε * (ν M R + 5 * ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul sW sR
            (sum_nonneg fun _ _ => hν.nonneg _ _) (by positivity)) hV.const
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
    refine mul_le_mul ((hν.anti (n := K + 1) _ (by omega)).trans ?_) ((hν.anti X (Nat.zero_le _)).trans hX)
      (hν.nonneg _ _) (by positivity)
    rw [le_div_iff₀ (by positivity)]; linarith

end Chain

/-- **Exponentially accurate adiabatic invariant**, one fast phase, explicit constants. -/
theorem exists_adiabatic_invariant {N : ℝ → L → ℝ} {C A ε : ℝ} (h : Scale N C)
    {P G : L → L} {I X : L} (hG : ∀ x, ⁅I, G x⁆ = x - P x) (hP : ∀ x, ⁅I, P x⁆ = 0)
    (nP : ∀ s x, N s (P x) ≤ N s x) (nG : ∀ s x, N s (G x) ≤ A * N s x) (hX : N 1 X ≤ ε)
    (hA : 0 < A) (hε : 0 < ε) (small : 128 * C * A * ε ≤ 1) :
    ∃ I' : L, ∀ (κ : ℝ) (V : L → ℝ), IsValue (N (1 / 2)) κ V →
      V (I' - I) ≤ 2 * κ * A * (N (1 / 2) I + 5 * ε) * ε ∧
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
  obtain ⟨I', hI⟩ := (h.chain hM).exists_integral (τ := 2) (ε := ε) (A := A) (X := X)
    (fun _ => nP _) (fun _ => nG _) (by rw [lev0]; exact hX) hA.le hε.le (by norm_num)
    (by linarith) hG hP (N := n) (by omega) rfl
  rw [levM] at hI
  refine ⟨I', fun κ V hV => ?_⟩
  obtain ⟨k1, k2⟩ := hI κ V hV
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

/-- **Self-confined systems with one fast phase keep their action for exponentially long times.** -/
theorem action_stable {N : ℝ → L → ℝ} {C A ε : ℝ} (h : Scale N C)
    {P G : L → L} {I X : L} (hG : ∀ x, ⁅I, G x⁆ = x - P x) (hP : ∀ x, ⁅I, P x⁆ = 0)
    (nP : ∀ s x, N s (P x) ≤ N s x) (nG : ∀ s x, N s (G x) ≤ A * N s x) (hX : N 1 X ≤ ε)
    (hA : 0 < A) (hε : 0 < ε) (small : 128 * C * A * ε ≤ 1)
    -- values of observables; brackets have bounded values in the region `Z`
    {Ω : Type*} {ev : Ω → L →ₗ[ℝ] ℝ} {Z : Set Ω} {κ : ℝ} (hκ : 0 ≤ κ)
    (ev_le : ∀ z ∈ Z, ∀ f g, |ev z ⁅f, g⁆| ≤ κ * (N (1 / 2) f * N (1 / 2) g))
    -- a motion of the system `I + X`
    {γ : ℝ → Ω} {T d : ℝ}
    (motion : ∀ f, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun t => ev (γ t) f) (ev (γ t) ⁅f, I + X⁆) t)
    -- the action controls the region
    (hd : 0 < d) (control : ∀ t ∈ Set.Icc 0 T, |ev (γ t) I - ev (γ 0) I| < d → γ t ∈ Z)
    (time : 4 * κ * A * (N (1 / 2) I + 5 * ε) * ε
      + 40 * κ * ε ^ 2 * 2 ^ (-(1 / (64 * C * A * ε))) * T < d) :
    ∀ t ∈ Set.Icc 0 T, γ t ∈ Z ∧ |ev (γ t) I - ev (γ 0) I|
      ≤ 4 * κ * A * (N (1 / 2) I + 5 * ε) * ε
        + 40 * κ * ε ^ 2 * 2 ^ (-(1 / (64 * C * A * ε))) * t := by
  obtain ⟨I', hI⟩ := exists_adiabatic_invariant h hG hP nP nG hX hA hε small
  have val : ∀ z ∈ Z, IsValue (N (1 / 2)) κ fun f => |ev z f| := fun z hz =>
    { nonneg := fun _ => abs_nonneg _
      add := fun x y => by rw [map_add]; exact abs_add_le _ _
      smul := fun c x => by rw [map_smul, smul_eq_mul, abs_mul]
      bracket := ev_le z hz
      const := hκ }
  set β := 40 * κ * ε ^ 2 * 2 ^ (-(1 / (64 * C * A * ε))) with hβ
  have β0 : 0 ≤ β := by positivity
  have key := self_confinement (I := fun t => ev (γ t) I) (S := fun t => ev (γ t) I') (N := id)
    (D := {t | γ t ∈ Z}) (α := 2 * κ * A * (N (1 / 2) I + 5 * ε) * ε) (β := β) (δ := d) (T := T)
    β0 hd (fun t ht => (motion I t ht).continuousAt.continuousWithinAt) (monotone_id.monotoneOn _)
    (fun t _ ht => by
      have := (hI κ _ (val _ ht)).1
      rwa [map_sub] at this)
    (fun t ht hs => by
      have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => ev (γ t) I')
        (f' := fun t => ev (γ t) ⁅I', I + X⁆) (C := β) (a := 0) (b := t)
        (fun s hs' => (motion I' s ⟨hs'.1, hs'.2.trans ht.2⟩).hasDerivWithinAt)
        (fun s hs' => (hI κ _ (val _ (hs s ⟨hs'.1, hs'.2.le⟩))).2) t ⟨ht.1, le_rfl⟩
      simpa using this)
    control (by simp only [id]; linarith)
  intro t ht
  obtain ⟨k1, k2⟩ := key t ht
  exact ⟨k1, k2.trans (by simp only [id]; linarith)⟩

end ThreeBody.FastPhase

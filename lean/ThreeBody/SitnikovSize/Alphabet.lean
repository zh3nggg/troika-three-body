import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Interval codes for branches with an upper bound on expansion. The partition
need not be a Markov partition in phase space. It is an auxiliary interval.
-/
noncomputable section
open Real Set Filter Topology
namespace ThreeBody.SitnikovSize

abbrev UnitI := ↥(Ico (0 : ℝ) 1)
def gap (x y : UnitI) := |x.val - y.val|

lemma gap_nonneg (x y : UnitI) : 0 ≤ gap x y := abs_nonneg _
lemma gap_le (x y : UnitI) : gap x y ≤ 1 :=
  abs_le.mpr ⟨by linarith [x.property.1, y.property.2],
    by linarith [x.property.2, y.property.1]⟩

/-- A partition step. On a common branch, normalised coordinates expand
by at least two, and by at least the designated weight. -/
structure Alphabet (P : ℕ → ℝ) where
  digit : UnitI → ℕ
  shift : UnitI → UnitI
  stretch : ∀ x y, digit x = digit y → 2 * gap x y ≤ gap (shift x) (shift y)
  weight : ∀ x y, digit x = digit y → P (digit x) * gap x y ≤ gap (shift x) (shift y)

def partialSum (f : ℕ → ℝ) (i : ℕ) := ∑ j ∈ Finset.range i, f j

lemma partition_step (f : ℕ → ℝ) (hf : ∀ i, 0 < f i) {N : ℕ}
    (hN : 1 ≤ partialSum f N) (x : UnitI) :
    ∃ i : ℕ, ∃ t : UnitI, i < N ∧ x.val = partialSum f i + f i * t.val := by
  classical
  have hex : ∃ k : ℕ, x.val < partialSum f k := ⟨N, x.property.2.trans_le hN⟩
  have hlt : x.val < partialSum f (Nat.find hex) := Nat.find_spec hex
  have hle := Nat.find_min' hex (x.property.2.trans_le hN)
  have hlo : 0 < Nat.find hex := by
    by_contra! hcon
    rw [Nat.eq_zero_of_le_zero hcon] at hlt
    simp [partialSum] at hlt
    exact hlt.not_ge x.property.1
  let i := Nat.find hex - 1
  have hi : i + 1 = Nat.find hex := Nat.sub_add_cancel hlo
  have h0 : partialSum f i ≤ x.val := not_lt.mp (Nat.find_min hex (m := i) (by omega))
  have h1 : x.val < partialSum f i + f i := by
    rw [← hi] at hlt
    simpa [partialSum, Finset.sum_range_succ] using hlt
  let t := (x.val - partialSum f i) / f i
  have ht : t ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h0) (hf i).le, (div_lt_one (hf i)).mpr (by linarith)⟩
  refine ⟨i, ⟨t, ht⟩, by omega, ?_⟩
  change x.val = partialSum f i + f i * ((x.val - partialSum f i) / f i)
  rw [mul_div_cancel₀ _ (hf i).ne', add_sub_cancel]

theorem alphabet_of_sum {P : ℕ → ℝ} (hP : ∀ i, 2 ≤ P i) {N : ℕ}
    (hN : 1 ≤ partialSum (fun i => 1 / P i) N) :
    ∃ a : Alphabet P, ∀ x, a.digit x < N := by
  have hp (i) : 0 < P i := by linarith [hP i]
  choose k t hk he using partition_step (fun i => 1 / P i)
    (fun i => by have := hp i; positivity) hN
  have h (x y : UnitI) (hxy : k x = k y) : P (k x) * gap x y = gap (t x) (t y) := by
    have h1 := he y
    rw [← hxy] at h1
    have h2 : x.val - y.val = (1 / P (k x)) * ((t x).val - (t y).val) := by
      linarith only [he x, h1]
    unfold gap
    have h3 := hp (k x)
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 1 / P (k x)), ← mul_assoc]
    field_simp
  exact ⟨⟨k, t, fun x y hxy =>
    (mul_le_mul_of_nonneg_right (hP _) (gap_nonneg x y)).trans_eq (h x y hxy),
    fun x y hxy => (h x y hxy).le⟩, hk⟩

lemma binary_alphabet (j : ℕ) :
    ∃ a : Alphabet (fun _ => 2), ∀ x, j ≤ a.digit x ∧ a.digit x ≤ j + 1 := by
  obtain ⟨a, ha⟩ := alphabet_of_sum (P := fun _ => 2) (fun _ => le_rfl) (N := 2)
    (by norm_num [partialSum, Finset.sum_range_succ])
  refine ⟨⟨fun x => j + a.digit x, a.shift,
    fun x y h => a.stretch x y (Nat.add_left_cancel h),
    fun x y h => a.weight x y (Nat.add_left_cancel h)⟩, ?_⟩
  intro x
  change j ≤ j + a.digit x ∧ j + a.digit x ≤ j + 1
  have := ha x
  omega

/-- The factor on the branch labelled i, with time proportional to i+1. -/
def factor (A : ℝ) (i : ℕ) := A * ((i : ℝ) + 1) ^ (5 / 3 : ℝ)

lemma factor_ge {A : ℝ} (hA : 1 ≤ A) (i : ℕ) : 1 ≤ factor A i :=
  one_le_mul_of_one_le_of_one_le hA (one_le_rpow (by simp) (by norm_num))

lemma factor_mono {A : ℝ} (hA : 1 ≤ A) : Monotone (factor A) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1) (by norm_num)) (by linarith)

/-- Divergence at the endpoint persists as a strict finite inequality
at an exponent strictly above 3/5. -/
theorem finite_pressure {A : ℝ} (hA : 1 ≤ A) :
    ∃ s ∈ Ioo (3 / 5 : ℝ) 1, ∃ N : ℕ,
      1 ≤ partialSum (fun i => 1 / (2 * factor A i ^ s)) N := by
  have ha : 0 < A := by linarith
  obtain ⟨N, hN⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (2 * A ^ (3 / 5 : ℝ)))).exists
  let F (s : ℝ) := partialSum (fun i => 1 / (2 * factor A i ^ s)) N
  have h1 : 1 < F (3 / 5) := by
    have h2 : F (3 / 5) * (2 * A ^ (3 / 5 : ℝ)) = ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1) := by
      unfold F partialSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold factor
      rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul (by positivity),
        show (5 / 3 : ℝ) * (3 / 5) = 1 by norm_num, Real.rpow_one]
      field_simp
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2 * A ^ (3 / 5 : ℝ))
    rw [one_mul, h2]
    exact hN
  have hc : Continuous F := by
    unfold F partialSum
    refine continuous_finsetSum _ fun i _ => ?_
    have hp : 0 < factor A i := by linarith [factor_ge hA i]
    fun_prop (disch := (intros; positivity))
  have h3 : ∀ᶠ s in 𝓝[>] (3 / 5 : ℝ), 1 < F s :=
    (hc.continuousAt.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hs'⟩ := (h3.and (Ioo_mem_nhdsGT (by norm_num : (3 / 5 : ℝ) < 1))).exists
  exact ⟨s, hs', N, hs.le⟩

end ThreeBody.SitnikovSize

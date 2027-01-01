import ThreeBody.SitnikovSize.SegmentClock

/-!
Digit positions for a variable grid. As in NeighbourCode, a block
has an even number of ordinary flights and then one opposite pair.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

namespace Grid
variable {R : ℝ} {h N : ℕ} (g : Grid R h N)

def beginAt : ℕ → ℕ
  | 0 => 0
  | k+1 => beginAt k + ordinary h (g.level k) + 2

def pair (k : ℕ) := g.beginAt k + ordinary h (g.level k)

lemma beginAt_succ (k : ℕ) : g.beginAt (k+1) = g.pair k + 2 := rfl
lemma beginAt_le (k : ℕ) : g.beginAt k ≤ g.pair k := Nat.le_add_right _ _

lemma increasing : StrictMono (g.beginAt) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [g.beginAt_succ]
  have := g.beginAt_le k
  omega

lemma pair_even (k : ℕ) : Even (g.pair k) := by
  have he (j : ℕ) : Even (ordinary h (g.level j)) := even_two_mul _
  have hx : Even (g.beginAt k) := by
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih => exact (ih.add (he k)).add even_two
  exact hx.add (he k)

/-- Decompose every digit index into its unique block. -/
lemma address (i : ℕ) : ∃ k, g.beginAt k ≤ i ∧ i < g.beginAt (k+1) := by
  have hex : ∃ k : ℕ, i < g.beginAt k :=
    ⟨i+1,lt_of_lt_of_le (Nat.lt_succ_self i) ((g.increasing).id_le _)⟩
  have ht := Nat.find_spec hex
  have hp : 0 < Nat.find hex := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,beginAt] at ht
    omega
  refine ⟨Nat.find hex-1,le_of_not_gt (Nat.find_min hex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel hp]

def blockOf (i : ℕ) := Classical.choose (g.address i)

lemma block_spec (i : ℕ) : g.beginAt (g.blockOf i) ≤ i ∧ i < g.beginAt (g.blockOf i+1) :=
  Classical.choose_spec (g.address i)

lemma block_eq {k i : ℕ} (hi : g.beginAt k ≤ i) (hj : i < g.beginAt (k+1)) :
    g.blockOf i = k := by
  obtain ⟨ha,hb⟩ := g.block_spec i
  have hh := (g.increasing).lt_iff_lt.mp (ha.trans_lt hj)
  have he := (g.increasing).lt_iff_lt.mp (hi.trans_lt hb)
  omega

def bank (i : ℕ) : ℝ :=
  if i ≤ g.pair (g.blockOf i)
  then 2^(i-g.beginAt (g.blockOf i))
  else reserve h (g.level (g.blockOf i))

lemma bank_ge (i : ℕ) : 1 ≤ g.bank i := by
  unfold bank
  split
  · exact one_le_pow₀ (by norm_num)
  · exact reserve_ge _ _

lemma bank_pair (k : ℕ) : g.bank (g.pair k) = reserve h (g.level k) ^ 2 := by
  rw [bank,g.block_eq (g.beginAt_le k) (by rw [g.beginAt_succ]; omega),ite_eq_left le_rfl]
  rw [pair,Nat.add_sub_cancel_left,ordinary,mul_comm, pow_mul]
  rfl

lemma bank_last (k : ℕ) : g.bank (g.pair k+1) = reserve h (g.level k) := by
  have h₀ := g.beginAt_le k
  rw [bank,g.block_eq (k := k) (by omega) (by rw [g.beginAt_succ]; omega), ite_eq_right (by omega)]

lemma bank_reset (k : ℕ) : g.bank (g.pair k+2) = 1 := by
  rw [← g.beginAt_succ,bank,g.block_eq le_rfl ((g.increasing) (Nat.lt_succ_self _)),
    ite_eq_left (g.beginAt_le (k+1)),Nat.sub_self,pow_zero]

lemma bank_next {k i : ℕ} (lo : g.beginAt k ≤ i) (hi : i < g.pair k) :
    g.bank (i+1) = 2*g.bank i := by
  rw [bank,g.block_eq (k := k) (by omega) (by rw [g.beginAt_succ]; omega),ite_eq_left (by omega)]
  rw [bank,g.block_eq lo (by rw [g.beginAt_succ]; omega),ite_eq_left hi.le,
    show i+1-g.beginAt k = i-g.beginAt k+1 by omega, pow_succ,mul_comm]

lemma plain_cost (k : ℕ) :
    2 + ordinary h (g.level k) * N + 1 + 2 ≤ allowance N (g.level k) := by
  have hm := g.high k
  have ht := Nat.mul_le_mul_right N (show h ≤ g.level k by omega)
  unfold ordinary allowance
  nlinarith only [hm,ht,Nat.zero_le N]

lemma max_price (k : ℕ) : span N (g.level k) ≤ base 1 (g.level k) := by
  have hu := (base_bounds (by norm_num : (0:ℝ) ≤ 1) (g.level k)).1
  rw [pulse_eq] at hu
  have hi := g.fee k
  have he : (allowance N (g.level k):ℝ) ≤ (g.level k:ℝ)^2 := by exact_mod_cast hi
  suffices (span N (g.level k):ℝ) ≤ (base 1 (g.level k):ℝ) by exact_mod_cast this
  unfold span
  push_cast
  linarith only [hu,he,sq_nonneg (g.level k:ℝ),Nat.cast_nonneg (α := ℝ) (g.level k)]

end Grid
end ThreeBody.SitnikovSize.Twin.Segment

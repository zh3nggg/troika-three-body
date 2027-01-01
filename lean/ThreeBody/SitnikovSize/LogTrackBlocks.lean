import ThreeBody.SitnikovSize.LogTrackTargets

/-!
Logarithmically many ordinary symbols build credit for the last two
symbols of each block. The ordinary length is even, fixing both signs.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.LogTrack
open Real Set Tracking

/-- The ordinary part has even length, keeping the side assignment constant. -/
def ordinary (h k : ℕ) := 2 * stride h k

def offset (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => offset h k + ordinary h k + 2

def lastPair (h k : ℕ) := offset h k + ordinary h k

lemma offset_succ (h k : ℕ) : offset h (k+1) = lastPair h k + 2 := rfl
lemma offset_le (h k : ℕ) : offset h k ≤ lastPair h k := Nat.le_add_right _ _

lemma offset_mono (h : ℕ) : StrictMono (offset h) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [offset_succ]
  have := offset_le h k
  omega

lemma pair_even (h k : ℕ) : Even (lastPair h k) := by
  have he (j : ℕ) : Even (ordinary h j) := even_two_mul _
  have hx : Even (offset h k) := by
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih => exact (ih.add (he k)).add even_two
  exact hx.add (he k)

/-- Decompose every digit index into its unique block. -/
lemma address (h i : ℕ) : ∃ k, offset h k ≤ i ∧ i < offset h (k+1) := by
  have hex : ∃ k : ℕ, i < offset h k :=
    ⟨i+1,lt_of_lt_of_le (Nat.lt_succ_self i) ((offset_mono h).id_le _)⟩
  have ht := Nat.find_spec hex
  have hp : 0 < Nat.find hex := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,offset] at ht
    omega
  refine ⟨Nat.find hex-1,le_of_not_gt (Nat.find_min hex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel hp]

def block (h i : ℕ) := Classical.choose (address h i)

lemma block_spec (h i : ℕ) : offset h (block h i) ≤ i ∧ i < offset h (block h i+1) :=
  Classical.choose_spec (address h i)

lemma block_eq {h k i : ℕ} (hi : offset h k ≤ i) (hj : i < offset h (k+1)) :
    block h i = k := by
  obtain ⟨ha,hb⟩ := block_spec h i
  have hh := (offset_mono h).lt_iff_lt.mp (ha.trans_lt hj)
  have he := (offset_mono h).lt_iff_lt.mp (hi.trans_lt hb)
  omega

def account (h i : ℕ) : ℝ :=
  if i ≤ lastPair h (block h i)
  then 2^(i-offset h (block h i))
  else reserve h (block h i)

lemma account_ge (h i : ℕ) : 1 ≤ account h i := by
  unfold account
  split
  · exact one_le_pow₀ (by norm_num)
  · exact reserve_ge _ _

lemma account_pair (h k : ℕ) : account h (lastPair h k) = reserve h k ^ 2 := by
  rw [account,block_eq (offset_le h k) (by rw [offset_succ]; omega),ite_eq_left le_rfl]
  rw [lastPair,Nat.add_sub_cancel_left,ordinary,mul_comm, pow_mul]
  rfl

lemma account_last (h k : ℕ) : account h (lastPair h k+1) = reserve h k := by
  have h₀ := offset_le h k
  rw [account,block_eq (k := k) (by omega) (by rw [offset_succ]; omega), ite_eq_right (by omega)]

lemma account_reset (h k : ℕ) : account h (lastPair h k+2) = 1 := by
  rw [← offset_succ,account,block_eq le_rfl ((offset_mono h) (Nat.lt_succ_self _)),
    ite_eq_left (offset_le h (k+1)),Nat.sub_self,pow_zero]

lemma account_next {h k i : ℕ} (lo : offset h k ≤ i) (hi : i < lastPair h k) :
    account h (i+1) = 2*account h i := by
  rw [account,block_eq (k := k) (by omega) (by rw [offset_succ]; omega),ite_eq_left (by omega)]
  rw [account,block_eq lo (by rw [offset_succ]; omega),ite_eq_left hi.le,
    show i+1-offset h k = i-offset h k+1 by omega, pow_succ,mul_comm]

end ThreeBody.SitnikovSize.LogTrack

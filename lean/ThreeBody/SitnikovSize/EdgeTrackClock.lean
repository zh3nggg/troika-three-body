import ThreeBody.SitnikovSize.LogTrackClock
import ThreeBody.SitnikovSize.Schedule

/-!
For a single preferred end, the long digit can grow doubly exponentially
in the block index. Only exponentially many ordinary letters are needed
to pay its logarithmic cost.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.EdgeTrack
open Real Set

def tick (k : ℕ) : ℕ := 2^k
def peak (k : ℕ) : ℕ := 2^tick k
def stride (h k : ℕ) := h+2*tick k
def reserve (h k : ℕ) : ℝ := 2^stride h k
def base (F : Bool) (k : ℕ) := if F then peak k else 0

lemma reserve_ge (h k : ℕ) : 1 ≤ reserve h k := one_le_pow₀ (by norm_num)
lemma tick_ge (k : ℕ) : 1 ≤ tick k := Nat.succ_le_of_lt (by unfold tick; positivity)
lemma tick_le (k : ℕ) : k ≤ tick k := Nat.lt_two_pow_self.le
lemma peak_ge (k : ℕ) : tick k ≤ peak k := Nat.lt_two_pow_self.le
lemma tick_one (k : ℕ) : (1:ℝ) ≤ tick k := by exact_mod_cast tick_ge k
lemma peak_one (k : ℕ) : (1:ℝ) ≤ peak k := by exact_mod_cast (tick_ge k).trans (peak_ge k)

lemma tick_succ (k : ℕ) : (tick (k+1):ℝ) = 2*tick k := by
  simp [tick,pow_succ,mul_comm]

lemma peak_succ (k : ℕ) : 2*(peak k:ℝ) ≤ peak (k+1) := by
  have hh : tick k+1 ≤ tick (k+1) := by
    have := tick_ge k
    simp only [tick,pow_succ] at *
    omega
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  rw [pow_succ,mul_comm] at hu
  exact_mod_cast hu

lemma tick_log {k : ℕ} {t : ℝ} (h : (peak k:ℝ) ≤ t) :
    (tick k:ℝ) ≤ 2*LogTrack.ell t := by
  have hh := Real.log_le_log (zero_lt_one.trans_le (peak_one k))
    (h.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)))
  rw [peak,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  unfold LogTrack.ell
  linarith only [hh,mul_le_mul_of_nonneg_right log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (tick k)),tick_one k]

lemma pair_large (F : Bool) (j k : ℕ) (hk : j ≤ k) :
    j ≤ base (!F) k ∨ j ≤ base F k := by
  have hh := (hk.trans (tick_le k)).trans (peak_ge k)
  cases F <;> simp [base,hh]

lemma base_hi (F : Bool) (k : ℕ) : (↑(base F k+1:ℕ):ℝ)+1 ≤ 3*(peak k:ℝ) := by
  have hh : base F k ≤ peak k := by cases F <;> simp [base]
  have hu : (base F k:ℝ) ≤ peak k := by exact_mod_cast hh
  push_cast
  linarith only [hu,peak_one k]

lemma cap {A s : ℝ} (hA : 1 ≤ A) (hs : s ≤ 1) :
    ∃ h : ℕ, ∀ k : ℕ, ∀ F : Bool, factor A (base F k+1) ^ s ≤ reserve h k := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (9*A) (show (1:ℝ) < 2 by norm_num)
  refine ⟨h,fun k F => ?_⟩
  calc
    _ ≤ factor A (base F k+1) := rpow_le_self_of_one_le (factor_ge hA _) hs
    _ ≤ A * ((↑(base F k+1:ℕ):ℝ)+1)^2 := by
      unfold factor
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le
        (by linarith only [Nat.cast_nonneg (α := ℝ) (base F k+1)]) (by norm_num)
    _ ≤ A * (3*(peak k:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (base_hi F k) 2)
        (zero_le_one.trans hA)
    _ = 9*A * (peak k:ℝ)^2 := by ring
    _ ≤ 2^h * (peak k:ℝ)^2 := mul_le_mul_of_nonneg_right hh.le (by positivity)
    _ = _ := by rw [reserve,stride,pow_add,mul_comm 2 (tick k),pow_mul,peak]; push_cast; rfl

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

lemma ordinary_hi (h k : ℕ) : (ordinary h k:ℝ) ≤ (2*h+4)*tick k := by
  unfold ordinary stride
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (tick_one k) (Nat.cast_nonneg (α := ℝ) h)]

end ThreeBody.SitnikovSize.EdgeTrack

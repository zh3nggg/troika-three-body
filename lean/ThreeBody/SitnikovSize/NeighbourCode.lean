import ThreeBody.SitnikovSize.Schedule

/-!
Directed long excursions at the end of blocks. The two exceptional digits
are consecutive and assigned to opposite sides of the plane. The sum of
their target lengths telescopes to a cubic in the number of blocks.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real Set

/-- Target total time in block k, in units of the window spacing. -/
def pulse (k : ℕ) : ℝ := ((k : ℝ)+1)^3 - (k:ℝ)^3

lemma pulse_eq (k : ℕ) : pulse k = 3*(k:ℝ)^2 + 3*k + 1 := by unfold pulse; ring

lemma pulse_pos (k : ℕ) : 0 < pulse k := by rw [pulse_eq]; positivity

/-- The extra unit compensates both rounding down and the dating error. -/
def base (ρ : ℝ) (k : ℕ) := ⌊ρ*pulse k⌋₊+1

lemma base_bounds {ρ : ℝ} (h : 0 ≤ ρ) (k : ℕ) :
    ρ*pulse k < (base ρ k:ℝ) ∧ (base ρ k:ℝ) ≤ ρ*pulse k + 1 := by
  unfold base
  push_cast
  exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le
    (mul_nonneg h (pulse_pos _).le)) 1⟩

/-- The ordinary part has even length, keeping the side assignment constant. -/
def ordinary (h k : ℕ) := 2*(h+4*k)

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

def reserve (h k : ℕ) : ℝ := 2^(h+4*k)

lemma reserve_ge (h k : ℕ) : 1 ≤ reserve h k := one_le_pow₀ (by norm_num)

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

/-- A linear number of ordinary steps can pay for two quadratic excursions,
uniformly even when one side has assigned fraction zero. -/
lemma budget {A s : ℝ} (hA : 1 ≤ A) (hs : s ≤ 1) :
    ∃ h : ℕ, ∀ k : ℕ, ∀ ρ ∈ Icc (0:ℝ) 1, factor A (base ρ k+1) ^ s ≤ reserve h k := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (36*A) (show (1:ℝ) < 2 by norm_num)
  refine ⟨h,fun k ρ hρ => ?_⟩
  have hu := (base_bounds hρ.1 k).2
  have hl := mul_le_of_le_one_left (pulse_pos k).le hρ.2
  rw [pulse_eq] at hl hu
  have hk : (k:ℝ)+1 ≤ 2^k := by
    clear hu hl
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,Nat.cast_nonneg (α := ℝ) k]
  have ht : ((↑(base ρ k+1:ℕ):ℝ)+1) ≤ 6*(2^k:ℝ)^2 := by
    push_cast
    linarith only [hu,hl,pow_le_pow_left₀ (by positivity) hk 2,
      Nat.cast_nonneg (α := ℝ) k,sq_nonneg (k:ℝ)]
  calc
    _ ≤ factor A (base ρ k+1) := rpow_le_self_of_one_le (factor_ge hA _) hs
    _ ≤ A * ((↑(base ρ k+1:ℕ):ℝ)+1)^2 := by
      unfold factor
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) (base ρ k+1)]) (by norm_num)
    _ ≤ A * (6*(2^k:ℝ)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (zero_le_one.trans hA)
    _ = 36*A * (2^k:ℝ)^4 := by ring
    _ ≤ 2^h * (2^k:ℝ)^4 := mul_le_mul_of_nonneg_right hh.le (by positivity)
    _ = _ := by rw [reserve,pow_add,mul_comm 4 k,pow_mul]

end ThreeBody.SitnikovSize.Neighbour

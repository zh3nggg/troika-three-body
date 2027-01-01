import ThreeBody.SitnikovSize.LogTrackClock
import ThreeBody.SitnikovSize.Schedule

/-!
Each block ends with two flights of opposite signs. Their requested times
are the complementary increments of a target on the nominal time grid.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.LogTrack
open Real Set Tracking

def nominal (R : ℝ) (k : ℕ) := R*clock k
def increment (F : Target) (R : ℝ) (k : ℕ) :=
  F (nominal R (k+1)) - F (nominal R k)

lemma increment_pair (F : Target) (R : ℝ) (k : ℕ) :
    increment F.flip R k + increment F R k = R*pulse k := by
  simp only [increment,nominal,pulse,Target.flip_apply]
  ring

lemma increment_pos (F : Target) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    0 ≤ increment F R k := by
  have hh : 0 ≤ pulse k := (by positivity : 0 ≤ 2*(k:ℝ)+1).trans (pulse_lo k)
  exact (F.step (mul_le_mul_of_nonneg_left (sub_nonneg.mp hh) hR.le)).1

def slots (F : Target) (R : ℝ) (k : ℕ) := increment F R k / R

lemma slots_pos (F : Target) {R : ℝ} (hR : 0 < R) (k : ℕ) : 0 ≤ slots F R k :=
  div_nonneg (increment_pos F hR k) hR.le

lemma slots_pair (F : Target) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    slots F.flip R k + slots F R k = pulse k := by
  rw [slots,slots,← add_div,increment_pair,mul_div_cancel_left₀ _ hR.ne']

def base (F : Target) (R : ℝ) (k : ℕ) := ⌊slots F R k⌋₊+1

lemma base_bounds (F : Target) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    slots F R k < (base F R k:ℝ) ∧ (base F R k:ℝ) ≤ slots F R k + 1 := by
  unfold base
  push_cast
  exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le (slots_pos F hR k)) 1⟩

lemma pair_large (F : Target) {R : ℝ} (hR : 0 < R) (j k : ℕ) (hk : j ≤ k) :
    j ≤ base F.flip R k ∨ j ≤ base F R k := by
  by_contra! h
  have hc : (base F.flip R k:ℝ) < k := by exact_mod_cast h.1.trans_le hk
  have hd : (base F R k:ℝ) < k := by exact_mod_cast h.2.trans_le hk
  linarith only [(base_bounds F.flip hR k).1,(base_bounds F hR k).1,
    hc,hd,slots_pair F hR k,pulse_lo k]

lemma base_hi (F : Target) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (↑(base F R k+1:ℕ):ℝ)+1 ≤ 9*((k:ℝ)+1)^2 := by
  have hh := pulse_hi k
  unfold budget at hh
  have hu := mul_le_mul_of_nonneg_left (ell_le (Nat.cast_nonneg k))
    (show 0 ≤ (k:ℝ)+1 by positivity)
  push_cast
  linarith only [(base_bounds F hR k).2,slots_pair F hR k,slots_pos F.flip hR k,
    hh,hu,Nat.cast_nonneg (α := ℝ) k,sq_nonneg (k:ℝ)]

lemma cap {A s R : ℝ} (hA : 1 ≤ A) (hs : s ≤ 1) (hR : 0 < R) :
    ∃ h : ℕ, ∀ k : ℕ, ∀ F : Target, factor A (base F R k+1) ^ s ≤ reserve h k := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (81*A) (show (1:ℝ) < 2 by norm_num)
  refine ⟨h,fun k F => ?_⟩
  calc
    _ ≤ factor A (base F R k+1) := rpow_le_self_of_one_le (factor_ge hA _) hs
    _ ≤ A * ((↑(base F R k+1:ℕ):ℝ)+1)^2 := by
      unfold factor
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le
        (by linarith only [Nat.cast_nonneg (α := ℝ) (base F R k+1)]) (by norm_num)
    _ ≤ A * (9*((k:ℝ)+1)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (base_hi F hR k) 2)
        (zero_le_one.trans hA)
    _ = 81*A * ((k:ℝ)+1)^4 := by ring
    _ ≤ 2^h * ((k:ℝ)+1)^4 := mul_le_mul_of_nonneg_right hh.le (by positivity)
    _ ≤ _ := reserve_lo _ _

lemma timed_digit (F : Target) {R W t : ℝ} (hR : 0 < R) (hW : W ≤ R) {k j : ℕ}
    (hj : j ∈ Icc (base F R k) (base F R k+1))
    (ht : |t - R*((j:ℝ)+1)| ≤ W) :
    increment F R k ≤ t ∧ t ≤ increment F R k + 4*R := by
  have hlo : (base F R k:ℝ) ≤ j := by exact_mod_cast hj.1
  have hhi : (j:ℝ) ≤ base F R k + (1:ℝ) := by exact_mod_cast hj.2
  obtain ⟨ha,hb⟩ := base_bounds F hR k
  have h₁ := mul_le_mul_of_nonneg_left (ha.le.trans hlo) hR.le
  have h₂ := mul_le_mul_of_nonneg_left (hhi.trans (add_le_add_left hb 1)) hR.le
  have hx : R * slots F R k = increment F R k := mul_div_cancel₀ _ hR.ne'
  rw [abs_le] at ht
  constructor <;> linarith only [hW,h₁,h₂,hx,ht.1,ht.2]

end ThreeBody.SitnikovSize.LogTrack

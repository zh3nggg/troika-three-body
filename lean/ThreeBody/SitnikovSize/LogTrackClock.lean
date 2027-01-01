import ThreeBody.SitnikovSize.TrackingControl
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Nominal block endpoints grow as k² log k. A block has only logarithmically
many ordinary symbols and hence uses an error scale of order k log k.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.LogTrack
open Real Set Tracking

def ell (t : ℝ) := 1 + Real.log (t+1)
def clock (n : ℕ) := (n:ℝ)^2*ell n
def budget (n : ℕ) := ((n:ℝ)+1)*ell n
def pulse (n : ℕ) := clock (n+1)-clock n
def scale (t : ℝ) := √(t*ell t)

lemma ell_ge {t : ℝ} (ht : 0 ≤ t) : 1 ≤ ell t :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith))

lemma ell_le {t : ℝ} (ht : 0 ≤ t) : ell t ≤ t+1 := by
  unfold ell
  linarith only [log_le_sub_one_of_pos (show 0 < t+1 by positivity)]

lemma ell_mono {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) : ell t ≤ ell u := by
  unfold ell
  gcongr

lemma ell_step (n : ℕ) : (ell ((n:ℝ)+1)-ell n)*((n:ℝ)+1) ≤ 1 := by
  have hx : 0 < (n:ℝ)+1 := by positivity
  have hh := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1+1)/((n:ℝ)+1) by positivity)
  rw [Real.log_div (by positivity) hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at hh
  unfold ell
  linarith only [hh]

lemma ell_succ (n : ℕ) : ell ((n:ℝ)+1) ≤ 2*ell n := by
  have hu := ell_mono (Nat.cast_nonneg n) (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
  linarith only [ell_step n,ell_ge (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)]

lemma ell_one (n : ℕ) : 1 ≤ ell n := ell_ge (Nat.cast_nonneg n)
lemma ell_pos (n : ℕ) : 0 < ell n := zero_lt_one.trans_le (ell_one n)

lemma budget_pos (n : ℕ) : 0 < budget n := mul_pos (by positivity) (ell_pos n)

lemma budget_lo (n : ℕ) : ell n ≤ budget (n+1)-budget n := by
  have hu := ell_mono (Nat.cast_nonneg n) (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
  unfold budget
  rw [Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)+1+1 by positivity)]

lemma budget_hi (n : ℕ) : budget (n+1) ≤ 4*budget n := by
  unfold budget
  rw [Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left (ell_succ n) (show 0 ≤ (n:ℝ)+1+1 by positivity),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (ell_pos n).le]

lemma pulse_lo (n : ℕ) : 2*(n:ℝ)+1 ≤ pulse n := by
  have hu := ell_mono (Nat.cast_nonneg n) (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
  unfold pulse clock
  rw [Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg ((n:ℝ)+1)),
    mul_le_mul_of_nonneg_left (ell_one n) (show 0 ≤ 2*(n:ℝ)+1 by positivity)]

lemma pulse_hi (n : ℕ) : pulse n ≤ 6*budget n := by
  have he := ell_step n
  have hu := ell_mono (Nat.cast_nonneg n) (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
  have hl := ell_one n
  have hn := Nat.cast_nonneg (α := ℝ) n
  unfold pulse clock budget
  rw [Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left (ell_succ n) (show 0 ≤ 2*(n:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left he hn, mul_le_mul_of_nonneg_left hu hn,
    mul_le_mul_of_nonneg_left hl hn,hl,hn]

lemma time_scale {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : clock n ≤ t) :
    budget n ≤ 2*scale t := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n:ℝ) ≤ t := by
    apply le_trans _ ht
    unfold clock
    exact (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith only [h₁]).trans
      (le_mul_of_one_le_right (sq_nonneg _) (ell_one n))
  have h₃ : 0 ≤ t := (Nat.cast_nonneg n).trans h₂
  have h₄ : (n:ℝ)*ell n ≤ scale t := by
    apply le_of_sq_le_sq _ (by unfold scale; positivity)
    rw [scale,sq_sqrt (mul_nonneg h₃ (zero_le_one.trans (ell_ge h₃)))]
    have hh := mul_le_mul ht (ell_mono (Nat.cast_nonneg n) h₂) (ell_pos n).le h₃
    unfold clock at hh
    linarith only [hh]
  unfold budget
  linarith only [h₄,mul_le_mul_of_nonneg_right h₁ (ell_pos n).le]

def stride (h k : ℕ) := h+8*⌊ell k⌋₊
def reserve (h k : ℕ) : ℝ := 2^stride h k

lemma reserve_ge (h k : ℕ) : 1 ≤ reserve h k := one_le_pow₀ (by norm_num)

lemma stride_le (h k : ℕ) : (stride h k:ℝ) ≤ (h+8)*ell k := by
  unfold stride
  push_cast
  linarith only [Nat.floor_le (ell_pos k).le,
    mul_le_mul_of_nonneg_left (ell_one k) (Nat.cast_nonneg (α := ℝ) h)]

lemma reserve_lo (h k : ℕ) : (2:ℝ)^h * ((k:ℝ)+1)^4 ≤ reserve h k := by
  let m := ⌊ell k⌋₊
  have hm : Real.log ((k:ℝ)+1) ≤ (m:ℝ) := by
    have hh : ell k < (m:ℝ)+1 := Nat.lt_floor_add_one _
    unfold ell at hh
    linarith
  have hk : (k:ℝ)+1 ≤ (2:ℝ)^(2*m) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    push_cast
    linarith only [hm,mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α := ℝ) m]
  have hh := pow_le_pow_left₀ (by positivity) hk 4
  change _ ≤ (2:ℝ)^(h+8*m)
  rw [pow_add,show 8*m=2*m*4 by omega,pow_mul (2:ℝ) (2*m)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end ThreeBody.SitnikovSize.LogTrack

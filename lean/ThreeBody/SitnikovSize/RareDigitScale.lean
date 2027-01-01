import ThreeBody.SitnikovSize.Schedule

/-!
Digit ranges for sparse flights. A complete scale has as many options as
its lower endpoint. Its cost is paid from the preceding scale.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit
open Real Set

def exponent (b : ℕ) : ℝ := 3/(10*(b:ℝ))
def radix (m b k : ℕ) := m^(b^k)

variable {A : ℝ} {m b k i : ℕ}

lemma exponent_pos (hb : 2 ≤ b) : 0 < exponent b := by
  have hb' : 0 < b := by omega
  unfold exponent
  positivity

lemma radix_next (m b k : ℕ) : radix m b (k+1) = radix m b k ^ b := by
  rw [radix,radix,pow_succ,pow_mul]

lemma radix_ge (hb : 2 ≤ b) (m k : ℕ) : m ≤ radix m b k :=
  Nat.le_pow (pow_pos (by omega : 0 < b) k)

lemma radix_index (hb : 2 ≤ b) (hm : 2 ≤ m) (k : ℕ) : k ≤ radix m b k :=
  (Nat.lt_pow_self hb).le.trans (Nat.lt_pow_self hm).le

lemma range_alphabet (m : ℕ) (hm : 2 ≤ m) :
    ∃ a : Alphabet (fun _ => (m:ℝ)), ∀ x, m ≤ a.digit x ∧ a.digit x < 2*m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨a,ha⟩ := alphabet_of_sum (P := fun _ => (m:ℝ)) (fun _ => hm') (N := m) (by
    have h : (m:ℝ) ≠ 0 := by linarith
    simp [partialSum,h])
  refine ⟨⟨fun x => m + a.digit x,a.shift,
    fun x y h => a.stretch x y (Nat.add_left_cancel h),
    fun x y h => a.weight x y (Nat.add_left_cancel h)⟩, ?_⟩
  intro x
  change m ≤ m+a.digit x ∧ m+a.digit x < 2*m
  have := ha x
  omega

lemma scale_cost (hA : 1 ≤ A) (hb : 2 ≤ b) (hm : (2*A)^2 ≤ (m:ℝ))
    (hi : i < 2*m^b) : factor A i ^ exponent b ≤ m := by
  have ha := zero_lt_one.trans_le hA
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (b:ℝ) ≠ 0 := by linarith
  have hs : exponent b ≤ 1 := by
    unfold exponent
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : (5/3:ℝ)*exponent b = 1/(2*(b:ℝ)) := by
    unfold exponent
    field_simp
    ring
  have hr : 1/(2*(b:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₀ : (i:ℝ)+1 ≤ 2*(m:ℝ)^b := by exact_mod_cast hi
  have hsqrt : 2*A ≤ √(m:ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hm
  unfold factor
  rw [Real.mul_rpow ha.le (by positivity),← Real.rpow_mul (by positivity),he]
  calc
    _ ≤ A * (2*(m:ℝ)^b)^(1/(2*(b:ℝ))) :=
      mul_le_mul (rpow_le_self_of_one_le hA hs) (Real.rpow_le_rpow (by positivity) h₀
        (by positivity)) (by positivity) ha.le
    _ ≤ A * (2*√(m:ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by positivity),
        show (b:ℝ)*(1/(2*(b:ℝ))) = 1/2 by field_simp,← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (rpow_le_self_of_one_le (by norm_num) hr) (Real.sqrt_nonneg _)) ha.le
    _ = (2*A)*√(m:ℝ) := by ring
    _ ≤ √(m:ℝ)*√(m:ℝ) := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

lemma scale_choice (A : ℝ) :
    ∃ m : ℕ, 3 ≤ m ∧ (2*A)^2 ≤ (m:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (3:ℝ) ((2*A)^2))
  refine ⟨m, ?_, (le_max_right _ _).trans hm.le⟩
  exact_mod_cast (le_max_left _ _).trans hm.le

end ThreeBody.SitnikovSize.RareDigit

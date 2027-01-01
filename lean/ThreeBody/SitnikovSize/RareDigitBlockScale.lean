import ThreeBody.SitnikovSize.RareDigitScale

/-!
Repeat each positive scale for q consecutive pairs of flights.
The balance gains one power of the base per pair. Its exponent runs from
q to 2q, the latter coinciding with q at the next squared base.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit.Block
open Real Set

def base (m q n : ℕ) := radix m 2 (n/q)
def balance (m q n : ℕ) := base m q n ^ (q + n%q)
def size (m q i : ℕ) := if i%2 = 0 then m^q else base m q (i/2) ^ q

variable {m q i : ℕ} {s A : ℝ}

lemma choose_length (hs : s < 3/5) :
    ∃ q : ℕ, 0 < q ∧ 2+(q:ℝ)*(5/3*s) ≤ q := by
  have hh : 0 < 1-5/3*s := by linarith
  obtain ⟨q,hq⟩ := exists_nat_gt (2/(1-5/3*s))
  have hq' := (div_lt_iff₀ hh).mp hq
  have hq₀ := lt_trans (show 0 < 2/(1-5/3*s) by positivity) hq
  exact ⟨q,by exact_mod_cast hq₀,by linarith⟩

lemma balance_step (m : ℕ) (hq : 0 < q) (n : ℕ) :
    balance m q (n+1) = balance m q n * base m q n := by
  have hm := Nat.mod_lt n hq
  have hd := Nat.mod_add_div n q
  by_cases h : n%q+1 < q
  · have eq : n+1 = n%q+1 + q*(n/q) := by omega
    have d : (n+1)/q = n/q := by
      conv_lhs => rw [eq,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt h,zero_add]
    have r : (n+1)%q = n%q+1 := by
      conv_lhs => rw [eq,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    simp only [balance,base,d,r,← Nat.add_assoc,pow_succ]
  · have eq : n+1 = q*(n/q+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have d : (n+1)/q = n/q+1 := by rw [eq,Nat.mul_div_cancel_left _ hq]
    have r : (n+1)%q = 0 := by rw [eq,Nat.mul_mod_right]
    unfold balance base
    rw [d,r,Nat.add_zero q,radix_next,← pow_mul,
      show 2*q = q+n%q+1 by omega,pow_succ]

lemma base_ge (m q n : ℕ) : m ≤ base m q n := radix_ge le_rfl _ _

lemma balance_ge (hm : 3 ≤ m) (q n : ℕ) : base m q n ^ q ≤ balance m q n :=
  Nat.pow_le_pow_right ((show 0 < m by omega).trans_le (base_ge _ _ _)) (Nat.le_add_right _ _)

lemma block_cost (hA : 1 ≤ A) (hs : 0 < s) (hs' : s < 3/5)
    (hq : 2+(q:ℝ)*(5/3*s) ≤ q) (hm : 2*A ≤ (m:ℝ))
    (hi : i < 2*m^q) :
    factor A i ^ s * (m:ℝ) ≤ ((m^q:ℕ):ℝ) := by
  have ha := zero_lt_one.trans_le hA
  have hm₁ : 1 ≤ (m:ℝ) := by linarith
  have hm₀ := zero_lt_one.trans_le hm₁
  have h₀ : (i:ℝ)+1 ≤ 2*(m:ℝ)^q := by exact_mod_cast hi
  let t := 5/3*s
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := by unfold t; linarith
  unfold factor
  rw [Real.mul_rpow ha.le (by positivity),← Real.rpow_mul (by positivity),Nat.cast_pow]
  calc
    _ ≤ A * (2*(m:ℝ)^q)^t * m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (rpow_le_self_of_one_le hA (by linarith))
          (Real.rpow_le_rpow (by positivity) h₀ ht.le) (by positivity) ha.le) hm₀.le
    _ ≤ A * (2*(m:ℝ)^((q:ℝ)*t)) * m := by
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (rpow_le_self_of_one_le (by norm_num) ht') (by positivity)) ha.le) hm₀.le
    _ = (2*A) * ((m:ℝ)*(m:ℝ)^((q:ℝ)*t)) := by ring
    _ ≤ (m:ℝ) * ((m:ℝ)*(m:ℝ)^((q:ℝ)*t)) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (m:ℝ)^((2:ℝ)+(q:ℝ)*t) := by
      rw [Real.rpow_add hm₀,Real.rpow_two,sq,mul_assoc]
    _ ≤ (m:ℝ)^(q:ℝ) := Real.rpow_le_rpow_of_exponent_le hm₁ hq
    _ = _ := Real.rpow_natCast _ _

end ThreeBody.SitnikovSize.RareDigit.Block

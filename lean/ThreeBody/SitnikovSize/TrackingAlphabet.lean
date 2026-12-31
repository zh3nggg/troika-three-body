import ThreeBody.SitnikovSize.Alphabet

/-!
Critical-scale alphabets for feedback controlled flights.
A fixed *ratio* of upper and lower cutoffs suffices at exponent 3/5.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set

def exponent : ℝ := 3/5

lemma exponent_pos : 0 < exponent := by norm_num [exponent]

def weight (A : ℝ) (i : ℕ) := factor A i ^ exponent

lemma weight_eq {A : ℝ} (hA : 1 ≤ A) (i : ℕ) :
    weight A i = A ^ exponent * ((i:ℝ)+1) := by
  have ha := zero_le_one.trans hA
  rw [weight,factor,Real.mul_rpow ha (by positivity),← Real.rpow_mul (by positivity),
    show (5/3:ℝ) * exponent = 1 by norm_num [exponent],Real.rpow_one]

lemma weight_ge {A : ℝ} (hA : 1 ≤ A) (i : ℕ) : 1 ≤ weight A i :=
  one_le_rpow (factor_ge hA i) exponent_pos.le

lemma scale_sum {A : ℝ} (hA : 1 ≤ A) (k l : ℕ) :
    (l:ℝ) / (6*A^exponent) ≤
      partialSum (fun i => 1 / (2*weight A (k+i))) ((k+1)*2^l) := by
  have hA' := zero_lt_one.trans_le hA
  have hX : 0 < A^exponent := rpow_pos_of_pos hA' _
  unfold partialSum
  induction l with
  | zero =>
    rw [Nat.cast_zero,zero_div]
    exact Finset.sum_nonneg fun i _ =>
      div_nonneg zero_le_one (mul_nonneg (by norm_num) (zero_le_one.trans (weight_ge hA _)))
  | succ l ih =>
    let N := (k+1)*2^l
    have hn0 : 0 < N := by unfold N; positivity
    have hn : (0:ℝ) < N := by exact_mod_cast hn0
    have hk : k+1 ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
    rw [Nat.cast_succ,add_div,show (k+1)*2^(l+1) = N+N by unfold N; ring,
      Finset.sum_range_add]
    refine add_le_add ih ?_
    have he : 1 / (6*A^exponent) = ∑ _ ∈ Finset.range N, 1 / (6*A^exponent*N) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      field_simp
    rw [he]
    refine Finset.sum_le_sum fun i hi => ?_
    have hni := Finset.mem_range.mp hi
    have hc : ((k+(N+i):ℕ):ℝ)+1 ≤ 3*(N:ℝ) := by
      exact_mod_cast show k+(N+i)+1 ≤ 3*N by omega
    rw [weight_eq hA]
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hc hX.le]

/-- At every scale k the same constant bounds the ratio of the largest
allowed duration to k+1, with at least twice the critical expansion. -/
structure Family (A : ℝ) where
  C : ℕ
  ge : 1 ≤ C
  letter : ℕ → Alphabet (fun i => 2 * weight A i)
  lower : ∀ k x, k ≤ (letter k).digit x
  upper : ∀ k x, (letter k).digit x + 1 ≤ C*(k+1)

theorem family {A : ℝ} (hA : 1 ≤ A) : Nonempty (Family A) := by
  have hA' := zero_lt_one.trans_le hA
  obtain ⟨l,hl⟩ := exists_nat_ge (6 * A^exponent)
  have he (k : ℕ) : ∃ a : Alphabet (fun i => 2*weight A (k+i)),
      ∀ x, a.digit x < (k+1)*2^l := by
    refine alphabet_of_sum (fun i => by linarith only [weight_ge hA (k+i)]) ?_
    exact ((one_le_div (by positivity)).mpr hl).trans (scale_sum hA k l)
  choose a ha using he
  let c (k : ℕ) : Alphabet (fun i => 2*weight A i) :=
    ⟨fun x => k+(a k).digit x,(a k).shift,
      fun x y h => (a k).stretch x y (Nat.add_left_cancel h),
      fun x y h => (a k).weight x y (Nat.add_left_cancel h)⟩
  refine ⟨⟨2^l+1,Nat.le_add_left _ _,c,fun k x => Nat.le_add_right k _,fun k x => ?_⟩⟩
  change k+(a k).digit x+1 ≤ _
  rw [add_mul,one_mul,mul_comm (2^l)]
  have := ha k x
  omega

end ThreeBody.SitnikovSize.Tracking

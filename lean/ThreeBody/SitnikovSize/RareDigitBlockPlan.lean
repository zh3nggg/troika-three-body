import ThreeBody.SitnikovSize.RareDigitBlockScale

/-!
Large positive flights may now use any separation exponent strictly
below 3/5. For each fixed exponent the number of pairs per block is fixed.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit.Block
open Real Set

structure Plan (A s : ℝ) where
  m : ℕ
  low : 3 ≤ m
  q : ℕ
  pos : 0 < q
  F : Schedule (fun i => factor A i ^ s)
  long : ∀ k x, radix m 2 k ≤ F.code x (2*(q*k)+1)
  short : ∀ k x, F.code x (2*k) < 2*(m^q)

variable {A s : ℝ} {m q n i : ℕ}

lemma size_even (m q k : ℕ) : size m q (2*k) = m^q := by simp [size]

lemma size_odd (m q k : ℕ) : size m q (2*k+1) = base m q k ^ q := by
  rw [size,ite_eq_right (by omega),show (2*k+1)/2=k by omega]

lemma costs (hA : 1 ≤ A) (hs : 0 < s) (hs' : s < 3/5)
    (hq : 2+(q:ℝ)*(5/3*s) ≤ q) (hm : 3 ≤ m) (hm' : 2*A ≤ (m:ℝ))
    (hi : i < 2*size m q n) :
    factor A i ^ s ≤ balance m q (n/2) ∧
    factor A i ^ s * (balance m q ((n+1)/2):ℝ) ≤
      (balance m q (n/2):ℝ) * (size m q n:ℝ) := by
  have hq₀ : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega] at hq
    norm_num at hq
  have hf : 0 ≤ factor A i ^ s := by
    have := zero_lt_one.trans_le hA
    unfold factor
    positivity
  obtain ⟨k,rfl|rfl⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · rw [size_even] at hi ⊢
    rw [show (2*k)/2 = k by omega,show (2*k+1)/2=k by omega]
    have hc := block_cost hA hs hs' hq hm' hi
    have h₀ := (le_mul_of_one_le_right hf (by exact_mod_cast (show 1 ≤ m by omega))).trans hc
    have h₁ := (Nat.pow_le_pow_left (base_ge m q k) q).trans (balance_ge hm q k)
    exact ⟨h₀.trans (by exact_mod_cast h₁),
      by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h₀ (by positivity)⟩
  · rw [size_odd] at hi ⊢
    rw [show (2*k+1)/2=k by omega,show (2*k+1+1)/2=k+1 by omega,balance_step m hq₀,
      Nat.cast_mul]
    have h₀ : (m:ℝ) ≤ base m q k := by exact_mod_cast base_ge _ _ _
    have hc := block_cost hA hs hs' hq (hm'.trans h₀) hi
    have h₁ := (le_mul_of_one_le_right hf (le_trans (by linarith) h₀)).trans hc
    exact ⟨h₁.trans (by exact_mod_cast balance_ge hm q k),
      by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hc (by positivity)⟩

theorem plan (hA : 1 ≤ A) (hs : 0 < s) (hs' : s < 3/5) : Nonempty (Plan A s) := by
  obtain ⟨m,hm,hA'⟩ := scale_choice A
  have hmA : 2*A ≤ (m:ℝ) := by nlinarith
  obtain ⟨q,hq,hq'⟩ := choose_length hs'
  have hm' : 2 ≤ m := by omega
  let B (n : ℕ) := (balance m q (n/2):ℝ)
  have hB (n : ℕ) : 1 ≤ B n := by
    unfold B
    exact_mod_cast (((show 1 ≤ m by omega).trans (base_ge m q (n/2))).trans
      (Nat.le_pow hq)).trans (balance_ge hm q (n/2))
  have hw (n : ℕ) : 2 ≤ size m q n := by
    unfold size
    split
    · exact hm'.trans (Nat.le_pow hq)
    · exact (hm'.trans (base_ge _ _ _)).trans (Nat.le_pow hq)
  have hc (k : ℕ) : radix m 2 k ≤ size m q (2*(q*k)+1) := by
    rw [size_odd,base,Nat.mul_div_cancel_left _ hq]
    exact Nat.le_pow hq
  choose a ha using fun n => range_alphabet _ (hw n)
  have large (l j : ℕ) : ∃ n ≥ l, ∀ x, j ≤ (a n).digit x := by
    have hl := Nat.le_mul_of_pos_left (l+j) hq
    refine ⟨2*(q*(l+j))+1, by omega,fun x => ?_⟩
    exact ((show j ≤ l+j by omega).trans (radix_index le_rfl hm' _)).trans
      ((hc _).trans (ha _ x).1)
  have bound (n : ℕ) (x : UnitI) : factor A ((a n).digit x) ^ s ≤ 1 * B n := by
    rw [one_mul]
    exact (costs hA hs hs' hq' hm hmA (ha n x).2).1
  have pay (n : ℕ) (x y : UnitI) (e : (a n).digit x = (a n).digit y) :
      factor A ((a n).digit x) ^ s * B (n+1) * gap x y ≤
        B n * gap ((a n).shift x) ((a n).shift y) := by
    have hu := mul_le_mul_of_nonneg_right (costs hA hs hs' hq' hm hmA (ha n x).2).2 (gap_nonneg x y)
    rw [mul_assoc (balance m q (n/2):ℝ)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left ((a n).weight x y e) (zero_le_one.trans (hB n)))
  let F : Schedule (fun i => factor A i ^ s) := ⟨B,hB,1,le_rfl,
    fun n => (a n).digit,fun n => (a n).shift,large,bound,fun n => (a n).stretch,pay⟩
  have code (x : UnitI) (n : ℕ) : F.code x n = (a n).digit (F.state x n) := rfl
  refine ⟨⟨m,hm,q,hq,F,?_,?_⟩⟩
  · intro k x
    rw [code]
    exact (hc _).trans (ha _ _).1
  · intro k x
    rw [code]
    have hi := (ha (2*k) (F.state x (2*k))).2
    exact hi.trans_eq (congrArg (fun t : ℕ => 2*t) (size_even m q k))

end ThreeBody.SitnikovSize.RareDigit.Block

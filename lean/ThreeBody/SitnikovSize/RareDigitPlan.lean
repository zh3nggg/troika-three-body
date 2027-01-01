import ThreeBody.SitnikovSize.RareDigitScale

/-!
For positive preference, the first digit after entry is negative and
bounded, and the next one is positive and large. Without a preference
the scale increases at every step.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit
open Real Set

def level (oneSide : Bool) (n : ℕ) : ℕ := if oneSide then n/2 else n
def slot (oneSide : Bool) (n : ℕ) : ℕ := if oneSide then 2*n+1 else n

def width (m b : ℕ) (oneSide : Bool) (n : ℕ) :=
  if level oneSide (n+1) = level oneSide n then m else radix m b (level oneSide (n+1))

lemma level_step (u : Bool) (n : ℕ) :
    level u (n+1) = level u n ∨ level u (n+1) = level u n + 1 := by
  cases u <;> simp [level]
  omega

lemma width_slot (m b : ℕ) (u : Bool) (n : ℕ) :
    width m b u (slot u n) = radix m b (n+1) := by
  have h₀ : level u (slot u n) = n := by cases u <;> simp [level,slot]; omega
  have h₁ : level u (slot u n+1) = n+1 := by cases u <;> simp [level,slot]; omega
  simp [width,h₀,h₁]

lemma width_even (m b n : ℕ) : width m b true (2*n) = m := by
  have hh : level true (2*n+1) = level true (2*n) := by simp [level]; omega
  simp [width,hh]

structure Plan (A : ℝ) (b : ℕ) (u : Bool) where
  m : ℕ
  low : 3 ≤ m
  F : Schedule (fun i => factor A i ^ exponent b)
  long : ∀ k x, radix m b (k+1) ≤ F.code x (slot u k)
  short : u = true → ∀ k x, F.code x (2*k) < 2*m

variable {A : ℝ} {m b : ℕ}

lemma costs (hA : 1 ≤ A) (hb : 2 ≤ b) (hm : (2*A)^2 ≤ (m:ℝ))
    (u : Bool) {n i : ℕ} (hi : i < 2*width m b u n) :
    factor A i ^ exponent b ≤ radix m b (level u n) ∧
    factor A i ^ exponent b * (radix m b (level u (n+1)) : ℝ) ≤
      (radix m b (level u n):ℝ) * (width m b u n:ℝ) := by
  have hge : (m:ℝ) ≤ radix m b (level u n) := by exact_mod_cast radix_ge hb m (level u n)
  by_cases he : level u (n+1) = level u n
  · rw [width,ite_eq_left he] at hi ⊢
    rw [he]
    have hi' := hi.trans_le (Nat.mul_le_mul_left 2 (Nat.le_pow (a := m) (by omega : 0 < b)))
    have hh := scale_cost hA hb hm hi'
    exact ⟨hh.trans hge,by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hh (by positivity)⟩
  · have hh := (level_step u n).resolve_left he
    rw [width,ite_eq_right he] at hi ⊢
    rw [hh,radix_next] at hi
    have hu := scale_cost hA hb (hm.trans hge) hi
    exact ⟨hu,mul_le_mul_of_nonneg_right hu (by positivity)⟩

theorem plan (hA : 1 ≤ A) (hb : 2 ≤ b) (u : Bool) : Nonempty (Plan A b u) := by
  obtain ⟨m,hm,hA'⟩ := scale_choice A
  have hm' : 2 ≤ m := by omega
  let B (n : ℕ) := (radix m b (level u n):ℝ)
  have hB (n : ℕ) : 1 ≤ B n := by
    unfold B
    exact_mod_cast (show 1 ≤ m by omega).trans (radix_ge hb m (level u n))
  have hw (n : ℕ) : 2 ≤ width m b u n := by
    unfold width
    split
    · exact hm'
    · exact hm'.trans (radix_ge hb _ _)
  choose a ha using fun n => range_alphabet _ (hw n)
  have large (l j : ℕ) : ∃ n ≥ l, ∀ x, j ≤ (a n).digit x := by
    refine ⟨slot u (l+j),by cases u <;> simp [slot]; omega,fun x => ?_⟩
    refine le_trans ?_ (ha _ x).1
    rw [width_slot]
    exact (show j ≤ l+j+1 by omega).trans (radix_index hb hm' _)
  have bound (n : ℕ) (x : UnitI) : factor A ((a n).digit x) ^ exponent b ≤ 1 * B n := by
    rw [one_mul]
    exact (costs hA hb hA' u (ha n x).2).1
  have pay (n : ℕ) (x y : UnitI) (e : (a n).digit x = (a n).digit y) :
      factor A ((a n).digit x) ^ exponent b * B (n+1) * gap x y ≤
        B n * gap ((a n).shift x) ((a n).shift y) := by
    have hu := mul_le_mul_of_nonneg_right (costs hA hb hA' u (ha n x).2).2 (gap_nonneg x y)
    rw [mul_assoc (radix m b (level u n):ℝ)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left ((a n).weight x y e) (zero_le_one.trans (hB n)))
  let F : Schedule (fun i => factor A i ^ exponent b) := ⟨B,hB,1,le_rfl,
    fun n => (a n).digit,fun n => (a n).shift,large,bound,fun n => (a n).stretch,pay⟩
  have code (x : UnitI) (n : ℕ) : F.code x n = (a n).digit (F.state x n) := rfl
  refine ⟨⟨m,hm,F,?_,?_⟩⟩
  · intro k x
    rw [code,← width_slot m b u k]
    exact (ha _ _).1
  · intro he k x
    rw [code]
    have hi := (ha (2*k) (F.state x (2*k))).2
    have hw' : width m b u (2*k) = m := by rw [he,width_even]
    exact hi.trans_eq (congrArg (fun t : ℕ => 2*t) hw')

end ThreeBody.SitnikovSize.RareDigit

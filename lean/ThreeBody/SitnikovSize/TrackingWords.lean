import ThreeBody.SitnikovSize.TrackingControl

/-! The two controlled words may select different alphabets, but until
their first disagreement the entire feedback record agrees. -/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set

variable {A R : ℝ} (B : Family A) (F : Target)

def chosen (n : ℕ) (u : Record) := B.letter (sizeAt F u n)

def run (R : ℝ) (x : UnitI) : ℕ → Record × UnitI
  | 0 => (Record.empty,x)
  | n+1 =>
    let p := run R x n
    let a := chosen B F n p.1
    (update R p.1 n (a.digit p.2),a.shift p.2)

def word (R : ℝ) (x : UnitI) (n : ℕ) :=
  let p := run B F R x n
  (chosen B F n p.1).digit p.2

lemma run_history (R : ℝ) (x : UnitI) (n : ℕ) :
    (run B F R x n).1 = history R (word B F R x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history,← ih]
    rfl

lemma word_valid (R : ℝ) (x : UnitI) : Valid F R B.C (word B F R x) := by
  intro n
  rw [← run_history]
  exact ⟨B.lower _ _,B.upper _ _⟩

def Family.decoder (B : Family A) := A^exponent * B.C

lemma decoder_ge (hA : 1 ≤ A) : 1 ≤ B.decoder := by
  unfold Family.decoder
  exact one_le_mul_of_one_le_of_one_le (one_le_rpow hA exponent_pos.le) (by exact_mod_cast B.ge)

lemma word_cost (hA : 1 ≤ A) (R : ℝ) (x : UnitI) (n : ℕ) :
    weight A (word B F R x n) ≤ B.decoder * 2^n := by
  have hn : (word B F R x n:ℝ)+1 ≤ B.C*((n:ℝ)+1) := by
    exact_mod_cast (word_valid B F R x).upper n
  have hh : (n:ℝ)+1 ≤ 2^n := by
    clear hn
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,Nat.cast_nonneg (α := ℝ) n]
  rw [weight_eq hA,Family.decoder,mul_assoc]
  have ha := zero_lt_one.trans_le hA
  exact mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg _))) (rpow_pos_of_pos ha _).le

lemma common (R : ℝ) (x y : UnitI) (n : ℕ)
    (hu : (run B F R x n).1 = (run B F R y n).1)
    (hi : word B F R x n = word B F R y n) :
    (run B F R x (n+1)).1 = (run B F R y (n+1)).1 ∧
    2 * weight A (word B F R x n) * gap (run B F R x n).2 (run B F R y n).2 ≤
      gap (run B F R x (n+1)).2 (run B F R y (n+1)).2 := by
  constructor
  · change update R (run B F R x n).1 n (word B F R x n) =
      update R (run B F R y n).1 n (word B F R y n)
    rw [hu,hi]
  · simp only [word,run] at hi ⊢
    rw [hu] at hi ⊢
    exact (chosen B F n _).weight _ _ hi

theorem decode (hA : 1 ≤ A) {x y : UnitI} (δ : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ δ n)
    (hs : ∀ n, δ (n+1) ≤ max (weight A (word B F R x n)) (weight A (word B F R y n)) * δ n)
    (hd : ∀ n, word B F R x n ≠ word B F R y n → 1 ≤ δ n ∨ 1 ≤ δ (n+1)) :
    gap x y ≤ B.decoder * δ 0 := by
  by_contra! hcon
  let G (n : ℕ) := gap (run B F R x n).2 (run B F R y n).2
  have hD := decoder_ge B hA
  have hbad (n : ℕ) :
      (run B F R x n).1 = (run B F R y n).1 ∧
      B.decoder * 2^n * δ n < G n ∧ 2^n * gap x y ≤ G n := by
    induction n with
    | zero => exact ⟨rfl,by rw [pow_zero,mul_one]; exact hcon,by rw [pow_zero,one_mul]; exact le_rfl⟩
    | succ n ih =>
      have he : word B F R x n = word B F R y n := by
        by_contra hne
        have h₁ : 1 ≤ B.decoder * 2^n * δ n := by
          rcases hd n hne with h|h
          · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD
              (one_le_pow₀ (by norm_num))) h
          · exact h.trans ((hs n).trans (mul_le_mul_of_nonneg_right
              (max_le (word_cost B F hA R x n) (word_cost B F hA R y n)) (hn n)))
        exact (h₁.trans_lt ih.2.1).not_ge (gap_le _ _)
      obtain ⟨hu,hg⟩ := common B F R x y n ih.1 he
      have ha := hs n
      rw [← he,max_self] at ha
      have hw := weight_ge hA (word B F R x n)
      change 2 * weight A (word B F R x n) * G n ≤ G (n+1) at hg
      refine ⟨hu,?_,?_⟩
      · rw [pow_succ]
        have h₁ := mul_le_mul_of_nonneg_left ha
          (show 0 ≤ B.decoder * 2^n from mul_nonneg (zero_le_one.trans hD) (by positivity))
        have h₂ := mul_lt_mul_of_pos_left ih.2.1 (zero_lt_one.trans_le hw)
        linarith only [hg,h₁,h₂]
      · rw [pow_succ]
        have h₁ := mul_le_mul_of_nonneg_right hw (show 0 ≤ G n from gap_nonneg _ _)
        linarith only [hg,h₁,ih.2.2]
  have hp := lt_of_le_of_lt (mul_nonneg (zero_le_one.trans hD) (hn 0)) hcon
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1/gap x y) (show (1:ℝ) < 2 by norm_num)
  exact ((div_lt_iff₀ hp).mp h).not_ge ((hbad n).2.2.trans (gap_le _ _))

end ThreeBody.SitnikovSize.Tracking

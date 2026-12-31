import ThreeBody.SitnikovSize.TrackingAlphabet

/-!
A target F records a requested amount of positive-side physical time up to
each instant. At every flight the controller compares the discrepancy with
zero. A flight on the wrong side is bounded. No two consecutive flights
can be on the wrong side.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set

structure Target where
  val : ℝ → ℝ
  zero : val 0 = 0
  step : ∀ {s t : ℝ}, s ≤ t → val t - val s ∈ Icc 0 (t-s)

instance : CoeFun Target (fun _ => ℝ → ℝ) := ⟨Target.val⟩

def Target.flip (F : Target) : Target where
  val t := t - F t
  zero := by simp [F.zero]
  step := by
    intro s t h
    exact ⟨by linarith only [(F.step h).2],by linarith only [(F.step h).1]⟩

@[simp] lemma Target.flip_apply (F : Target) (t : ℝ) : F.flip t = t-F t := rfl
@[simp] lemma Target.flip_flip (F : Target) : F.flip.flip = F := by
  cases F
  simp [Target.flip]

lemma Target.mono (F : Target) : Monotone F := fun _ _ h => sub_nonneg.mp (F.step h).1

lemma Target.lip (F : Target) (s t : ℝ) : |F s - F t| ≤ |s-t| := by
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (F.mono h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [(F.step h).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr (F.mono h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (F.step h).2

structure Record where
  clock : ℝ
  mass : ℝ

def Record.empty : Record := ⟨0,0⟩

def length (R : ℝ) (i : ℕ) := R*((i:ℝ)+1)

/-- Flight zero in this word follows one positive entry flight. -/
def update (R : ℝ) (u : Record) (n i : ℕ) : Record :=
  ⟨u.clock + length R i, if Even n then u.mass else u.mass+length R i⟩

def history (R : ℝ) (i : ℕ → ℕ) : ℕ → Record
  | 0 => Record.empty
  | n+1 => update R (history R i n) n (i n)

def desired (F : Target) (u : Record) (n : ℕ) : Prop :=
  (Even n ∧ F u.clock ≤ u.mass) ∨ (¬Even n ∧ u.mass ≤ F u.clock)

def sizeAt (F : Target) (u : Record) (n : ℕ) : ℕ := by
  classical
  exact if desired F u n then n else 0

def Valid (F : Target) (R : ℝ) (C : ℕ) (i : ℕ → ℕ) :=
  ∀ n : ℕ, let k := sizeAt F (history R i n) n
    k ≤ i n ∧ i n+1 ≤ C*(k+1)

variable {F : Target} {R : ℝ} {C : ℕ} {i : ℕ → ℕ}

lemma sizeAt_le (F : Target) (u : Record) (n : ℕ) : sizeAt F u n ≤ n := by
  unfold sizeAt
  split <;> omega

lemma Valid.upper (h : Valid F R C i) (n : ℕ) : i n+1 ≤ C*(n+1) :=
  (h n).2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (sizeAt_le F _ n)))

lemma Valid.lower (h : Valid F R C i) {n : ℕ} (hh : desired F (history R i n) n) :
    n ≤ i n := by
  have hn := (h n).1
  rwa [sizeAt,ite_eq_left hh] at hn

lemma Valid.small (h : Valid F R C i) {n : ℕ} (hh : ¬desired F (history R i n) n) :
    i n+1 ≤ C := by
  have hn := (h n).2
  rwa [sizeAt,ite_eq_right hh,zero_add,mul_one] at hn

lemma length_pos (hR : 0 < R) (j : ℕ) : 0 < length R j := by unfold length; positivity

lemma Valid.pair (h : Valid F R C i) (hR : 0 < R) (n : ℕ) :
    n ≤ i n + i (n+1) := by
  by_cases hh : desired F (history R i n) n
  · exact (h.lower hh).trans (Nat.le_add_right _ _)
  have he : desired F (history R i (n+1)) (n+1) := by
    let u := history R i n
    have hc := F.step (le_add_of_nonneg_right (a := u.clock) (length_pos hR (i n)).le)
    rw [history,desired,Nat.even_add_one]
    change (¬Even n ∧ F (u.clock+length R (i n)) ≤ (if Even n then u.mass else u.mass+length R (i n))) ∨
      (¬¬Even n ∧ (if Even n then u.mass else u.mass+length R (i n)) ≤ F (u.clock+length R (i n)))
    by_cases hn : Even n
    · have hlt : u.mass < F u.clock := lt_of_not_ge (fun h => hh (Or.inl ⟨hn,h⟩))
      exact Or.inr ⟨not_not.mpr hn,by rw [ite_eq_left hn]; linarith only [hlt,hc.1]⟩
    · have hlt : F u.clock < u.mass := lt_of_not_ge (fun h => hh (Or.inr ⟨hn,h⟩))
      exact Or.inl ⟨hn,by rw [ite_eq_right hn]; linarith only [hlt,hc.2]⟩
  have := h.lower he
  omega

lemma Valid.large (h : Valid F R C i) (hR : 0 < R) (m j : ℕ) :
    ∃ n ≥ m, j ≤ i n := by
  have hh := h.pair hR (m+2*j)
  by_cases he : j ≤ i (m+2*j)
  · exact ⟨m+2*j,by omega,he⟩
  exact ⟨m+2*j+1,by omega,by omega⟩

lemma Valid.error (h : Valid F R C i) (hR : 0 < R) (n : ℕ) :
    |(history R i n).mass-F (history R i n).clock| ≤ R*C*n := by
  induction n with
  | zero => simp [history,Record.empty,F.zero]
  | succ n ih =>
    let u := history R i n
    have ht := F.step (le_add_of_nonneg_right (a := u.clock) (length_pos hR (i n)).le)
    have h₁ : length R (i n) ≤ R*C*((n:ℝ)+1) := by
      have hh : (i n:ℝ)+1 ≤ C*((n:ℝ)+1) := by exact_mod_cast h.upper n
      rw [length,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh hR.le
    have h₂ : ¬ desired F u n → length R (i n) ≤ R*C := by
      intro hh
      have ha : (i n:ℝ)+1 ≤ C := by exact_mod_cast h.small hh
      exact mul_le_mul_of_nonneg_left ha hR.le
    change |u.mass-F u.clock| ≤ _ at ih
    rw [abs_le] at ih
    rw [history,Nat.cast_succ,abs_le]
    change -(R*C*((n:ℝ)+1)) ≤ (if Even n then u.mass else u.mass+length R (i n)) -
      F (u.clock+length R (i n)) ∧ _ ≤ _
    have hC : 0 ≤ R*(C:ℝ) := by positivity
    by_cases hn : Even n
    · simp only [update,ite_eq_left hn,show history R i n = u by rfl]
      by_cases hh : F u.clock ≤ u.mass
      · constructor <;> linarith only [ht.1,ht.2,ih.1,ih.2,h₁,hC,hh]
      · have hb := h₂ (by simp [desired,hn,hh])
        constructor <;> linarith only [ht.1,ht.2,ih.1,ih.2,hb,hC]
    · simp only [update,ite_eq_right hn,show history R i n = u by rfl]
      by_cases hh : u.mass ≤ F u.clock
      · constructor <;> linarith only [ht.1,ht.2,ih.1,ih.2,h₁,hC,hh]
      · have hb := h₂ (by simp [desired,hn,hh])
        constructor <;> linarith only [ht.1,ht.2,ih.1,ih.2,hb,hC]

end ThreeBody.SitnikovSize.Tracking

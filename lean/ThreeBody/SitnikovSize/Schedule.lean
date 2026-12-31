import ThreeBody.SitnikovSize.Alphabet

/-!
A code with forced excursions. Ordinary steps gain a factor of two.
A forced step is used as soon as the accumulated factor pays for it.
No asymptotic spacing of the exceptional times is required.
-/
noncomputable section
open Real Set
namespace ThreeBody.SitnikovSize

structure Schedule (P : ℕ → ℝ) where
  B : ℕ → ℝ
  B_ge : ∀ n, 1 ≤ B n
  D : ℝ
  D_ge : 1 ≤ D
  digit : ℕ → UnitI → ℕ
  shift : ℕ → UnitI → UnitI
  large : ∀ m j : ℕ, ∃ n ≥ m, ∀ x, j ≤ digit n x
  bound : ∀ n x, P (digit n x) ≤ D * B n
  stretch : ∀ n x y, digit n x = digit n y → 2 * gap x y ≤ gap (shift n x) (shift n y)
  pay : ∀ n x y, digit n x = digit n y →
    P (digit n x) * B (n + 1) * gap x y ≤ B n * gap (shift n x) (shift n y)

variable {P : ℕ → ℝ}

/-- The counter records how many forced steps have taken place. -/
def ledger (P : ℕ → ℝ) : ℕ → ℕ × ℝ
  | 0 => (0, 1)
  | n + 1 =>
    let q := ledger P n
    if P (q.1 + 1) ≤ q.2 then (q.1 + 1, 1) else (q.1, 2 * q.2)

def ready (P : ℕ → ℝ) (n : ℕ) := P ((ledger P n).1 + 1) ≤ (ledger P n).2

lemma ledger_succ {n : ℕ} (h : ready P n) :
    ledger P (n+1) = ((ledger P n).1 + 1, 1) := by
  unfold ready at h
  simp only [ledger, ite_eq_left h]

lemma ledger_wait {n : ℕ} (h : ¬ready P n) :
    ledger P (n+1) = ((ledger P n).1, 2 * (ledger P n).2) := by
  unfold ready at h
  simp only [ledger, ite_eq_right h]

lemma ledger_ge (P : ℕ → ℝ) (n : ℕ) : 1 ≤ (ledger P n).2 := by
  induction n with
  | zero => simp [ledger]
  | succ n ih =>
    by_cases h : ready P n
    · rw [ledger_succ h]
    · rw [ledger_wait h]
      dsimp
      linarith

lemma ledger_mono (P : ℕ → ℝ) : Monotone fun n => (ledger P n).1 := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : ready P n
  · rw [ledger_succ h]
    exact Nat.le_succ _
  · rw [ledger_wait h]

lemma eventually_ready (P : ℕ → ℝ) (m : ℕ) : ∃ n ≥ m, ready P n := by
  by_contra! h
  have he (k : ℕ) : ledger P (m + k) = ((ledger P m).1, 2 ^ k * (ledger P m).2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, ledger_wait (h _ (Nat.le_add_right _ _)), ih]
      simp only [pow_succ]
      congr 1
      ring
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (P ((ledger P m).1 + 1)) (by norm_num : (1 : ℝ) < 2)
  apply h (m + k) (Nat.le_add_right _ _)
  unfold ready
  rw [he]
  exact hk.le.trans (le_mul_of_one_le_right (by positivity) (ledger_ge P m))

lemma ready_large (P : ℕ → ℝ) (m j : ℕ) :
    ∃ n ≥ m, ready P n ∧ j ≤ (ledger P n).1 := by
  induction j with
  | zero =>
    obtain ⟨n, hn, h⟩ := eventually_ready P m
    exact ⟨n, hn, h, Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨i, hi, h, hj⟩ := ih
    obtain ⟨n, hn, h'⟩ := eventually_ready P (i + 1)
    have h1 : (ledger P (i + 1)).1 ≤ (ledger P n).1 := ledger_mono P hn
    rw [ledger_succ h] at h1
    exact ⟨n, by omega, h', (Nat.succ_le_succ hj).trans h1⟩

theorem schedule_of_pressure (hP : ∀ i, 1 ≤ P i) (hm : Monotone P) {N : ℕ}
    (hN : 1 ≤ partialSum (fun i => 1 / (2 * P i)) N) : Nonempty (Schedule P) := by
  classical
  obtain ⟨a, ha⟩ := alphabet_of_sum (P := fun i => 2 * P i)
    (fun i => by linarith [hP i]) hN
  choose c hc using binary_alphabet
  let j n := (ledger P n).1
  let B n := (ledger P n).2
  let k n := if ready P n then (c (j n)).digit else a.digit
  let f n := if ready P n then (c (j n)).shift else a.shift
  refine ⟨⟨B, ledger_ge P, P N, hP N, k, f, ?_, ?_, ?_, ?_⟩⟩
  · intro m l
    obtain ⟨n, hn, h, hl⟩ := ready_large P m l
    refine ⟨n, hn, fun x => ?_⟩
    rw [show k n = (c (j n)).digit from ite_eq_left h]
    exact hl.trans (hc _ x).1
  · intro n x
    have hb : 1 ≤ B n := ledger_ge P n
    by_cases h : ready P n
    · rw [show k n = (c (j n)).digit from ite_eq_left h]
      have h1 : P (j n + 1) ≤ B n := h
      exact ((hm (hc _ x).2).trans h1).trans
        (le_mul_of_one_le_left (zero_le_one.trans hb) (hP N))
    · rw [show k n = a.digit from ite_eq_right h]
      exact (hm (ha x).le).trans (le_mul_of_one_le_right (zero_le_one.trans (hP N)) hb)
  · intro n x y hxy
    by_cases h : ready P n
    · simp only [k, f, ite_eq_left h] at hxy ⊢
      exact (c _).stretch _ _ hxy
    · simp only [k, f, ite_eq_right h] at hxy ⊢
      exact a.stretch _ _ hxy
  · intro n x y hxy
    have hb : 0 ≤ B n := zero_le_one.trans (ledger_ge P n)
    by_cases h : ready P n
    · simp only [k, f, ite_eq_left h] at hxy ⊢
      have h1 : P ((c (j n)).digit x) ≤ B n := (hm (hc (j n) x).2).trans h
      have h2 : B (n + 1) = 1 := congrArg Prod.snd (ledger_succ h)
      have h3 := (c (j n)).stretch x y hxy
      rw [h2, mul_one]
      exact mul_le_mul h1 (by linarith [gap_nonneg x y]) (gap_nonneg _ _) hb
    · simp only [k, f, ite_eq_right h] at hxy ⊢
      have h1 : B (n + 1) = 2 * B n := congrArg Prod.snd (ledger_wait h)
      rw [h1]
      linarith only [mul_le_mul_of_nonneg_left (a.weight x y hxy) hb]

theorem strict_schedule {A : ℝ} (hA : 1 ≤ A) :
    ∃ s ∈ Ioo (3 / 5 : ℝ) 1, Nonempty (Schedule (fun i => factor A i ^ s)) := by
  obtain ⟨s, hs, N, hN⟩ := finite_pressure hA
  have hp : 0 ≤ s := by linarith [hs.1]
  exact ⟨s, hs, schedule_of_pressure (fun i => one_le_rpow (factor_ge hA i) hp)
    (fun i j hij => rpow_le_rpow (zero_le_one.trans (factor_ge hA i)) (factor_mono hA hij) hp) hN⟩

namespace Schedule
variable (F : Schedule P)

def state (x : UnitI) : ℕ → UnitI
  | 0 => x
  | n + 1 => F.shift n (state x n)

def code (x : UnitI) (n : ℕ) := F.digit n (F.state x n)
def constant := F.D * F.B 0

lemma constant_ge : 1 ≤ F.constant := one_le_mul_of_one_le_of_one_le F.D_ge (F.B_ge 0)

lemma unbounded (x : UnitI) (m j : ℕ) : ∃ n ≥ m, j ≤ F.code x n := by
  obtain ⟨n, hn, h⟩ := F.large m j
  exact ⟨n, hn, h _⟩

/-- A quantitative decoding theorem. δ is typically a truncated distance
raised to a power. The realisation of any given code may be non-unique. -/
theorem decode (hP : ∀ i, 1 ≤ P i) (x y : UnitI) (δ : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ δ n)
    (hstep : ∀ n, δ (n+1) ≤ max (P (F.code x n)) (P (F.code y n)) * δ n)
    (hsep : ∀ n, F.code x n ≠ F.code y n → 1 ≤ δ n ∨ 1 ≤ δ (n+1)) :
    gap x y ≤ F.constant * δ 0 := by
  by_contra! hcon
  let G n := gap (F.state x n) (F.state y n)
  have hD : 0 < F.D := zero_lt_one.trans_le F.D_ge
  have hb (n) : 0 < F.B n := zero_lt_one.trans_le (F.B_ge n)
  have hbad (n : ℕ) : F.D * F.B n * δ n < G n ∧ 2 ^ n * gap x y ≤ G n := by
    induction n with
    | zero =>
      exact ⟨hcon, by simp only [G, state, pow_zero, one_mul, le_refl]⟩
    | succ n ih =>
      have hxy : F.code x n = F.code y n := by
        by_contra hne
        have h1 : 1 ≤ F.D * F.B n * δ n := by
          rcases hsep n hne with hk | hk
          · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le F.D_ge (F.B_ge n)) hk
          · exact hk.trans ((hstep n).trans (mul_le_mul_of_nonneg_right
              (max_le (F.bound n (F.state x n)) (F.bound n (F.state y n))) (hn n)))
        exact (h1.trans_lt ih.1).not_ge (gap_le _ _)
      have h2 := hstep n
      rw [← hxy, max_self] at h2
      have h3 : P (F.code x n) * F.B (n+1) * G n ≤ F.B n * G (n+1) :=
        F.pay n _ _ hxy
      have h4 : 2 * G n ≤ G (n+1) := F.stretch n _ _ hxy
      constructor
      · have hp : 0 < P (F.code x n) := zero_lt_one.trans_le (hP _)
        have h5 := mul_lt_mul_of_pos_left ih.1 (mul_pos hp (hb (n+1)))
        have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_pos hD (hb (n+1))).le (hb n).le)
        apply lt_of_mul_lt_mul_left _ (hb n).le
        linarith only [h5, h6, h3]
      · rw [pow_succ]
        linarith only [h4, ih.2]
  have hg : 0 < gap x y :=
    lt_of_le_of_lt (mul_nonneg (zero_le_one.trans F.constant_ge) (hn _)) hcon
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (1 / gap x y) (by norm_num : (1 : ℝ) < 2)
  exact ((div_lt_iff₀ hg).mp hn').not_ge ((hbad n).2.trans (gap_le _ _))

end Schedule
end ThreeBody.SitnikovSize

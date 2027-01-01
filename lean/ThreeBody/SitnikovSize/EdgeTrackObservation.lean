import ThreeBody.SitnikovSize.EdgeTrackClock
import ThreeBody.SitnikovSize.TrackLossFlights
import ThreeBody.SitnikovSize.TrackingTarget

/-!
Physical time between successive preferred excursions.
Logarithmic error follows from a lower endpoint-time bound. The upper
endpoint-time bound and the number of returns give matching missing time.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.EdgeTrack
open Real Set Filter Topology MeasureTheory Neighbour Tracking

lemma tick_count (h k : ℕ) (hk : 1 ≤ k) : tick k ≤ offset h k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [offset_succ,lastPair,ordinary,stride]
    simp only [tick,pow_succ]
    omega

lemma tick_upper {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (ht : (peak (k-1):ℝ) ≤ T) :
    (tick k:ℝ) ≤ 4*LogTrack.ell T := by
  have hh := tick_log ht
  have hu := tick_succ (k-1)
  rw [Nat.sub_add_cancel hk] at hu
  linarith only [hh,hu]

lemma log_upper {T C : ℝ} (ht : 0 ≤ T) (hc : 0 < C) {k : ℕ}
    (hu : T ≤ C*(peak (k+1):ℝ)) :
    LogTrack.ell T ≤ (C+3)*(tick k:ℝ) := by
  have hp := peak_one (k+1)
  have he : T+1 ≤ (C+1)*(peak (k+1):ℝ) := by linarith only [hp,hu]
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hp).ne',
    peak,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,tick_succ] at hl
  have hC := Real.log_le_sub_one_of_pos (show 0 < C+1 by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  unfold LogTrack.ell
  linarith only [hl,hC,tick_one k,mul_le_mul_of_nonneg_right h₂
    (Nat.cast_nonneg (α := ℝ) (tick k)),mul_le_mul_of_nonneg_left (tick_one k) hc.le]

variable {t : ℕ → ℝ} {D : ℝ} {E : Set ℝ}

lemma time_bound (ht : 0 ≤ t 0) (hd : 0 < D)
    (hu : ∀ k, t (k+1)-t k ≤ D*(peak k:ℝ)) (k : ℕ) :
    t k ≤ (t 0+D)*(peak k:ℝ) := by
  induction k with
  | zero =>
    linarith only [le_mul_of_one_le_right ht (peak_one 0),
      mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (peak 0))]
  | succ k ih =>
    linarith only [ih,hu k,mul_le_mul_of_nonneg_left (peak_succ k) (add_nonneg ht hd.le),
      mul_nonneg ht (Nat.cast_nonneg (α := ℝ) (peak k))]

def miss (E : Set ℝ) (t : ℝ) := t-occupation E t

lemma miss_mono (he : MeasurableSet E) : Monotone (miss E) := by
  intro t u h
  unfold miss
  linarith only [(occupation_step E he h).2]

lemma miss_bound (hn : 0 ≤ t 0) (hd : 0 < D)
    (hu : ∀ k, miss E (t (k+1))-miss E (t k) ≤ D*(tick k:ℝ)) (k : ℕ) :
    miss E (t k) ≤ (t 0+D)*(tick k:ℝ) := by
  induction k with
  | zero =>
    simp only [tick,pow_zero,Nat.cast_one,mul_one,miss]
    linarith only [hd,occ_nonneg E (t 0)]
  | succ k ih =>
    rw [tick_succ]
    linarith only [ih,hu k,mul_nonneg hn (Nat.cast_nonneg (α := ℝ) (tick k))]

lemma bracket (hlo : ∀ k, (peak k:ℝ) ≤ t (k+1)) {T : ℝ}
    (ht : t 1 ≤ T) : ∃ k : ℕ, 1 ≤ k ∧ t k ≤ T ∧ T < t (k+1) := by
  have hex : ∃ k : ℕ, T < t (k+1) := by
    obtain ⟨j,hj⟩ := exists_nat_gt T
    have hu : (j:ℝ) ≤ peak j := by exact_mod_cast (tick_le j).trans (peak_ge j)
    exact ⟨j,hj.trans_le (hu.trans (hlo j))⟩
  let k := Nat.find hex
  have hu : T < t (k+1) := Nat.find_spec hex
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega] at hu
    exact hu.not_ge ht
  have hh : ¬T < t (k-1+1) := Nat.find_min hex (show k-1 < k by omega)
  rw [Nat.sub_add_cancel hk,not_lt] at hh
  exact ⟨k,hk,hh,hu⟩

end ThreeBody.SitnikovSize.EdgeTrack

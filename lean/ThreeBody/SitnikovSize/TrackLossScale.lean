import ThreeBody.SitnikovSize.LogTrackFlights
import ThreeBody.SitnikovSize.TrackCostPassage

/-!
The selected logarithmic plans spend order √(T log T) outside the two
end sectors at every sufficiently large T, whatever the target.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackLoss
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System LogTrack

lemma budget_next (k : ℕ) : LogTrack.budget (k+1) ≤ LogTrack.budget k + 3*ell k := by
  unfold LogTrack.budget
  rw [Nat.cast_succ]
  linarith only [ell_step k,ell_succ k,ell_one k]

lemma ordinary_lo (h k : ℕ) : 3*ell k ≤ (ordinary h k:ℝ) := by
  have h₁ : 1 ≤ ⌊ell k⌋₊ := Nat.le_floor (by simpa using ell_one k)
  have hh : (1:ℝ) ≤ ⌊ell k⌋₊ := by exact_mod_cast h₁
  unfold ordinary stride
  push_cast
  linarith only [hh,Nat.lt_floor_add_one (ell k),Nat.cast_nonneg (α := ℝ) h]

lemma budget_count (h k : ℕ) : LogTrack.budget k ≤ (offset h k:ℝ)+1 := by
  induction k with
  | zero => simp [LogTrack.budget,ell,offset]
  | succ k ih =>
    rw [offset_succ,lastPair]
    push_cast
    linarith only [ih,budget_next k,ordinary_lo h k]

lemma clock_hi (k : ℕ) : clock (k+1) ≤ 2*((k:ℝ)+1)^2*ell k := by
  rw [clock,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left (ell_succ k) (sq_nonneg ((k:ℝ)+1))]

lemma long_block {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) (k : ℕ) :
    nominal R (k+1)+D*LogTrack.budget (k+1) ≤ (2*R+4*D)*((k:ℝ)+1)^2*ell k := by
  have hh : LogTrack.budget k ≤ ((k:ℝ)+1)^2*ell k := by
    have hu : 1 ≤ (k:ℝ)+1 := by simp
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hu] : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2)
      (ell_pos k).le
  unfold nominal
  linarith only [mul_le_mul_of_nonneg_left (clock_hi k) hR.le,
    mul_le_mul_of_nonneg_left (budget_hi k) hD,mul_le_mul_of_nonneg_left hh hD]

lemma ell_hi {C T : ℝ} (hC : 0 < C) (hT : 0 ≤ T) {k : ℕ}
    (ht : T ≤ C*((k:ℝ)+1)^2*ell k) :
    ell T ≤ (C+4)*ell k := by
  have hh : T+1 ≤ (C+1)*((k:ℝ)+1)^3 := by
    have hl := mul_le_mul_of_nonneg_left (ell_le (Nat.cast_nonneg k))
      (show 0 ≤ C*((k:ℝ)+1)^2 by positivity)
    have hu : 1 ≤ ((k:ℝ)+1)^3 := one_le_pow₀ (by simp)
    linarith only [ht,hl,hu]
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at hl
  have hm := mul_le_mul_of_nonneg_left (ell_one k) hC.le
  unfold ell at hm ⊢
  linarith only [hl,Real.log_le_sub_one_of_pos (show 0 < C+1 by positivity),
    hm,Real.log_nonneg (show 1 ≤ (k:ℝ)+1 by simp)]

lemma scale_count {C T : ℝ} (hC : 0 < C) (hT : 0 ≤ T) {h k : ℕ} (hk : 1 ≤ k)
    (ht : T ≤ C*((k:ℝ)+1)^2*ell k) :
    LogTrack.scale T ≤ (2*(C+4))*(offset h k:ℝ) := by
  have h₁ : LogTrack.scale T ≤ (C+4)*LogTrack.budget k := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (budget_pos k).le)
    rw [LogTrack.scale,Real.sq_sqrt (mul_nonneg hT (zero_le_one.trans (ell_ge hT)))]
    have hu := mul_le_mul ht (ell_hi hC hT ht) (zero_le_one.trans (ell_ge hT))
      (mul_nonneg (by positivity) (ell_pos k).le)
    unfold LogTrack.budget
    linarith only [hu,mul_nonneg (show 0 ≤ C+4 by positivity)
      (sq_nonneg (((k:ℝ)+1)*ell k))]
  have hh : (1:ℝ) ≤ offset h k := by exact_mod_cast hk.trans ((offset_mono h).id_le _)
  have he : LogTrack.budget k ≤ 2*(offset h k:ℝ) := by linarith only [hh,budget_count h k]
  linarith only [h₁,mul_le_mul_of_nonneg_left he (show 0 ≤ C+4 by positivity)]

end ThreeBody.SitnikovSize.TrackLoss

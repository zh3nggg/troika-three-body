import ThreeBody.SitnikovSize.RareFlightIndex
import ThreeBody.SitnikovSize.RareFlightDefinitions

/-!
When a return time never again exceeds a fixed power of the accumulated
distortion, the double logarithm of the elapsed time increases at a
bounded rate per flight. All constants inside the first logarithm
can be absorbed after a finite prefix.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour LogTrack

variable {S : System} {p : Start} {D m n : ℕ} {u v l t C : ℝ}

lemma gauge_mono (hu : 0 ≤ u) (hv : u ≤ v) : gauge u ≤ gauge v :=
  ell_mono (zero_le_one.trans (ell_ge hu)) (ell_mono hu hv)

lemma gauge_ge (hu : 0 ≤ u) : 1 ≤ gauge u :=
  ell_ge (zero_le_one.trans (ell_ge hu))

lemma ell_growth : Tendsto LogTrack.ell atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change Real.log x ≤ 1+Real.log (x+1)
  linarith only [Real.log_le_log hx (show x ≤ x+1 by linarith)]

lemma gauge_growth : Tendsto gauge atTop atTop := ell_growth.comp ell_growth

lemma ell_power (ht : 0 ≤ t) (hC : 0 ≤ C) (hu : 1 ≤ u) (hh : t ≤ C*u^m) :
    ell t ≤ ell C+(m:ℝ)*ell u := by
  have hp := zero_lt_one.trans_le hu
  have h₀ : t+1 ≤ (C+1)*u^m := by linarith only [hh,one_le_pow₀ (n := m) hu]
  have h₁ := Real.log_le_log (by positivity) h₀
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h₁
  have h₂ := Real.log_le_log hp (show u ≤ u+1 by linarith)
  unfold ell
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) m),
    Nat.cast_nonneg (α := ℝ) m]

lemma log_step (hu : 0 ≤ u) (hv : 0 ≤ v) (hC : 1 ≤ C) (hh : ell v ≤ C*ell u) :
    gauge v ≤ gauge u + Real.log C := by
  have hx : ell v+1 ≤ (ell u+1)*C := by linarith only [hh,hC]
  have hp := zero_lt_one.trans_le (ell_ge hv)
  have hq := zero_lt_one.trans_le (ell_ge hu)
  have he := Real.log_le_log (by positivity) hx
  rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hC).ne'] at he
  change 1+Real.log (ell v+1) ≤ 1+Real.log (ell u+1)+Real.log C
  linarith only [he]

lemma All.growth_one (h : All S p) (n : ℕ) : 1 ≤ growth S p n :=
  by linarith only [h.growth_two n]

lemma All.step (h : All S p) (m : ℕ) :
    ∀ᶠ n in atTop, 1+flight S p n ≤ C*(growth S p n)^m →
      gauge (growth S p (n+1)) ≤ gauge (growth S p n) + Real.log (2*(m:ℝ)+2) := by
  have hc : 0 < constant S := by linarith only [constant_ge S]
  filter_upwards [(ell_growth.comp h.growth_large).eventually
    (eventually_ge_atTop (ell (constant S*C^2)))] with n hn
  change ell (constant S*C^2) ≤ ell (growth S p n) at hn
  intro ht
  have hp := zero_lt_one.trans_le (h.growth_one n)
  have hq := zero_lt_one.trans_le (h.growth_one (n+1))
  have hu : growth S p (n+1) ≤ constant S*C^2*(growth S p n)^(2*m+1) := by
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 1+flight S p n by linarith only [h.flight_pos n]) ht 2
    rw [growth,gain,pow_succ (growth S p n) (2*m),mul_comm 2 m,pow_mul]
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hc hp).le]
  have hh := ell_power hq.le (by positivity) (h.growth_one n) hu
  push_cast at hh
  exact log_step hp.le hq.le (by linarith only [Nat.cast_nonneg (α := ℝ) m])
    (by linarith only [hh,hn])

def exponent (D : ℕ) := Real.log (6*(D:ℝ)+2)

lemma exponent_pos (D : ℕ) : 0 < exponent D := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) D])

lemma All.no_leap (h : All S p) (hf : p ∉ fast S D) :
    ∀ᶠ n in atTop, gauge (growth S p (n+1)) ≤ gauge (growth S p n)+exponent D := by
  have hh : ∀ᶠ n in atTop, ¬leap S D p n := not_frequently.mp
    (fun h' => hf ⟨h,h'⟩)
  let C := 1+threshold S*2^(3*D)
  filter_upwards [hh,h.step (C := C) (3*D)] with n hn hs
  have hu := not_le.mp (show ¬threshold S*(2*growth S p n)^(3*D) ≤ flight S p n from hn)
  rw [mul_pow] at hu
  have he : 1+flight S p n ≤ C*growth S p n^(3*D) := by
    unfold C
    linarith only [hu,one_le_pow₀ (n := 3*D) (h.growth_one n)]
  have he' : 2*↑(3*D:ℕ)+2 = 6*(D:ℝ)+2 := by push_cast; ring
  simpa only [he',exponent] using hs he

end ThreeBody.SitnikovSize.RareFlight

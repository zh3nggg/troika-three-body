import ThreeBody.SitnikovSize.RareDigitPlan
import ThreeBody.SitnikovSize.RareFlightDefinitions

/-!
The double logarithm of the time reached after a large digit already
controls the number of completed physical flights, including entry.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking RareFlight

def stride (u : Bool) : ℝ := if u then 2 else 1
def ratio (b : ℕ) (u : Bool) : ℝ := stride u / log b

variable {b m k : ℕ} {u : Bool} {T A R W : ℝ} {S : System} {p : Start} {x : UnitI}

lemma log_pos_of_base (hb : 2 ≤ b) : 0 < Real.log b :=
  Real.log_pos (by exact_mod_cast (show 1 < b by omega))

lemma ratio_pos (hb : 2 ≤ b) (u : Bool) : 0 < ratio b u :=
  div_pos (by cases u <;> norm_num [stride]) (log_pos_of_base hb)

lemma gauge_ge (hT : 0 ≤ T) : 1 ≤ gauge T :=
  LogTrack.ell_ge (zero_le_one.trans (LogTrack.ell_ge hT))

lemma radix_clock (hm : 3 ≤ m) (hb : 2 ≤ b) (ht : (radix m b k : ℝ) ≤ T) :
    (k:ℝ)*log b ≤ gauge T := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m:ℝ) := by linarith
  have hb₀ : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have he : 1 ≤ log m := by
    have hu : exp 1 ≤ (m:ℝ) := by linarith only [hm',Real.exp_one_lt_d9]
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log hm₀]
  rw [radix,Nat.cast_pow] at ht
  have h₀ := Real.log_le_log (by positivity) (ht.trans (le_add_of_nonneg_right zero_le_one))
  rw [Real.log_pow,Nat.cast_pow] at h₀
  have h₁ : (b:ℝ)^k ≤ LogTrack.ell T + 1 := by
    unfold LogTrack.ell
    linarith only [h₀,le_mul_of_one_le_right (pow_nonneg hb₀.le k) he]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow] at h₂
  unfold RareFlight.gauge
  exact h₂.trans (le_add_of_nonneg_left zero_le_one)

lemma slot_bounds (u : Bool) (k : ℕ) :
    k ≤ slot u k + 2 ∧ ((slot u k + 2 : ℕ):ℝ) = stride u * ((k:ℝ)+1) + 1 := by
  constructor
  · cases u <;> simp [slot]
    omega
  · cases u <;> simp [slot,stride] <;> ring

variable {F : Plan A b u}

lemma slot_time (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) (k : ℕ) :
    (radix F.m b (k+1):ℝ) ≤ arrival S p (slot u k+2) := by
  have ha : (radix F.m b (k+1):ℝ) ≤ F.F.code x (slot u k) :=
    by exact_mod_cast F.long k x
  have h₀ : 0 ≤ crossing S p (slot u k) := arrival_nonneg (returns_all hp tr) _
  change _ ≤ crossing S p (slot u k+1)
  linarith only [ha,h₀,duration_ge w hp tr (slot u k)]

theorem sparse (w : Window S R W) (hb : 2 ≤ b) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) :
    Sparse S (ratio b u) p := by
  intro v hv
  have hv₀ := (ratio_pos hb u).trans hv
  have hd : 0 < v * log b - stride u :=
    sub_pos.mpr ((div_lt_iff₀ (log_pos_of_base hb)).mp hv)
  obtain ⟨N,hN⟩ := exists_nat_ge (1/(v*log b-stride u))
  rw [frequently_atTop]
  intro j
  let k := N+j
  have hk : (N:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast (show N ≤ k+1 by unfold k; omega)
  have he := (div_le_iff₀ hd).mp (hN.trans hk)
  refine ⟨slot u k+2, (Nat.le_add_left _ _).trans (slot_bounds u k).1, ?_⟩
  rw [(slot_bounds u k).2]
  have hl := radix_clock F.low hb (slot_time w hp tr k)
  rw [Nat.cast_succ] at hl
  linarith only [he,mul_le_mul_of_nonneg_left hl hv₀.le]

end ThreeBody.SitnikovSize.RareDigit

import ThreeBody.SitnikovSize.SegmentOccupation
import ThreeBody.SitnikovSize.SegmentPressure

/-!
Sample the signed cumulative target on the grid. The time reserved
for clock correction and the per-block dating losses are negligible
relative to every complete grid interval late in the orbit.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {R : ℝ} {h N : ℕ}

namespace Grid
variable (g : Grid R h N)

def target (F : Count) (k : ℕ) :=
  min (g.level k ^ 2) ⌊(F (g.time (k+1))-F (g.time k))/R⌋₊

lemma target_legal (F : Count) : g.legal (g.target F) :=
  fun _ => min_le_left _ _

def waste (k : ℕ) := R*((allowance N (g.level k):ℝ)+1)

lemma time_expanded (k : ℕ) :
    g.time (k+1)-g.time k = R*((g.level k:ℝ)^2+allowance N (g.level k)) := by
  rw [g.time_step,span]
  push_cast
  rfl

lemma target_fit (F : Count) (k : ℕ) :
    F (g.time (k+1))-F (g.time k) ≤ R*(g.target F k:ℝ)+g.waste k ∧
    F.other (g.time (k+1))-F.other (g.time k) ≤
      R*((g.level k^2-g.target F k:ℕ):ℝ)+g.waste k := by
  let d := F (g.time (k+1))-F (g.time k)
  have hd : d ∈ Icc 0 (g.time (k+1)-g.time k) :=
    F.increment _ _ (g.time_mono.monotone (Nat.le_succ _))
  have hr := g.positive
  have hh : R*(g.target F k:ℝ) ≤ d := by
    rw [← le_div_iff₀' hr]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg hd.1 hr.le))
  constructor
  · have hu : d/R < (⌊d/R⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀' hr] at hu
    change d ≤ R*(↑(min (g.level k^2) ⌊d/R⌋₊):ℝ)+g.waste k
    unfold waste
    rcases le_total (g.level k^2) ⌊d/R⌋₊ with h|h
    · rw [min_eq_left h,Nat.cast_pow]
      linarith only [hd.2,g.time_expanded k,hr]
    · rw [min_eq_right h]
      linarith only [hu,mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) (allowance N (g.level k)))]
  · rw [Nat.cast_sub (g.target_legal F k),Nat.cast_pow]
    unfold waste
    change (g.time (k+1)-F (g.time (k+1)))-(g.time k-F (g.time k)) ≤ _
    unfold d at hh
    linarith only [hh,g.time_expanded k,hr]

lemma small_loss (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, g.waste k+B ≤ ε*(g.time (k+1)-g.time k) := by
  have hr := g.positive
  let L : ℝ := R*(10*N+7)+|B|
  have hl : Tendsto (fun k => (g.level k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.late
  filter_upwards [hl.eventually (eventually_ge_atTop (L/(ε*R)))] with k hk
  rw [div_le_iff₀ (mul_pos he hr)] at hk
  have hm : 1 ≤ (g.level k:ℝ) := by exact_mod_cast g.pos k
  have hd := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (g.level k))
  have ha := mul_le_mul_of_nonneg_left hm hr.le
  have hb := le_mul_of_one_le_right (abs_nonneg B) hm
  unfold L at hd
  unfold waste allowance
  push_cast
  linarith only [hd,ha,hb,le_abs_self B,mul_le_mul_of_nonneg_left (g.lower_step k) he.le]

end Grid
end ThreeBody.SitnikovSize.Twin.Segment

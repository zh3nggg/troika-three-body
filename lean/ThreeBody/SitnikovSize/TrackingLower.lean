import ThreeBody.SitnikovSize.TrackingGaps
import ThreeBody.SitnikovSize.TrackingJoint

/-! A sharpness theorem uniform in the observation date, the time direction,
and the entire physical plane. It does not need gates or symmetry. -/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour
open scoped ENNReal

variable {S : System} {H V : ℝ}

def separation (S : System) (H V : ℝ) := min 1 (H/(V+1/S.m))

lemma separation_pos (S : System) (hH : 0 < H) (hV : 0 < V) :
    0 < separation S H V := by
  have hm := S.m_pos
  unfold separation
  positivity

lemma regions_apart (S : System) (hH : 0 < H) (hV : 0 < V)
    (d : ℝ) (x : ℝ × ℝ) {dir : ℝ} (hd : |dir| = 1) :
    Separated (region S d x dir 1 H V) (region S d x dir (-1) H V) (separation S H V) := by
  intro a ha b hb
  obtain ⟨ha',hva⟩ := ha
  have hb' := hb.1
  by_contra! h
  have h₁ := h.trans_le (min_le_left 1 (H/(V+1/S.m)))
  have h₂ := h.trans_le (min_le_right 1 (H/(V+1/S.m)))
  have hm := S.m_pos
  rw [lt_div_iff₀ (by positivity)] at h₂
  have hu := (S.motion_shift (S.motion_state d x) (dir*a)).abs_height_sub_le (dir*b-dir*a)
  simp only [show dir*a+(dir*b-dir*a) = dir*b by ring,add_zero] at hu
  rw [← mul_sub,abs_mul,hd,one_mul,abs_sub_comm b a] at hu
  have hv : |(S.state d x (dir*a)).2| + 1/S.m*|a-b| ≤ V+1/S.m := by
    linarith only [hva,mul_le_mul_of_nonneg_left h₁.le (show 0 ≤ 1/S.m by positivity)]
  have he := hu.trans (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
  linarith only [ha',hb',hH,(abs_le.mp he).1,h₂]

lemma measurable_region (S : System) (d : ℝ) (x : ℝ × ℝ) (dir sign H V : ℝ) :
    MeasurableSet (region S d x dir sign H V) := by
  have hz : Continuous (fun t => (S.state d x (dir*t)).1) :=
    (S.motion_state d x).continuous_z.comp (continuous_const.mul continuous_id)
  have hv : Continuous (fun t => (S.state d x (dir*t)).2) :=
    (S.motion_state d x).continuous_v.comp (continuous_const.mul continuous_id)
  exact ((isOpen_lt continuous_const (continuous_const.mul hz)).inter
    (isOpen_lt hv.abs continuous_const)).measurableSet

/-- At each pair of cutoffs a uniform square-root obstruction holds at
arbitrarily large square times, in either time direction. -/
theorem physical_obstruction (S : System) (hH : 0 < H) (hV : 0 < V) :
    ∃ c > 0, ∀ (d : ℝ) (x : ℝ × ℝ) (dir : ℝ), |dir| = 1 →
      ∃ᶠ n : ℕ in atTop, c*n ≤ halfError (region S d x dir 1 H V)
        (region S d x dir (-1) H V) ((n:ℝ)^2) := by
  have hδ := separation_pos S hH hV
  refine ⟨min (1/4:ℝ) (separation S H V/8),by positivity,fun d x dir hd => ?_⟩
  exact square_obstruction hδ (regions_apart S hH hV d x hd)
    (measurable_region _ _ _ _ _ _ _) (measurable_region _ _ _ _ _ _ _)

end ThreeBody.SitnikovSize.Tracking

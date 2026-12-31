import ThreeBody.SitnikovSize.TrackingLower

/-!
Input functions can be supplied on the positive half-line alone.
In particular a measurable set of times prescribes its entire cumulative
occupation, with no density or regularity assumption on the set itself.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour
open scoped ENNReal

def Target.extend (f : ℝ → ℝ) (hz : f 0 = 0)
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → f t - f s ∈ Icc 0 (t-s)) : Target where
  val t := f (max 0 t)
  zero := by simpa using hz
  step := by
    intro s t hst
    have hu := h (max 0 s) (max 0 t) (le_max_left _ _) (max_le_max (le_refl 0) hst)
    refine ⟨hu.1,hu.2.trans ?_⟩
    rcases le_total 0 s with hs|hs
    · rw [max_eq_right hs,max_eq_right (hs.trans hst)]
    · rw [max_eq_left hs,sub_zero]
      exact max_le (sub_nonneg.mpr hst) (by linarith only [hs])

lemma occupation_le (E : Set ℝ) {t : ℝ} (ht : 0 ≤ t) : occupation E t ≤ t := by
  have hh := measureReal_mono (μ := volume) (inter_subset_left (s := Ioc 0 t) (t := E))
  rw [volume_real_Ioc_of_le ht,sub_zero] at hh
  exact hh

lemma occupation_step (E : Set ℝ) (he : MeasurableSet E) {s t : ℝ} (hst : s ≤ t) :
    occupation E t - occupation E s ∈ Icc 0 (t-s) := by
  refine ⟨sub_nonneg.mpr (occ_mono E hst),?_⟩
  rcases le_total 0 s with hs|hs
  · have hh (u : ℝ) (hu : 0 ≤ u) := total_time
      (show Disjoint E ∅ by simp) he MeasurableSet.empty hu
    have ha := hh s hs
    have hb := hh t (hs.trans hst)
    have h₀ (r : ℝ) : occupation ∅ r = 0 := by simp [occupation]
    rw [h₀,add_zero,union_empty] at ha hb
    linarith only [ha,hb,occ_mono Eᶜ hst]
  · rcases le_total 0 t with ht|ht
    · linarith only [occupation_le E ht,occ_nonneg E s,hs]
    · have hh : occupation E t = 0 := by simp [occupation,Ioc_eq_empty_of_le ht]
      linarith only [hh,occ_nonneg E s,hst]

def Target.ofSet (E : Set ℝ) (he : MeasurableSet E) : Target where
  val := occupation E
  zero := by simp [occupation]
  step := occupation_step E he

def Target.linear (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) : Target where
  val t := θ*t
  zero := mul_zero θ
  step := by
    intro s t h
    rw [← mul_sub]
    exact ⟨mul_nonneg hθ.1 (sub_nonneg.mpr h),
      mul_le_of_le_one_left (sub_nonneg.mpr h) hθ.2⟩

def half : Target := Target.linear (1/2) (by constructor <;> norm_num)

lemma half_apply (t : ℝ) : half t = t/2 := by change 1/2*t = t/2; ring

lemma half_flip (t : ℝ) : half.flip t = t/2 := by rw [Target.flip_apply,half_apply]; ring

lemma half_upper {S : System} {d dir : ℝ} {x : ℝ × ℝ} (h : records S d x dir half)
    {H V : ℝ} (hH : 0 < H) (hV : 0 < V) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, halfError (region S d x dir 1 H V)
      (region S d x dir (-1) H V) T ≤ C * √T := by
  obtain ⟨⟨A,hA,h₁⟩,⟨B,hB,h₂⟩⟩ := h H hH V hV
  refine ⟨max A B,le_max_of_le_left hA,?_⟩
  filter_upwards [h₁,h₂] with T ht hu
  rw [half_apply] at ht
  rw [half_flip] at hu
  exact max_le (ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)))
    (hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)))

end ThreeBody.SitnikovSize.Tracking

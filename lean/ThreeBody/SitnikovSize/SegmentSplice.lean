import ThreeBody.SitnikovSize.SegmentMean
import ThreeBody.SitnikovSize.ContinuumClock

/-!
Glue a sequence of counts by using its j-th member outside the j-th
radius, up to translation on each side. The overlap estimate concerns
the length of the interval itself, regardless of its distance from zero.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {r R x y : ℝ} {a b : ℕ → ℕ → ℝ} {D : Schedule} {j : ℕ}

def clipAt (r t : ℝ) := max (-r) (min r t)

lemma clipped (hr : 0 ≤ r) (x : ℝ) : -r ≤ clipAt r x ∧ clipAt r x ≤ r :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma clip_fixed (hx : |x| ≤ r) : clipAt r x = x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rw [clipAt,min_eq_right hu,max_eq_right hl]

lemma clip_left (hx : x ≤ -r) : clipAt r x = -r :=
  max_eq_left ((min_le_right _ _).trans hx)

lemma clip_right (hr : 0 ≤ r) (hx : r ≤ x) : clipAt r x = r := by
  rw [clipAt,min_eq_left hx,max_eq_right (by linarith)]

lemma clip_step (r : ℝ) (h : x ≤ y) :
    clipAt r y-clipAt r x ∈ Icc 0 (y-x) := by
  have hm : min r y-min r x ≤ y-x := by
    rcases le_total r x with ha|ha
    · rw [min_eq_left ha,min_eq_left (ha.trans h)]
      linarith
    · rw [min_eq_right ha]
      exact sub_le_sub_right (min_le_right _ _) _
  have hx : min r x ≤ min r y := min_le_min le_rfl h
  refine ⟨sub_nonneg.mpr (max_le_max le_rfl hx),?_⟩
  rcases le_total (min r y) (-r) with hs|hs
  · rw [clipAt,clipAt,max_eq_left hs,max_eq_left (hx.trans hs)]
    linarith
  · rw [clipAt,clipAt,max_eq_right hs]
    exact (sub_le_sub_left (le_max_right _ _) _).trans hm

def Count.splice (A B : Count) (r : ℝ) (hr : 0 ≤ r) : Count where
  val t := A (clipAt r t)+B t-B (clipAt r t)
  zero := by simp [clip_fixed (show |(0:ℝ)| ≤ r by simpa),A.zero,B.zero]
  increment u v h := by
    have hc := sub_nonneg.mp (clip_step r h).1
    have ha := A.increment _ _ hc
    have hh : B v-B u-(B (clipAt r v)-B (clipAt r u)) ∈
        Icc 0 (v-u-(clipAt r v-clipAt r u)) := by
      by_cases hl : v ≤ -r
      · rw [clip_left hl,clip_left (h.trans hl)]
        simpa using B.increment _ _ h
      by_cases hu : r ≤ u
      · rw [clip_right hr hu,clip_right hr (hu.trans h)]
        simpa using B.increment _ _ h
      have h₁ := B.increment u (clipAt r u) (le_max_of_le_right (le_min (by linarith) le_rfl))
      have h₂ := B.increment (clipAt r v) v (max_le (by linarith) (min_le_right _ _))
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
    constructor <;> linarith only [hh.1,hh.2,ha.1,ha.2]

lemma Count.splice_inside (A B : Count) (hr : 0 ≤ r) (hx : |x| ≤ r) :
    A.splice B r hr x = A x := by
  change A (clipAt r x)+B x-B (clipAt r x) = _
  rw [clip_fixed hx,add_sub_cancel_right]

lemma middle (hr : 0 ≤ r) (h : x ≤ y) (hj : ((j:ℝ)+2)*r+1 ≤ R)
    (ht : R ≤ max |x| |y|) :
    clipAt r y-clipAt r x ≤ 2*(y-x)/(j+1:ℝ) := by
  have h₀ : (0:ℝ) < j+1 := by positivity
  by_cases hl : y ≤ -r
  · rw [clip_left hl,clip_left (h.trans hl),sub_self]
    exact div_nonneg (by linarith) h₀.le
  by_cases hu : r ≤ x
  · rw [clip_right hr hu,clip_right hr (hu.trans h),sub_self]
    exact div_nonneg (by linarith) h₀.le
  have hk : R ≤ y-x+r := ht.trans (max_le
    (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_le.mpr ⟨by linarith,by linarith⟩))
  apply (le_div_iff₀ h₀).mpr
  have he : clipAt r y-clipAt r x ≤ 2*r :=
    by linarith only [(clipped hr x).1,(clipped hr y).2]
  linarith only [mul_le_mul_of_nonneg_right he h₀.le,hk,hj]

variable (c : Calendar a b) (B : ℕ → Count)

def assembled : ℕ → Count
  | 0 => B 0
  | j+1 => (assembled j).splice (mean B (j+1)) (c.cut (j+1)) (c.nonneg _)

lemma assembled_error (j : ℕ) (h : x ≤ y) :
    |(assembled c B j y-assembled c B j x)-(mean B j y-mean B j x)| ≤
      clipAt (c.cut j) y-clipAt (c.cut j) x := by
  cases j with
  | zero => simpa [assembled,mean] using (clip_step (c.cut 0) h).1
  | succ j =>
    let u := clipAt (c.cut (j+1)) x
    let v := clipAt (c.cut (j+1)) y
    have huv : u ≤ v := sub_nonneg.mp (clip_step _ h).1
    have h₁ := (assembled c B j).increment _ _ huv
    have h₂ := (mean B (j+1)).increment _ _ huv
    change |(assembled c B j v+mean B (j+1) y-mean B (j+1) v-
      (assembled c B j u+mean B (j+1) x-mean B (j+1) u))-
      (mean B (j+1) y-mean B (j+1) x)| ≤ v-u
    exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩

lemma assembled_close (j : ℕ) (h : x ≤ y)
    (ht : c.cut (j+1) ≤ max |x| |y|) :
    |(assembled c B (j+1) y-assembled c B (j+1) x)-
    (mean B (j+1) y-mean B (j+1) x)| ≤ 3*(y-x)/(j+1:ℝ) := by
  let u := clipAt (c.cut (j+1)) x
  let v := clipAt (c.cut (j+1)) y
  have huv : u ≤ v := sub_nonneg.mp (clip_step _ h).1
  have hbound : c.cut (j+1) ≤ max |u| |v| := by
    have hx (t : ℝ) (hs : c.cut (j+1) ≤ |t|) :
        c.cut (j+1) ≤ |clipAt (c.cut (j+1)) t| := by
      rcases le_abs.mp hs with hl|hu
      · rw [clip_right (c.nonneg _) hl]; exact le_abs_self _
      · rw [clip_left (by linarith), abs_neg]; exact le_abs_self _
    rcases le_max_iff.mp ht with h₁|h₂
    · exact le_max_of_le_left (hx _ h₁)
    · exact le_max_of_le_right (hx _ h₂)
  have he := (assembled_error c B j huv).trans (middle (c.nonneg _) huv (c.gap j) hbound)
  have hf := (mean_step B j huv).trans (div_le_div_of_nonneg_right
    (show v-u ≤ y-x from (clip_step _ h).2) (by positivity))
  have hg : (y-x)/(j+2:ℝ) ≤ (y-x)/(j+1:ℝ) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr h) (by positivity) (by linarith)
  have hh : 2*(v-u)/(j+1:ℝ) ≤ 2*(y-x)/(j+1:ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show v-u ≤ y-x from (clip_step _ h).2) (by norm_num)) (by positivity)
  have he' := abs_le.mp (he.trans hh)
  have hf' := abs_le.mp (hf.trans hg)
  change |(assembled c B j v+mean B (j+1) y-mean B (j+1) v-
    (assembled c B j u+mean B (j+1) x-mean B (j+1) u))-
    (mean B (j+1) y-mean B (j+1) x)| ≤ _
  rw [show 3*(y-x)/(j+1:ℝ) = 2*(y-x)/(j+1:ℝ)+(y-x)/(j+1:ℝ) by ring]
  exact abs_le.mpr ⟨by linarith only [he'.1,hf'.1],by linarith only [he'.2,hf'.2]⟩

end ThreeBody.SitnikovSize.Twin.Segment

import ThreeBody.SitnikovSize.FineTrackCover
import ThreeBody.SitnikovSize.FineTrackInverse

/-!
Interval and rectangle estimates for countable covers. In the rectangle
only one parameter needs an arbitrarily small inverse coefficient.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.FineTrack
open Real Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal

variable {X ι : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
lemma coordinate_small {s A : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) {f : ι → X} {p : ι → ℝ}
    {r : ℝ} (hr : 0 < r) (h : ∀ i j, dist (f i) (f j) ≤ r → |p i - p j| ≤ A * dist (f i) (f j) ^ s)
    {U : Set X} (hU : ediam U ≤ ENNReal.ofReal r) {i j : ι} (hi : f i ∈ U) (hj : f j ∈ U) :
    p j ∈ Icc (p i - A * (ediam U).toReal ^ s) (p i + A * (ediam U).toReal ^ s) := by
  have h1 := ENNReal.toReal_mono (hU.trans_lt ENNReal.ofReal_lt_top).ne
    (edist_le_ediam_of_mem hj hi)
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h1
  have hjr := h1.trans (ENNReal.toReal_le_of_le_ofReal hr.le hU)
  have h2 := abs_le.mp ((h j i hjr).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg h1 hs) hA))
  exact ⟨by linarith, by linarith⟩

theorem interval {E : Set X} {s : ℝ} (hs : 0 < s) (f : UnitI → X)
    (hf : ∀ i, f i ∈ E) (h : Fine f id s) : NonSigmaFinite s E := by
  refine no_cover volume f (fun x => x.val) hf ?_ hs.le ?_
  · rw [unit_range, Real.volume_Ico]
    simp
  intro C hc
  have ha : 0 < C/2 := by positivity
  obtain ⟨R,hR,hh⟩ := h _ ha
  refine ⟨R,hR,?_⟩
  intro U hU i hi
  let r := C/2 * (ediam U).toReal ^ s
  have he : (fun x : UnitI => x.val) '' (f ⁻¹' U) ⊆ Icc (i.val - r) (i.val + r) := by
    rintro _ ⟨j, hj, rfl⟩
    exact coordinate_small (p := fun x => x.val) hs.le ha.le hR hh hU hi hj
  refine (measure_mono he).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  unfold r
  ring

theorem rectangle {E : Set X} {s t A : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : 0 < A)
    (f : UnitI × UnitI → X) (hf : ∀ i, f i ∈ E)
    (h : ∀ x y, gap x.1 y.1 ≤ A * dist (f x) (f y) ^ s)
    (k : Fine f Prod.snd t) : NonSigmaFinite (s + t) E := by
  let p := Prod.map (fun x : UnitI => x.val) (fun x : UnitI => x.val)
  refine no_cover (d := s+t) (E := E) volume f p hf ?_ (add_nonneg hs.le ht.le) ?_
  · rw [show range p = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 by rw [← unit_range, ← range_prodMap],
      volume_eq_prod, prod_prod, Real.volume_Ico]
    simp
  intro C hc
  let B := C/(4*A)
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨R,hR,hk⟩ := k _ hb
  refine ⟨R,hR,?_⟩
  intro U hU i hi
  let r := A * (ediam U).toReal ^ s
  let l := B * (ediam U).toReal ^ t
  have hh : p '' (f ⁻¹' U) ⊆ Icc (i.1.val - r) (i.1.val + r) ×ˢ
      Icc (i.2.val - l) (i.2.val + l) := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨coordinate_small (p := fun x => x.1.val) hs.le ha.le hR
      (fun x y _ => h x y) hU hi hj,
      coordinate_small (p := fun x => x.2.val) ht.le hb.le hR hk hU hi hj⟩
  refine (measure_mono hh).trans_eq ?_
  rw [volume_eq_prod, prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hr : 0 ≤ r := by unfold r; positivity
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ i.1.val + r - (i.1.val - r)),
    Real.rpow_add_of_nonneg ENNReal.toReal_nonneg hs.le ht.le]
  congr 1
  unfold r l B
  field_simp
  ring

end ThreeBody.SitnikovSize.FineTrack

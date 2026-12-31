import ThreeBody.SitnikovSize.Alphabet
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Dimension from a family of realisations. We do not assume measurability
of a selector of orbits. Small balls in the target pull back into rectangles,
possibly with different exponents in the different coordinates.
-/
noncomputable section
open Real Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal
namespace ThreeBody.SitnikovSize

variable {X Y ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]

theorem dimension_lower (μ : Measure Y) (f : ι → X) (p : ι → Y) {E : Set X}
    (hf : ∀ i, f i ∈ E) (hp : 0 < μ (range p)) {C d : ℝ} (hc : 0 < C) (hd : 0 ≤ d)
    (h : ∀ (U : Set X), ediam U ≤ 1 → ∀ i, f i ∈ U →
      μ (p '' (f ⁻¹' U)) ≤ ENNReal.ofReal (C * ((ediam U).toReal) ^ d)) :
    ENNReal.ofReal d ≤ dimH E := by
  let c := ENNReal.ofReal C
  have hc' : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hc'' : c ≠ ∞ := ENNReal.ofReal_ne_top
  suffices hh : μ (range p) ≤ c * μH[d] E by
    rw [ENNReal.ofReal_eq_coe_nnreal hd]
    apply le_dimH_of_hausdorffMeasure_ne_zero
    intro he
    change μH[d] E = 0 at he
    rw [he, mul_zero] at hh
    exact hp.not_ge hh
  simp only [hausdorffMeasure_apply, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne hc' hc'',
    ← ENNReal.tsum_mul_left]
  refine le_iSup_of_le 1 (le_iSup_of_le zero_lt_one ?_)
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun hδ => ?_
  have hcov : range p ⊆ ⋃ n : ℕ, p '' (f ⁻¹' t n) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ht (hf i))
    exact mem_iUnion.mpr ⟨n, i, hn, rfl⟩
  refine (measure_mono hcov).trans ((measure_iUnion_le _).trans (tsum_le_tsum ?_))
  intro n
  rcases (f ⁻¹' t n).eq_empty_or_nonempty with hem | ⟨i, hi⟩
  · simp [hem]
  have hi' : f i ∈ t n := hi
  have hfin : ediam (t n) ≠ ∞ := ((hδ n).trans_lt ENNReal.one_lt_top).ne
  have h1 := h (t n) (hδ n) i hi'
  rw [ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hd,
    ENNReal.ofReal_toReal hfin] at h1
  exact h1.trans (le_iSup_of_le (show (t n).Nonempty from ⟨_, hi'⟩) le_rfl)

omit [MeasurableSpace X] [BorelSpace X] in
lemma coordinate_bound {s A : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) {f : ι → X} {p : ι → ℝ}
    (h : ∀ i j, |p i - p j| ≤ A * dist (f i) (f j) ^ s)
    {U : Set X} (hU : ediam U ≤ 1) {i j : ι} (hi : f i ∈ U) (hj : f j ∈ U) :
    p j ∈ Icc (p i - A * (ediam U).toReal ^ s) (p i + A * (ediam U).toReal ^ s) := by
  have h1 := ENNReal.toReal_mono (hU.trans_lt ENNReal.one_lt_top).ne
    (edist_le_ediam_of_mem hj hi)
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h1
  have h2 := abs_le.mp ((h j i).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg h1 hs) hA))
  exact ⟨by linarith, by linarith⟩

lemma unit_range : range (fun x : UnitI => x.val) = Ico (0 : ℝ) 1 := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

theorem dimension_interval {E : Set X} {s A : ℝ} (hs : 0 < s) (ha : 0 < A)
    (f : UnitI → X) (hf : ∀ i, f i ∈ E)
    (h : ∀ x y, gap x y ≤ A * dist (f x) (f y) ^ s) :
    ENNReal.ofReal s ≤ dimH E := by
  refine dimension_lower volume f (fun x => x.val) hf ?_ (show 0 < 2 * A by positivity)
    hs.le (fun U hU i hi => ?_)
  · rw [unit_range, Real.volume_Ico]
    simp
  · let r := A * (ediam U).toReal ^ s
    have hh : (fun x : UnitI => x.val) '' (f ⁻¹' U) ⊆ Icc (i.val - r) (i.val + r) := by
      rintro _ ⟨j, hj, rfl⟩
      exact coordinate_bound (p := fun x => x.val) hs.le ha.le h hU hi hj
    refine (measure_mono hh).trans_eq ?_
    rw [Real.volume_Icc]
    congr 1
    unfold r
    ring

theorem dimension_square {E : Set X} {s t A B : ℝ}
    (hs : 0 < s) (ht : 0 < t) (ha : 0 < A) (hb : 0 < B)
    (f : UnitI × UnitI → X) (hf : ∀ i, f i ∈ E)
    (h : ∀ x y, gap x.1 y.1 ≤ A * dist (f x) (f y) ^ s)
    (k : ∀ x y, gap x.2 y.2 ≤ B * dist (f x) (f y) ^ t) :
    ENNReal.ofReal (s + t) ≤ dimH E := by
  let p := Prod.map (fun x : UnitI => x.val) (fun x : UnitI => x.val)
  refine dimension_lower volume f p hf ?_ (show 0 < 4 * A * B by positivity)
    (add_nonneg hs.le ht.le) (fun U hU i hi => ?_)
  · rw [show range p = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 by rw [← unit_range, ← range_prodMap],
      volume_eq_prod, prod_prod, Real.volume_Ico]
    simp
  · let r := A * (ediam U).toReal ^ s
    let l := B * (ediam U).toReal ^ t
    have hh : p '' (f ⁻¹' U) ⊆ Icc (i.1.val - r) (i.1.val + r) ×ˢ
        Icc (i.2.val - l) (i.2.val + l) := by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨coordinate_bound (p := fun x => x.1.val) hs.le ha.le h hU hi hj,
        coordinate_bound (p := fun x => x.2.val) ht.le hb.le k hU hi hj⟩
    refine (measure_mono hh).trans_eq ?_
    rw [volume_eq_prod, prod_prod, Real.volume_Icc, Real.volume_Icc]
    have hr : 0 ≤ r := by unfold r; positivity
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ i.1.val + r - (i.1.val - r)),
      Real.rpow_add_of_nonneg ENNReal.toReal_nonneg hs.le ht.le]
    congr 1
    unfold r l
    ring

end ThreeBody.SitnikovSize

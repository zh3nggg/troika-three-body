import ThreeBody.SitnikovSize.Size

/-!
A cover obstruction at the chosen exponent. No measurability assumptions
are made on the realization map or on the sets in the proposed cover.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.FineTrack
open Real Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal

variable {X Y ι : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] {E E' : Set X} {d : ℝ}

/-- Every countable cover has a member of infinite Hausdorff d-measure. -/
def NonSigmaFinite (d : ℝ) (E : Set X) : Prop :=
  ∀ (α : Type) [Countable α] (U : α → Set X), E ⊆ ⋃ i, U i → ∃ i, μH[d] (U i) = ∞

lemma NonSigmaFinite.mono (h : NonSigmaFinite d E) (he : E ⊆ E') :
    NonSigmaFinite d E' := fun α _ U hU => h α U (he.trans hU)

lemma NonSigmaFinite.infinite (h : NonSigmaFinite d E) : μH[d] E = ∞ := by
  obtain ⟨_,hh⟩ := h Unit (fun _ : Unit => E) (fun _ hx => mem_iUnion.mpr ⟨(),hx⟩)
  exact hh

lemma NonSigmaFinite.not_sigmaFinite (h : NonSigmaFinite d E) :
    ¬ SigmaFinite ((μH[d]).restrict E) := by
  intro hσ
  let ν := (μH[d]).restrict E
  obtain ⟨n,hn⟩ := h ℕ (fun n => spanningSets ν n ∩ E) (by
    rw [← iUnion_inter,iUnion_spanningSets,univ_inter])
  have hh := measure_spanningSets_lt_top ν n
  change ((μH[d]).restrict E) _ < ∞ at hh
  rw [Measure.restrict_apply (measurableSet_spanningSets ν n),hn] at hh
  exact lt_irrefl _ hh

lemma pull_bound (μ : Measure Y) (f : ι → X) (p : ι → Y) (hd : 0 ≤ d)
    {C r : ℝ} (hc : 0 < C) (hr : 0 < r)
    (h : ∀ (U : Set X), ediam U ≤ ENNReal.ofReal r → ∀ i, f i ∈ U →
      μ (p '' (f ⁻¹' U)) ≤ ENNReal.ofReal (C * ((ediam U).toReal) ^ d)) (B : Set X) :
    μ (p '' (f ⁻¹' B)) ≤ ENNReal.ofReal C * μH[d] B := by
  have hc' := (ENNReal.ofReal_pos.mpr hc).ne'
  have hc'' : ENNReal.ofReal C ≠ ∞ := ENNReal.ofReal_ne_top
  simp only [hausdorffMeasure_apply, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne hc' hc'',
    ← ENNReal.tsum_mul_left]
  refine le_iSup_of_le (ENNReal.ofReal r) (le_iSup_of_le (ENNReal.ofReal_pos.mpr hr) ?_)
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun hδ => ?_
  have hcov : p '' (f ⁻¹' B) ⊆ ⋃ n : ℕ, p '' (f ⁻¹' t n) := by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hi)
    exact mem_iUnion.mpr ⟨n, i, hn, rfl⟩
  refine (measure_mono hcov).trans ((measure_iUnion_le _).trans (tsum_le_tsum ?_))
  intro n
  rcases (f ⁻¹' t n).eq_empty_or_nonempty with hem | ⟨i, hi⟩
  · simp [hem]
  have hi' : f i ∈ t n := hi
  have hfin : ediam (t n) ≠ ∞ := ((hδ n).trans_lt ENNReal.ofReal_lt_top).ne
  have h1 := h (t n) (hδ n) i hi'
  rw [ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hd,
    ENNReal.ofReal_toReal hfin] at h1
  exact h1.trans (le_iSup_of_le (show (t n).Nonempty from ⟨_, hi'⟩) le_rfl)

theorem no_cover (μ : Measure Y) (f : ι → X) (p : ι → Y)
    (hf : ∀ i, f i ∈ E) (hp : 0 < μ (range p)) (hd : 0 ≤ d)
    (h : ∀ C > 0, ∃ r > 0, ∀ U : Set X, ediam U ≤ ENNReal.ofReal r →
      ∀ i, f i ∈ U → μ (p '' (f ⁻¹' U)) ≤ ENNReal.ofReal (C * ((ediam U).toReal) ^ d)) :
    NonSigmaFinite d E := by
  intro α _ U hU
  by_contra! hcon
  have hz (k : α) : μ (p '' (f ⁻¹' U k)) = 0 := by
    by_contra hpos
    obtain ⟨C,hC,hh⟩ := ENNReal.exists_nnreal_pos_mul_lt (hcon k) hpos
    have hc : 0 < (C:ℝ) := hC
    obtain ⟨r,hr,hb⟩ := h _ hc
    have he := pull_bound μ f p hd hc hr hb (U k)
    rw [ENNReal.ofReal_coe_nnreal] at he
    exact hh.not_ge he
  have hcov : range p ⊆ ⋃ k : α, p '' (f ⁻¹' U k) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hU (hf i))
    exact mem_iUnion.mpr ⟨k,i,hk,rfl⟩
  exact hp.ne' (measure_mono_null hcov (measure_iUnion_null hz))

end ThreeBody.SitnikovSize.FineTrack

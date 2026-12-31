import ThreeBody.SitnikovSize.NeighbourDensity
import Mathlib.MeasureTheory.Group.Measure

/-!
Directed densities are unchanged by translating the time origin.
The translation bound applies to all sets, without measurability assumptions.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real MeasureTheory Set Filter Topology
open scoped ENNReal

variable {E F : Set ℝ} {a θ : ℝ}

lemma occ_translated_le (h : ∀ t, t ∈ F ↔ a+t ∈ E) (T : ℝ) :
    occupation F T ≤ occupation E T + 2*|a| := by
  let G := Ioc 0 T ∩ E
  let B := Ioc (-|a|) 0 ∪ Ioc T (T+|a|)
  have he : Ioc 0 T ∩ F ⊆ (fun t => a+t) ⁻¹' (G ∪ B) := by
    rintro t ⟨⟨ht,hu⟩,hf⟩
    change a+t ∈ G ∪ B
    rcases le_or_gt (a+t) 0 with hl|hl
    · exact Or.inr (Or.inl ⟨by linarith only [ht,neg_abs_le a],hl⟩)
    rcases le_or_gt (a+t) T with hr|hr
    · exact Or.inl ⟨⟨hl,hr⟩,(h t).mp hf⟩
    exact Or.inr (Or.inr ⟨hr,by linarith only [hu,le_abs_self a]⟩)
  have hn : volume ((fun t => a+t) ⁻¹' (G ∪ B)) ≠ ∞ := by
    rw [measure_preimage_add]
    have hg : volume G ≠ ∞ := measure_ne_top_of_subset inter_subset_left (by finiteness)
    unfold B
    finiteness
  have hh := measureReal_mono (μ := volume) he hn
  rw [Measure.real,Measure.real,measure_preimage_add] at hh
  have hb : volume.real B ≤ 2*|a| := by
    unfold B
    apply (measureReal_union_le _ _).trans
    rw [volume_real_Ioc_of_le (neg_nonpos.mpr (abs_nonneg _)),
      volume_real_Ioc_of_le (le_add_of_nonneg_right (abs_nonneg _))]
    linarith
  exact hh.trans ((measureReal_union_le G B).trans (add_le_add le_rfl hb))

lemma occ_translated (h : ∀ t, t ∈ F ↔ a+t ∈ E) (T : ℝ) :
    |occupation F T - occupation E T| ≤ 2*|a| := by
  have hr : ∀ t, t ∈ E ↔ -a+t ∈ F := by intro t; rw [h,add_neg_cancel_left]
  have hl := occ_translated_le hr T
  rw [abs_neg] at hl
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [occ_translated_le h T]⟩

theorem density_translate (h : ∀ t, t ∈ F ↔ a+t ∈ E) (he : density E θ) :
    density F θ := by
  rw [density,Metric.tendsto_nhds] at he ⊢
  intro ε hε
  have h2 := half_pos hε
  filter_upwards [he _ h2,eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (2*|a|/(ε/2))] with T ht hT hh
  have hu : dist (occupation F T/T) (occupation E T/T) < ε/2 := by
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hT,div_lt_iff₀ hT]
    rw [div_lt_iff₀ h2] at hh
    exact (occ_translated h T).trans_lt (by rwa [mul_comm (ε/2) T])
  exact (dist_triangle _ (occupation E T/T) _).trans_lt
    (by simpa only [add_halves] using add_lt_add hu ht)

end ThreeBody.SitnikovSize.Neighbour

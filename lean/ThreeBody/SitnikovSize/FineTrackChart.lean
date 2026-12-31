import ThreeBody.SitnikovSize.FineTrackCover
import ThreeBody.SitnikovSize.Section

/-!
A countable family of inverse Lipschitz charts suffices to transport
the cover obstruction to an arbitrary observation date.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.FineTrack
open Real Set Filter Topology MeasureTheory MeasureTheory.Measure
open ThreeBody.Sitnikov ThreeBody.Sitnikov.System
open scoped ENNReal NNReal

theorem NonSigmaFinite.local_image {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] {f : X → Y} {d : ℝ} {E : Set X}
    (h : NonSigmaFinite d E) (hd : 0 ≤ d)
    (hf : ∀ x, ∃ C : ℝ≥0, ∃ U ∈ 𝓝 x, ∀ p ∈ U, ∀ q ∈ U,
      dist p q ≤ (C : ℝ) * dist (f p) (f q)) :
    NonSigmaFinite d (f '' E) := by
  choose C U hU hC using hf
  obtain ⟨u,_,hu,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := E) (f := U) (fun x _ => mem_nhdsWithin_of_mem_nhds (hU x))
  let : Countable u := hu.to_subtype
  intro α _ V hV
  let W (k : u × α) := U k.1 ∩ f ⁻¹' V k.2
  have hw : E ⊆ ⋃ k, W k := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hV ⟨x,hx,rfl⟩)
    exact mem_iUnion.mpr ⟨(⟨y,hy⟩,i),hxy,hi⟩
  obtain ⟨⟨⟨x,hx⟩,i⟩,hi⟩ := h (u × α) W hw
  refine ⟨i,?_⟩
  let g : U x → Y := fun p => f p.val
  have hl : AntilipschitzWith (C x) g :=
    AntilipschitzWith.of_le_mul_dist fun p q => hC x p.1 p.2 q.1 q.2
  have hb : U x ∩ f ⁻¹' V i ⊆ Subtype.val '' (g ⁻¹' V i) := by
    rintro y ⟨hy,hfy⟩
    exact ⟨⟨y,hy⟩,hfy,rfl⟩
  have ht := measure_mono (μ := μH[d]) hb
  change μH[d] (U x ∩ f ⁻¹' V i) = ∞ at hi
  rw [hi,(isometry_subtypeVal (s := U x)).hausdorffMeasure_image (.inl hd)] at ht
  have hh := ht.trans (hl.hausdorffMeasure_preimage_le hd (V i))
  by_contra he
  exact (ENNReal.mul_ne_top (by simp [hd]) he) (top_le_iff.mp hh)

theorem NonSigmaFinite.observe {S : System} {E : Set Start} {s : ℝ}
    (h : NonSigmaFinite s E) (hs : 0 ≤ s) (d : ℝ) :
    NonSigmaFinite s (S.stateAt d '' E) :=
  h.local_image hs (stateAt_local_lower S d)

end ThreeBody.SitnikovSize.FineTrack

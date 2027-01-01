import ThreeBody.SitnikovSize.RareFlightPatch

/-!
The critical level has exact Hausdorff dimension one on every
relative neighbourhood. This includes arbitrarily slow preferred-end
deficits, simultaneous for all positive height and velocity cutoffs.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking FineTrack
open scoped ENNReal NNReal

variable {S : System} {d H V : ℝ} {f : ℝ → ℝ} {U E : Set (ℝ × ℝ)}

theorem exact_local (g : S.Gates) (h : S.Symmetric) (hf : Tendsto f atTop atTop)
    (hu : IsOpen U) (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty)
    (h₁ : slow S d (fun T => min (f T) (gauge T)) ⊆ E)
    (h₂ : E ⊆ sparsePlane S d 0) :
    dimH (U ∩ E) = 1 ∧ NonSigmaFinite 1 (U ∩ E) := by
  have hm : Tendsto (fun T => min (f T) (gauge T)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hf.eventually (eventually_ge_atTop b),
      gauge_growth.eventually (eventually_ge_atTop b)] with T ht hu
    exact le_min ht hu
  have hh := (slow_length g h hm d hu hn).mono
    (inter_subset_inter (Subset.refl _) h₁)
  refine ⟨le_antisymm ((dimH_mono (inter_subset_right.trans h₂)).trans (zero_bound h _)) ?_,hh⟩
  have hd := le_dimH_of_hausdorffMeasure_eq_top (d := 1) (s := U ∩ E)
    (by simpa using hh.infinite)
  simpa using hd

theorem slow_local (g : S.Gates) (h : S.Symmetric) (hf : Tendsto f atTop atTop)
    (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    dimH (U ∩ (slow S d f ∩ slow S d gauge)) = 1 ∧
    NonSigmaFinite 1 (U ∩ (slow S d f ∩ slow S d gauge)) := by
  refine exact_local g h hf hu hn ?_ (inter_subset_right.trans (slow_sparse S d))
  intro x hx
  refine ⟨⟨hx.1,?_⟩,⟨hx.1,?_⟩⟩
  · intro H hh V hv ε hε
    filter_upwards [hx.2 H hh V hv ε hε] with T ht
    exact ht.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le)
  · intro H hh V hv ε hε
    filter_upwards [hx.2 H hh V hv ε hε] with T ht
    exact ht.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le)

theorem sparse_local (g : S.Gates) (h : S.Symmetric) (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    dimH (U ∩ sparsePlane S d 0) = 1 ∧ NonSigmaFinite 1 (U ∩ sparsePlane S d 0) := by
  refine exact_local g h gauge_growth hu hn ?_ (Subset.refl _)
  simp only [min_self]
  exact slow_sparse S d

theorem rare_local (g : S.Gates) (h : S.Symmetric) (hH : 0 < H) (hV : 0 < V)
    (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    dimH (U ∩ rarePlane S d H V) = 1 ∧ NonSigmaFinite 1 (U ∩ rarePlane S d H V) := by
  refine exact_local g h gauge_growth hu hn ?_ (fun _ hx => thin_sub S d ⟨H,hH,V,hV,hx⟩)
  simp only [min_self]
  exact slow_sub (S := S) (d := d) hH hV

end ThreeBody.SitnikovSize.RareFlight

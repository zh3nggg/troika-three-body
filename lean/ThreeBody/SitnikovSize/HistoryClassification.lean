import ThreeBody.SitnikovSize.HistoryDefect
import ThreeBody.SitnikovSize.HistoryOptimal
import ThreeBody.SitnikovSize.ContinuumTheorem

/-!
One exponent and one nested family before any requested observations.
The compact sets witnessing these properties may depend on the data.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {I : Set ℝ}

def classification (S : System) (I : Set ℝ) :=
  ∃ (s : ℝ) (Y : ℝ → Set Start), geometry S I s Y ∧
    fullLaw S s Y ∧ optimalLaw S s Y ∧ exactLaw S s Y ∧
    windowLaw S s Y ∧ minimaxLaw S s Y ∧ continuumLaw S s Y

theorem prescribedFamilies.classification (h : prescribedFamilies S I) :
    classification S I := by
  obtain ⟨s,Y,hy,hf⟩ := h
  have ho := hf.optimal hy
  have he := ho.exactData
  have hw := he.windows
  exact ⟨s,Y,hy,hf,ho,he,hw,hw.minimax,hf.continua⟩

theorem classification_gates (g : S.Gates) (hs : S.Symmetric) :
    classification S (Icc g.α g.β) :=
  (prescribed_gates g hs).classification

theorem kepler_classification {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    classification K.system (Icc (-(π/2)) (π/2)) :=
  (kepler_prescribed K).classification

/-- Both optimal errors are attained simultaneously, including the case
where a time carries mutually inconsistent requests. -/
theorem classification.attained (h : classification S I) :
    ∃ (s : ℝ) (Y : ℝ → Set Start), geometry S I s Y ∧
      ∀ D E : Data, valid D → valid E →
      ∃ C, abundant S Y s C ∧ ∀ j, observedAt S (C j) D E
        (limsup (peak D) atTop) (limsup (peak E) atTop) := by
  obtain ⟨s,Y,hy,_,ho,_⟩ := h
  refine ⟨s,Y,hy,fun D E hd he => ?_⟩
  rw [← dataCost_formula hd,← dataCost_formula he]
  exact (ho _ _ hd he _ hd.cost_range.1 _ he.cost_range.1).mp ⟨le_rfl,le_rfl⟩

end ThreeBody.SitnikovSize.Twin.Flex

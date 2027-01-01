import ThreeBody.SitnikovSize.HistoryTheorem
import ThreeBody.SitnikovSize.ContinuumSelect

/-!
Prescribe any compact connected joint limit set, and then any sequence
of targets in that set, on synchronized windows in every local patch.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {I : Set ℝ}

def continuumLaw (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ K ⊆ square, IsCompact K → IsConnected K → ∀ a b : ℕ → ℕ → ℝ,
    (∀ i, Tendsto (a i) atTop atTop) → (∀ i j, a i j ≤ b i j) →
    ∃ C, abundant S Y s C ∧
      (∀ j, ∀ p ∈ C j, ∀ d : ℝ, ∀ H > 0, ∀ V > 0,
        limits (pairShare S d (S.stateAt d p) H V) = K) ∧
      (∀ x : ℕ → ℝ × ℝ, (∀ n, x n ∈ K) → synchronizedAt S C x a b) ∧
      ∃ F, (∀ t, F t ∈ K) ∧ slow F ∧ (∀ x ∈ K, visits F x a b) ∧
        ∀ j, coherent S (C j) F

def continuumFamilies (S : System) (I : Set ℝ) :=
  ∃ (s : ℝ) (Y : ℝ → Set Start), geometry S I s Y ∧ continuumLaw S s Y

theorem fullLaw.continua {s : ℝ} {Y : ℝ → Set Start} (hh : fullLaw S s Y) :
    continuumLaw S s Y := by
  intro K hk hc hK a b ha hab
  obtain ⟨F,hF,hl,hv⟩ := target_of_connected hK ha b
  have hu := fun t => hk (hF t)
  obtain ⟨C,hC,h⟩ := (hh F hu).mp (hl.feasible hu)
  exact ⟨C,hC,fun j _ hp d _ hH _ hV => (h j).limits hc hF hv hab hp d hH hV,
    fun x hx => uniform_indices h x (fun n => hv _ (hx n)),F,hF,hl,hv,h⟩

theorem prescribedFamilies.continua (h : prescribedFamilies S I) :
    continuumFamilies S I := by
  obtain ⟨s,Y,hY,hh⟩ := h
  exact ⟨s,Y,hY,hh.continua⟩

theorem kepler_continua {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    continuumFamilies K.system (Icc (-(π/2)) (π/2)) :=
  (kepler_prescribed K).continua

end ThreeBody.SitnikovSize.Twin.Flex

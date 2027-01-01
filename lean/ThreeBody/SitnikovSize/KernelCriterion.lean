import ThreeBody.SitnikovSize.KernelTransfer

/-!
Sharp criterion for universal weighted observation. For every integer
translation, every date and all positive cutoffs the same local family
is used. The obstruction already holds for a single pair of readings.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

variable {S : System} {s : ℝ} {Y : ℝ → Set Start} {w : ℕ → Row}

lemma universal.tests (hu : universal S s Y w) (hs : 0 < s) : binaryTests S w := by
  intro b ε he
  obtain ⟨C,hC,h⟩ := hu (bit b) (bit_unit b)
  have hn : (C 0).Nonempty := by
    have hh := (hC.1 0).2.2.1
    by_contra hb
    rw [not_nonempty_iff_eq_empty.mp hb,dimH_empty] at hh
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*s)).not_ge hh
  obtain ⟨p,hp⟩ := hn
  let H := 1+2/S.m
  have hH : 0 < H := by unfold H; have := S.m_pos; positivity
  have hf := h 0 0 H hH 1 zero_lt_one
  filter_upwards [hf 0 ε he,hf 1 ε he] with n ha hb
  exact ⟨0,S.stateAt 0 p,H,1,zero_lt_one,le_rfl,ha p hp,hb p hp⟩

def criterion (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ w, (reiter w ↔ universal S s Y w) ∧ (reiter w ↔ binaryTests S w)

theorem criterion_of_movable (hs : 0 < s) (hm : movable S s Y) : criterion S s Y := by
  intro w
  exact ⟨⟨sufficient hm,fun h => (h.tests hs).reiter⟩,
    ⟨fun h => (sufficient hm h).tests hs,binaryTests.reiter⟩⟩

theorem kepler_criterion {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ∃ s Y, geometry K.system (Icc (-(π/2)) (π/2)) s Y ∧ criterion K.system s Y := by
  obtain ⟨s,Y,hg,hm⟩ := kepler_movable K
  exact ⟨s,Y,hg,criterion_of_movable (by linarith only [hg.1.1]) hm⟩

end ThreeBody.SitnikovSize.Twin.Kernel

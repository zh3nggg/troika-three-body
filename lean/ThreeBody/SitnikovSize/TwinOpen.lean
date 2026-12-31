import ThreeBody.SitnikovSize.TwinTheorem
import Mathlib.MeasureTheory.Measure.Regular

/-!
Finite-time volumes of open tests are lower semicontinuous in phase space.
A simultaneous lower bound for two disjoint sectors is enough to get upper
bounds without any assertion about the volume of a level set.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {d H V T α β θ dir σ ε : ℝ} {x : ℝ × ℝ} {Y : Set Start}
  {p : Start} {r : ℕ → ℝ}

lemma occ_open {X : Type*} [TopologicalSpace X] {E : X → Set ℝ}
    (ho : IsOpen {z : X × ℝ | z.2 ∈ E z.1}) (T a : ℝ) :
    IsOpen {x | a < occupation (E x) T} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  by_cases ha : 0 ≤ a
  · have hm : MeasurableSet (E x) :=
      (ho.preimage (by fun_prop : Continuous fun t : ℝ => (x,t))).measurableSet
    have hf : volume (Ioc 0 T ∩ E x) ≠ ∞ :=
      measure_ne_top_of_subset inter_subset_left (by finiteness)
    have hlt : ENNReal.ofReal a < volume (Ioc 0 T ∩ E x) := by
      rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hf,ENNReal.toReal_ofReal ha]
      exact hx
    obtain ⟨K,hK,hc,hv⟩ := (measurableSet_Ioc.inter hm).exists_lt_isCompact_of_ne_top hf hlt
    obtain ⟨U,W,hU,_,hu,hw,huw⟩ := generalized_tube_lemma (isCompact_singleton (x := x)) hc
      ho (by rintro ⟨y,t⟩ ⟨rfl : y = x,ht⟩; exact (hK ht).2)
    have hKa : a < volume.real K := by
      rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
        (measure_ne_top_of_subset hK hf),ENNReal.toReal_ofReal ha] at hv
      exact hv
    filter_upwards [hU.mem_nhds (hu (mem_singleton x))] with y hy
    exact hKa.trans_le (measureReal_mono (fun t ht => ⟨(hK ht).1,
      huw (a := (y,t)) ⟨hy,hw ht⟩⟩) (measure_ne_top_of_subset inter_subset_left (by finiteness)))
  · exact Eventually.of_forall fun _ => (lt_of_not_ge ha).trans_le (occ_nonneg _ _)

def share (S : System) (d : ℝ) (x : ℝ × ℝ) (dir σ H V T : ℝ) :=
  occupation (region S d x dir σ H V) T / T

lemma open_test (S : System) (d dir σ H V : ℝ) :
    IsOpen {z : (ℝ × ℝ) × ℝ | z.2 ∈ region S d z.1 dir σ H V} := by
  have hc : Continuous (fun z : (ℝ × ℝ) × ℝ => S.state d z.1 (dir*z.2)) :=
    S.continuous_state.comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ =>
      ((d,z.1),dir*z.2))
  exact (isOpen_lt continuous_const (continuous_const.mul hc.fst)).inter
    (isOpen_lt hc.snd.abs continuous_const)

lemma open_share (S : System) (d dir σ H V a : ℝ) (hT : 0 < T) :
    IsOpen {x | a < share S d x dir σ H V T} := by
  simp only [share,lt_div_iff₀ hT]
  exact occ_open (E := fun x => region S d x dir σ H V) (open_test _ _ _ _ _ _) T _

lemma share_mono {h v : ℝ} (hh : h ≤ H) (hv : V ≤ v) (hT : 0 < T) :
    share S d x dir σ H V T ≤ share S d x dir σ h v T := by
  apply div_le_div_of_nonneg_right _ hT.le
  exact measureReal_mono (fun _ hx => ⟨hx.1,hh.trans_lt hx.2.1,hx.2.2.trans_le hv⟩)
    (measure_ne_top_of_subset inter_subset_left (by finiteness))

lemma share_pair (S : System) (d : ℝ) (x : ℝ × ℝ) (dir V : ℝ) (hH : 0 < H) (hT : 0 < T) :
    share S d x dir 1 H V T + share S d x dir (-1) H V T ≤ 1 := by
  rw [share,share,← add_div,div_le_iff₀ hT,one_mul]
  have hm : MeasurableSet (region S d x dir (-1) H V) :=
    ((open_test S d dir (-1) H V).preimage
      (by fun_prop : Continuous fun t : ℝ => (x,t))).measurableSet
  refine occ_pair (disjoint_left.mpr fun t ht ht' => ?_) hm hT.le
  linarith only [hH,ht.1,ht'.1]

def tests (S : System) (d : ℝ) (x : ℝ × ℝ) (dir H V T θ ε : ℝ) :=
  θ - ε < share S d x dir 1 H V T ∧ 1-θ - ε < share S d x dir (-1) H V T

lemma tests_open (S : System) (d dir H V θ ε : ℝ) (hT : 0 < T) :
    IsOpen {x | tests S d x dir H V T θ ε} :=
  (open_share S d dir 1 H V _ hT).inter (open_share S d dir (-1) H V _ hT)

lemma tests_close (h : tests S d x dir H V T θ ε) {a b θ' η : ℝ}
    (ha : 0 < a) (ha' : a ≤ H) (hb : V ≤ b) (hT : 0 < T)
    (he : |θ'-θ| + ε ≤ η) :
    |share S d x dir 1 a b T - θ'| < η ∧
    |share S d x dir (-1) a b T - (1-θ')| < η := by
  have hl := h.1.trans_le (share_mono ha' hb hT)
  have hr := h.2.trans_le (share_mono ha' hb hT)
  have hu := share_pair S d x dir b ha hT
  constructor <;> apply abs_lt.mpr <;> constructor <;>
    linarith only [hl,hr,hu,he,neg_abs_le (θ'-θ),le_abs_self (θ'-θ)]

lemma tests_eventually (h : statistics S d x dir θ) (hH : 0 < H) (hV : 0 < V)
    (he : 0 < ε) : ∀ᶠ T in atTop, tests S d x dir H V T θ ε :=
  ((h H hH V hV).1.eventually (lt_mem_nhds (sub_lt_self _ he))).and
    ((h H hH V hV).2.eventually (lt_mem_nhds (sub_lt_self _ he)))

end ThreeBody.SitnikovSize.Twin

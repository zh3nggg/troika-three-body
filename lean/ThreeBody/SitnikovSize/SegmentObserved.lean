import ThreeBody.SitnikovSize.SegmentPatch
import ThreeBody.SitnikovSize.SegmentFlights

/-!
The observations in the two directions refer to the same physical
orbit. Reversal exchanges the signs of the two slow outer sectors.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {S : System} {R W H V : ℝ} {h N : ℕ} {D : Schedule} {F : Count}

lemma other_other (F : Count) : F.other.other = F := by
  cases F with
  | mk f h₀ hf =>
    simp only [Count.other,sub_sub_cancel]

lemma other_back (F : Count) : F.other.back = F.back.other := by
  simp only [Count.other,Count.back,neg_sub,sub_neg_eq_add,add_comm]

def onPlane (S : System) (d H V σ : ℝ) (Z : Set Start) (p : Z) :=
  physical S d (S.stateAt d p) σ H V

def faithfully (S : System) (Z : Set Start) (D : Schedule) (F : Count) :=
  ∀ d : ℝ, ∀ H > 0, ∀ V > 0,
    shadows D (onPlane S d H V 1 Z) F ∧ shadows D (onPlane S d H V (-1) Z) F.other

namespace Grid
variable (g : Grid R h N)

theorem faithful_piece (hs : S.Symmetric) (ha : g.adequate D) (hv : valid D)
    (Q : Flex.Patch S R W) (F : Count) :
    faithfully S (g.piece Q (g.target F) (g.target F.back.other)) D F := by
  intro d H hH V hV
  let Z := g.piece Q (g.target F) (g.target F.back.other)
  let A := onPlane S d H V 1 Z
  let B := onPlane S d H V (-1) Z
  obtain ⟨U,hU⟩ := Q.compact.bddAbove_image
    (show ContinuousOn (fun p : Start => |d-p.1.1|) Q.Y by fun_prop)
  have hd (p : Z) : |d-p.val.1.1| ≤ U := hU (mem_image_of_mem _ p.property.1)
  have hdf : accurate g A F ∧ accurate g B F.other := by
    refine g.read_tail (P := fun p : Z => p.val) (a := fun p => d-p.val.1.1)
      (u := fun i => (Q.w i).1) (j := Q.k) (W := W) (S := S)
      (fun p => p.property.2.1) hV H hd ?_ ?_ ?_
    · intro p t ht
      unfold A onPlane
      rw [physical.future _ _ _ _ _ _ ht]
      exact occ_translated (forward_region S d p 1 H V) t
    · intro p t ht
      unfold B onPlane
      rw [physical.future _ _ _ _ _ _ ht]
      exact occ_translated (forward_region S d p (-1) H V) t
    · exact fun p _ _ h => physical.pair S d _ V hH h
  have hd' (p : Z) : |p.val.1.1-d| ≤ U := by rw [abs_sub_comm]; exact hd p
  have hdb : accurate g (fun p => (B p).back) F.back.other ∧
      accurate g (fun p => (A p).back) F.back.other.other := by
    refine g.read_tail (P := fun p : Z => rev p.val) (a := fun p => p.val.1.1-d)
      (u := fun i => (Q.w i).2) (j := Q.k) (W := W) (S := S)
      (fun p => p.property.2.2) hV H hd' ?_ ?_ ?_
    · intro p t ht
      unfold B onPlane
      rw [physical.past _ _ _ _ _ _ ht]
      have h := backward_region hs d p.val (-1) H V
      simp only [neg_neg] at h
      exact occ_translated h t
    · intro p t ht
      unfold A onPlane
      rw [physical.past _ _ _ _ _ _ ht]
      exact occ_translated (backward_region hs d p.val 1 H V) t
    · intro p x y h
      let z := S.stateAt d p.val
      have hh := physical.pair S d z V hH (neg_le_neg h)
      change (-physical S d z (-1) H V (-y)- -physical S d z (-1) H V (-x))+
        (-physical S d z 1 H V (-y)- -physical S d z 1 H V (-x)) ≤ _
      linarith only [hh]
  rw [other_other,← other_back] at hdb
  exact ⟨hdf.1.shadows hdb.2 ha hv,hdf.2.shadows hdb.1 ha hv⟩

end Grid
end ThreeBody.SitnikovSize.Twin.Segment

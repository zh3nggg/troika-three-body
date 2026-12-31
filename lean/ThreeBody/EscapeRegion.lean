import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen

/-!
# The escape region is connected

The section is the disjoint union of the open set `D` of returning points, the parabolic set
`Γ` and the open escape region `E`.  Near `Γ` the escape region is a connected annulus.  Then
the whole escape region is connected; no description of it far from `Γ` is needed.
-/

open Set Topology

namespace ThreeBody

theorem escape_preconnected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] {D Γ E Ann : Set X} (hD : IsOpen D) (hE : IsOpen E)
    (hcover : D ∪ Γ ∪ E = univ) (hDE : Disjoint D E) (hne : E ≠ univ)
    (hAnn : IsPreconnected Ann) (hAnnE : Ann ⊆ E)
    (hnear : ∀ γ ∈ Γ, ∃ W, IsOpen W ∧ γ ∈ W ∧ W ∩ E ⊆ Ann) : IsPreconnected E := by
  -- every component of `E` meets the annulus, hence contains it
  have key : ∀ x ∈ E, Ann ⊆ connectedComponentIn E x ∧ Ann.Nonempty := by
    intro x hx
    set K := connectedComponentIn E x with hK
    have hKo : IsOpen K := hE.connectedComponentIn
    have hKE : K ⊆ E := connectedComponentIn_subset E x
    have hxK : x ∈ K := mem_connectedComponentIn hx
    have hmeet : (K ∩ Ann).Nonempty := by
      by_contra hcon
      have hclosed : IsClosed K := by
        refine isClosed_of_closure_subset fun y hy => ?_
        have hy' : y ∈ D ∪ Γ ∪ E := hcover ▸ mem_univ y
        rcases hy' with (hyD | hyΓ) | hyE
        · obtain ⟨z, hzD, hzK⟩ := mem_closure_iff.mp hy D hD hyD
          exact absurd (hKE hzK) (Set.disjoint_left.mp hDE hzD)
        · obtain ⟨W, hW, hyW, hWE⟩ := hnear y hyΓ
          obtain ⟨z, hzW, hzK⟩ := mem_closure_iff.mp hy W hW hyW
          exact absurd ⟨z, hzK, hWE ⟨hzW, hKE hzK⟩⟩ hcon
        · -- the component of `y` meets `K`, so it is `K`
          obtain ⟨z, hzy, hzK⟩ := mem_closure_iff.mp hy (connectedComponentIn E y)
            hE.connectedComponentIn (mem_connectedComponentIn hyE)
          have h1 := connectedComponentIn_eq hzy
          have h2 := connectedComponentIn_eq hzK
          rw [hK, h2, ← h1]
          exact mem_connectedComponentIn hyE
      have huniv : K = univ := IsClopen.eq_univ ⟨hclosed, hKo⟩ ⟨x, hxK⟩
      exact hne (univ_subset_iff.mp (huniv ▸ hKE))
    obtain ⟨z, hzK, hzA⟩ := hmeet
    refine ⟨?_, z, hzA⟩
    rw [hK, connectedComponentIn_eq hzK]
    exact hAnn.subset_connectedComponentIn hzA hAnnE
  rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isPreconnected_empty
  · obtain ⟨hxA, a, ha⟩ := key x hx
    have hE' : E = connectedComponentIn E a := by
      refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_subset E a)
      obtain ⟨hyA, -⟩ := key y hy
      rw [← connectedComponentIn_eq (hyA ha)]
      exact mem_connectedComponentIn hy
    rw [hE']; exact isPreconnected_connectedComponentIn

end ThreeBody

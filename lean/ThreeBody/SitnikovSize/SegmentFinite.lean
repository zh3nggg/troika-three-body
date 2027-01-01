import ThreeBody.SitnikovSize.SegmentDeletion
import ThreeBody.SitnikovSize.SegmentBand

/-!
For every m a proper schedule passes every feasibility test on at most
m requests. Its sharp physical error is nevertheless positive.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

namespace Tiles

variable {m : ℕ}

theorem finite_test (hm : 0 < m) (C : Finset Request)
    (hc : ∀ p ∈ C, p ∈ stack m) (hn : C.card ≤ m) :
    ∃ A : Count, ∀ p ∈ C, A p.b-A p.a = p.amount := by
  classical
  have hex (p : Request) : ∃ i : ℕ, ∀ j ≤ m, j ≠ i → p ∈ stack m → p ∈ deleted m j := by
    by_cases h : p ∈ stack m
    · obtain ⟨n,rfl|⟨i,hi,rfl⟩⟩ := h
      · exact ⟨m,fun j hj hne _ => ⟨n,Or.inl ⟨lt_of_le_of_ne hj hne,rfl⟩⟩⟩
      · exact ⟨i,fun j _ hne _ => ⟨n,Or.inr ⟨i,hi,Ne.symm hne,rfl⟩⟩⟩
    · exact ⟨0,fun _ _ _ hp => (h hp).elim⟩
  choose f hf using hex
  obtain ⟨j,hj,hj'⟩ : ∃ j ≤ m, j ∉ C.image f := by
    by_contra! h
    have hs : Finset.range (m+1) ⊆ C.image f :=
      fun j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hh := (Finset.card_le_card hs).trans (Finset.card_image_le.trans hn)
    rw [Finset.card_range] at hh
    omega
  obtain ⟨A,hA⟩ := deletion_exact hm hj
  refine ⟨A,fun p hp => hA _ (hf p j hj (fun he => hj' ?_) (hc _ hp))⟩
  exact Finset.mem_image.mpr ⟨p,hp,he.symm⟩

theorem finite_failure {S : System} {s : ℝ} {Y : ℝ → Set Start} (hs : sharp S s Y)
    (hm : 0 < m) :
    ∃ D, valid D ∧ proper D ∧
      (∀ C : Finset Request, (∀ p ∈ C, p ∈ D) → C.card ≤ m →
        ∃ A : Count, ∀ p ∈ C, A p.b-A p.a = p.amount) ∧
      (∃ C, abundant S Y s C ∧ ∀ j, realized S (C j) D (1/(2*m))) ∧
      ∀ d x H V, ∀ q ≥ 0, (∀ ε > 0, ∃ L, within S d x H V D L (q+ε)) → 1/(2*m:ℝ) ≤ q := by
  have hh := (hs _ (valid_stack hm) (proper_stack hm)).2
  rw [stack_radius hm] at hh
  exact ⟨stack m,valid_stack hm,proper_stack hm,finite_test hm,hh⟩

end Tiles

end ThreeBody.SitnikovSize.Twin.Segment

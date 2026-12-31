import ThreeBody.Containment
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Thickness of never escaping sets

No phase lift is needed here, hence no exception: along an arc of points on which the phase
advance varies by a full turn, some point is thrown into the gate.
-/

open Set Filter Topology

namespace ThreeBody

/-- A phase advance that varies by a full turn hits every phase. -/
lemma exists_phase {τ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hτ : ContinuousOn τ (Icc a b))
    (hlen : 2 * Real.pi ≤ |τ b - τ a|) (u w : Circle) :
    ∃ s ∈ Icc a b, u * Circle.exp (τ s) = w := by
  have hpi : 0 < 2 * Real.pi := by positivity
  -- some representative of the phase `w / u` lies between the end values
  have key : ∀ x y : ℝ, x + 2 * Real.pi ≤ y →
      ∃ t ∈ Icc x y, Circle.exp t = w / u := by
    intro x y hxy
    set t₀ := Complex.arg ((w / u : Circle) : ℂ)
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hpi t₀ x
    refine ⟨t₀ + n • (2 * Real.pi), ⟨hn.1, by linarith [hn.2]⟩, ?_⟩
    have h1 : Circle.exp (t₀ + n • (2 * Real.pi)) = Circle.exp t₀ :=
      Circle.exp_eq_exp.mpr ⟨n, by simp⟩
    rw [h1, Circle.exp_arg]
  rcases le_total (τ a) (τ b) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlen
    obtain ⟨t, ht, hte⟩ := key (τ a) (τ b) (by linarith)
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab hτ ht
    exact ⟨s, hs, by rw [hte]; exact mul_div_cancel u w⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hlen
    obtain ⟨t, ht, hte⟩ := key (τ b) (τ a) (by linarith)
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc' hab hτ ht
    exact ⟨s, hs, by rw [hte]; exact mul_div_cancel u w⟩

variable {X : Type*} [TopologicalSpace X] {S : OpenPartialHomeomorph X X}

/-- **Thickness.**  Let `seg` be an arc of points with a common departure phase `u`, along
which the phase advance varies by at least a full turn.  If arrival with the phase `w` means
arrival in the forward gate `V`, the arc contains a point that escapes. -/
theorem thickness {V : Set X} (hV : Disjoint V (neverEscape S)) {seg : ℝ → X} {τ : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hτ : ContinuousOn τ (Icc a b))
    (hlen : 2 * Real.pi ≤ |τ b - τ a|) {u w : Circle}
    (hgate : ∀ s ∈ Icc a b, u * Circle.exp (τ s) = w → S (seg s) ∈ V) :
    ∃ s ∈ Icc a b, seg s ∉ neverEscape S := by
  obtain ⟨s, hs, hsw⟩ := exists_phase hab hτ hlen u w
  refine ⟨s, hs, fun hN => Set.disjoint_left.mp hV (hgate s hs hsw) ?_⟩
  simpa using neverEscape_iterate hN 1

end ThreeBody

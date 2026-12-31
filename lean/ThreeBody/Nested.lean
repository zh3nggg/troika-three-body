import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Nested arcs

If every admissible arc contains a smaller closed arc whose image is admissible again, then
some point of the first arc follows any prescribed programme for ever.  No hyperbolicity and no
transversality is involved.
-/

open Set Filter Topology

namespace ThreeBody

theorem nested_arcs {X : Type*} (P : X → X) (R : ℕ → Set X)
    (𝒜 : ℕ → (ℝ → X) → ℝ → ℝ → Prop)
    (step : ∀ n γ a b, 𝒜 n γ a b → ∃ a' b', a < a' ∧ a' ≤ b' ∧ b' < b ∧
      (∀ s ∈ Icc a' b', γ s ∈ R n) ∧ 𝒜 (n + 1) (P ∘ γ) a' b')
    {γ : ℝ → X} {a b : ℝ} (h0 : 𝒜 0 γ a b) :
    ∃ s ∈ Ioo a b, ∀ n, P^[n] (γ s) ∈ R n := by
  have next (n : ℕ) (I : {I : ℝ × ℝ // 𝒜 n (P^[n] ∘ γ) I.1 I.2}) :
      ∃ J : {J : ℝ × ℝ // 𝒜 (n + 1) (P^[n + 1] ∘ γ) J.1 J.2},
        I.1.1 < J.1.1 ∧ J.1.1 ≤ J.1.2 ∧ J.1.2 < I.1.2 ∧
          ∀ s ∈ Icc J.1.1 J.1.2, P^[n] (γ s) ∈ R n := by
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := step n _ _ _ I.2
    refine ⟨⟨(a', b'), ?_⟩, h1, h2, h3, h4⟩
    rwa [Function.iterate_succ', Function.comp_assoc]
  choose f hf using next
  let I : (n : ℕ) → {I : ℝ × ℝ // 𝒜 n (P^[n] ∘ γ) I.1 I.2} :=
    fun n => Nat.rec ⟨(a, b), h0⟩ (fun n I => f n I) n
  have hI (n : ℕ) : I (n + 1) = f n (I n) := rfl
  have hlt (n : ℕ) : (I n).1.1 < (I (n + 1)).1.1 ∧ (I (n + 1)).1.1 ≤ (I (n + 1)).1.2 ∧
      (I (n + 1)).1.2 < (I n).1.2 ∧
        ∀ s ∈ Icc (I (n + 1)).1.1 (I (n + 1)).1.2, P^[n] (γ s) ∈ R n := by
    rw [hI]; exact hf n (I n)
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Icc (I (n + 1)).1.1 (I (n + 1)).1.2)
    (fun n => Icc_subset_Icc (hlt (n + 1)).1.le (hlt (n + 1)).2.2.1.le)
    (fun n => nonempty_Icc.mpr (hlt n).2.1) isCompact_Icc (fun n => isClosed_Icc)
  rw [mem_iInter] at hs
  refine ⟨s, ⟨(hlt 0).1.trans_le (hs 0).1, (hs 0).2.trans_lt (hlt 0).2.2.1⟩, fun n => ?_⟩
  exact (hlt n).2.2.2 s (hs n)

end ThreeBody

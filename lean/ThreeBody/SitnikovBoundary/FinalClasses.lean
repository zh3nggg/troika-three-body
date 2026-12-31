import ThreeBody.SitnikovBoundary.Bounded

/-!
# The same physical boundary for every proper grouping of the six final motions

The six labels specify disjoint sets of initial states at one fixed date.
No connectedness of an individual class or of its components is assumed.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {d : ℝ} {x : ℝ × ℝ}

inductive FinalClass
  | hyperUp | hyperDown | parabolicUp | parabolicDown | oscillatory | bounded
  deriving DecidableEq

/-- The nonzero-velocity tests are equivalently tests for actual positive
and negative terminal velocities, by the two terminal-limit lemmas. -/
def finalSet (S : System) (d : ℝ) : FinalClass → Set (ℝ × ℝ)
  | .hyperUp => planeUp S d \ planeZeroSpeed S d
  | .hyperDown => planeDown S d \ planeZeroSpeed S d
  | .parabolicUp => planeUp S d ∩ planeZeroSpeed S d
  | .parabolicDown => planeDown S d ∩ planeZeroSpeed S d
  | .oscillatory => Oscillatory S.c d
  | .bounded => planeBounded S d

theorem final_partition (S : System) (d : ℝ) (x : ℝ × ℝ) :
    ∃! i : FinalClass, x ∈ finalSet S d i := by
  have he := plane_escaping_eq S d
  have hb := planeBounded_eq S d
  by_cases hu : x ∈ planeUp S d
  · have hd : x ∉ planeDown S d := Set.disjoint_left.mp (plane_disjoint S d) hu
    have h : x ∈ Escaping S.c d := by rw [he]; exact Or.inl hu
    have ho := escaping_not_oscillatory h
    by_cases hz : x ∈ planeZeroSpeed S d
    · exact ⟨.parabolicUp, ⟨hu, hz⟩, by
        intro i; cases i <;> simp [finalSet, hb, h, hd, ho, hz]⟩
    · exact ⟨.hyperUp, ⟨hu, hz⟩, by
        intro i; cases i <;> simp [finalSet, hb, h, hd, ho, hz]⟩
  by_cases hd : x ∈ planeDown S d
  · have h : x ∈ Escaping S.c d := by rw [he]; exact Or.inr hd
    have ho := escaping_not_oscillatory h
    by_cases hz : x ∈ planeZeroSpeed S d
    · exact ⟨.parabolicDown, ⟨hd, hz⟩, by
        intro i; cases i <;> simp [finalSet, hb, h, hu, ho, hz]⟩
    · exact ⟨.hyperDown, ⟨hd, hz⟩, by
        intro i; cases i <;> simp [finalSet, hb, h, hu, ho, hz]⟩
  have h : x ∉ Escaping S.c d := by simp [he, hu, hd]
  by_cases ho : x ∈ Oscillatory S.c d
  · exact ⟨.oscillatory, ho, by intro i; cases i <;> simp [finalSet, hb, hu, hd, ho]⟩
  · exact ⟨.bounded, by simp [finalSet, hb, h, ho], by
      intro i; cases i <;> simp [finalSet, hu, hd, ho]⟩

/-- If every point of X sees each class and every point off X has a
neighbourhood of one class, grouping any proper nonempty set of labels
preserves the frontier. -/
theorem frontier_partition {Y ι : Type*} [TopologicalSpace Y] {X : Set Y}
    {f : ι → Set Y} (hpart : ∀ x : Y, ∃! i, x ∈ f i)
    (hd : ∀ i, X ⊆ closure (f i))
    (hl : ∀ x ∉ X, ∃ i, x ∈ interior (f i))
    {A : Set ι} (ha : A.Nonempty) (hb : A ≠ univ) :
    frontier (⋃ i ∈ A, f i) = X := by
  have hmem {y} : y ∈ (⋃ i ∈ A, f i) ↔ ∃ i ∈ A, y ∈ f i := by simp
  refine subset_antisymm ?_ ?_
  · intro x hx
    by_contra hn
    obtain ⟨i, hi⟩ := hl x hn
    obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.mp hx.1 _ isOpen_interior hi
    obtain ⟨j, hj, hj'⟩ := hmem.mp hy'
    have hij := (hpart y).unique (interior_subset hy) hj'
    exact hx.2 (interior_mono
      (show f i ⊆ ⋃ j ∈ A, f j from fun _ h => hmem.mpr ⟨i, hij.symm ▸ hj, h⟩) hi)
  · obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := Set.nonempty_compl.mpr hb
    rw [frontier_eq_closure_inter_closure]
    refine subset_inter ((hd i).trans (closure_mono fun _ h => hmem.mpr ⟨i, hi, h⟩))
      ((hd j).trans (closure_mono ?_))
    intro y hy hy'
    obtain ⟨k, hk, hk'⟩ := hmem.mp hy'
    exact hj (((hpart y).unique hk' hy) ▸ hk)

variable {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E)

/-- Bounded, infinitely returning behaviour accumulates throughout the
boundary. A uniform eventual bound from the core suffices. -/
theorem bounded_on_edge (d : ℝ) :
    closure (Oscillatory (dist2 e E) d) ⊆
      closure (closure (Oscillatory (dist2 e E) d) ∩ planeBounded K.system d) := by
  obtain ⟨g, _, _⟩ := K.exists_gates
  obtain ⟨C, _, hc⟩ := plane_dense_core g K.symmetric
  refine (hc d).trans (closure_mono ?_)
  rintro x ⟨hx, h⟩
  exact ⟨hx, bounded_of_eventually (R := C) (h.mono fun _ ht => (abs_lt.mpr ht.1).le)⟩

theorem final_classes_accumulate (d : ℝ) (i : FinalClass) :
    closure (Oscillatory (dist2 e E) d) ⊆ closure (finalSet K.system d i) := by
  obtain ⟨_, _, _, _, _, hu, hd, pu, pd⟩ := kepler_plane_boundary K d
  cases i with
  | hyperUp => rw [← hu]; exact frontier_subset_closure
  | hyperDown => rw [← hd]; exact frontier_subset_closure
  | parabolicUp => exact pu.symm.subset
  | parabolicDown => exact pd.symm.subset
  | oscillatory => exact Subset.refl _
  | bounded => exact (bounded_on_edge K d).trans (closure_mono inter_subset_right)

/-- The three open regions away from the boundary. The last region is
the interior of the bounded class. -/
theorem final_open_parts (d : ℝ) :
    IsOpen (finalSet K.system d .hyperUp) ∧ IsOpen (finalSet K.system d .hyperDown) ∧
    (closure (Oscillatory (dist2 e E) d))ᶜ =
      finalSet K.system d .hyperUp ∪ finalSet K.system d .hyperDown ∪
        interior (planeBounded K.system d) := by
  obtain ⟨g, _, _⟩ := K.exists_gates
  obtain ⟨hi, hj, he⟩ := plane_interiors g K.symmetric d
  obtain ⟨_, _, hf, _, _, hu, hd, _, _⟩ := kepler_plane_boundary K d
  have ho : IsOpen (planeUp K.system d \ planeZeroSpeed K.system d) := hi ▸ isOpen_interior
  have ho' : IsOpen (planeDown K.system d \ planeZeroSpeed K.system d) := hj ▸ isOpen_interior
  refine ⟨ho, ho', ?_⟩
  rw [planeBounded_eq, interior_compl, closure_union]
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ closure (Escaping (dist2 e E) d)
    · have h' : x ∈ interior (Escaping K.system.c d) := by
        by_contra hn
        exact hx (hf ▸ (show x ∈ frontier (Escaping (dist2 e E) d) from ⟨h, hn⟩))
      rw [he, plane_escaping_eq] at h'
      rcases h' with ⟨h₁ | h₁, h₂⟩
      · exact Or.inl (Or.inl ⟨h₁, h₂⟩)
      · exact Or.inl (Or.inr ⟨h₁, h₂⟩)
    · exact Or.inr (fun hh => hh.elim h hx)
  · rintro ((hx | hx) | hx) h
    · rw [← hu, ho.frontier_eq] at h
      exact h.2 hx
    · rw [← hd, ho'.frontier_eq] at h
      exact h.2 hx
    · exact hx (Or.inr h)

/-- Every nontrivial grouping of the six physical classes has exactly
the same boundary. This includes bounded motion on its own. -/
theorem kepler_final_frontier (d : ℝ) {A : Set FinalClass} (ha : A.Nonempty) (hb : A ≠ univ) :
    frontier (⋃ i ∈ A, finalSet K.system d i) = closure (Oscillatory (dist2 e E) d) := by
  refine frontier_partition (final_partition K.system d) (final_classes_accumulate K d) ?_ ha hb
  intro x hx
  obtain ⟨hu, hd, he⟩ := final_open_parts K d
  have h : x ∈ (closure (Oscillatory (dist2 e E) d))ᶜ := hx
  rw [he] at h
  rcases h with (h | h) | h
  · exact ⟨.hyperUp, by rwa [hu.interior_eq]⟩
  · exact ⟨.hyperDown, by rwa [hd.interior_eq]⟩
  · exact ⟨.bounded, h⟩

theorem frontier_bounded (d : ℝ) :
    frontier (planeBounded K.system d) = closure (Oscillatory (dist2 e E) d) := by
  have h : ({FinalClass.bounded} : Set FinalClass) ≠ univ :=
    Set.nonempty_compl.mp ⟨.oscillatory, by simp⟩
  simpa only [Set.biUnion_singleton, finalSet] using
    kepler_final_frontier K d (singleton_nonempty _) h

/-- All six outcomes occur arbitrarily close to each boundary state.
They partition the entire state plane and every proper nonempty grouping
has this same frontier. -/
theorem kepler_final_classes (d : ℝ) :
    (Oscillatory (dist2 e E) d).Nonempty ∧
    (∀ x, ∃! i, x ∈ finalSet K.system d i) ∧
    (∀ x ∈ closure (Oscillatory (dist2 e E) d), ∀ U ∈ 𝓝 x, ∀ i,
      (U ∩ finalSet K.system d i).Nonempty) ∧
    (∀ A : Set FinalClass, A.Nonempty → A ≠ univ →
      frontier (⋃ i ∈ A, finalSet K.system d i) = closure (Oscillatory (dist2 e E) d)) :=
  ⟨(kepler_plane_boundary K d).1, final_partition K.system d,
    fun _ hx _ hu i => mem_closure_iff_nhds.mp (final_classes_accumulate K d i hx) _ hu,
    fun _ ha hb => kepler_final_frontier K d ha hb⟩

end ThreeBody.Sitnikov.EscapeStrata

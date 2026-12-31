import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Iterating a partially defined return map

`S : OpenPartialHomeomorph X X` is the return map of a section: `S.source` is the set of
points that come back, `S.target` the set of points that have come from the section.
`orbitIn S n` is the set of points on which `S^[n]` is genuinely defined.
-/

open Set Filter Topology MeasureTheory

namespace ThreeBody

variable {X : Type*} [TopologicalSpace X] (S : OpenPartialHomeomorph X X)

/-- The points whose first `n` steps are defined. -/
def orbitIn (n : ℕ) : Set X := {x | ∀ i < n, S^[i] x ∈ S.source}

/-- The points whose whole forward orbit is defined: they never escape. -/
def neverEscape : Set X := {x | ∀ i, S^[i] x ∈ S.source}

variable {S}

lemma mem_orbitIn_succ {n : ℕ} {x : X} :
    x ∈ orbitIn S (n + 1) ↔ x ∈ orbitIn S n ∧ S^[n] x ∈ S.source := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (hi.trans (Nat.lt_succ_self n)), h n (Nat.lt_succ_self n)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact h1 i h
    · exact h2

lemma orbitIn_succ (n : ℕ) : orbitIn S (n + 1) = orbitIn S n ∩ S^[n] ⁻¹' S.source := by
  ext x; exact mem_orbitIn_succ

@[simp] lemma orbitIn_zero : orbitIn S 0 = univ := by
  ext x; simp [orbitIn]

lemma orbitIn_anti {m n : ℕ} (h : m ≤ n) : orbitIn S n ⊆ orbitIn S m :=
  fun _ hx i hi => hx i (hi.trans_le h)

lemma neverEscape_subset_orbitIn (n : ℕ) : neverEscape S ⊆ orbitIn S n :=
  fun _ hx i _ => hx i

lemma neverEscape_iterate {x : X} (hx : x ∈ neverEscape S) (n : ℕ) :
    S^[n] x ∈ neverEscape S := by
  intro i
  rw [← Function.iterate_add_apply]
  exact hx _

/-- If `x` can make `m + n` steps then `S^[m] x` can make `n` steps. -/
lemma orbitIn_iterate {m n : ℕ} {x : X} (hx : x ∈ orbitIn S (m + n)) :
    S^[m] x ∈ orbitIn S n := by
  intro i hi
  rw [← Function.iterate_add_apply]
  exact hx _ (by omega)

lemma continuousOn_iterate (n : ℕ) : ContinuousOn (S^[n]) (orbitIn S n) := by
  induction n with
  | zero => simpa using (continuousOn_id : ContinuousOn (id : X → X) univ)
  | succ n ih =>
    rw [Function.iterate_succ']
    refine S.continuousOn.comp (ih.mono (orbitIn_anti n.le_succ)) ?_
    intro x hx
    exact (mem_orbitIn_succ.mp hx).2

lemma isOpen_orbitIn (n : ℕ) : IsOpen (orbitIn S n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbitIn_succ]
    exact (continuousOn_iterate n).isOpen_inter_preimage ih S.open_source

lemma injOn_iterate (n : ℕ) : InjOn (S^[n]) (orbitIn S n) := by
  induction n with
  | zero => intro x _ y _ h; simpa using h
  | succ n ih =>
    intro x hx y hy hxy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hxy
    have h1 := S.injOn (mem_orbitIn_succ.mp hx).2 (mem_orbitIn_succ.mp hy).2 hxy
    exact ih (mem_orbitIn_succ.mp hx).1 (mem_orbitIn_succ.mp hy).1 h1

lemma isOpen_image_iterate (n : ℕ) {A : Set X} (hA : IsOpen A) (hAn : A ⊆ orbitIn S n) :
    IsOpen (S^[n] '' A) := by
  induction n with
  | zero => simpa using hA
  | succ n ih =>
    rw [Function.iterate_succ', image_comp]
    refine S.isOpen_image_of_subset_source (ih (hAn.trans (orbitIn_anti n.le_succ))) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_orbitIn_succ.mp (hAn hx)).2

/-- The image of `n ≥ 1` steps lies in the target. -/
lemma iterate_succ_mem_target {n : ℕ} {x : X} (hx : x ∈ orbitIn S (n + 1)) :
    S^[n + 1] x ∈ S.target := by
  rw [Function.iterate_succ_apply']
  exact S.map_source (mem_orbitIn_succ.mp hx).2

/-- Running the inverse map backwards along an orbit. -/
lemma symm_iterate_iterate {n : ℕ} {x : X} (hx : x ∈ orbitIn S n) {i : ℕ} (hi : i ≤ n) :
    S.symm^[i] (S^[n] x) = S^[n - i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h1 : n - i = (n - (i + 1)) + 1 := by omega
    rw [h1, Function.iterate_succ_apply']
    exact S.left_inv (hx _ (by omega))

/-- The endpoint of an orbit segment of length `n` has a past of length `n`. -/
lemma iterate_mem_orbitIn_symm {n : ℕ} {x : X} (hx : x ∈ orbitIn S n) :
    S^[n] x ∈ orbitIn S.symm n := by
  intro i hi
  rw [symm_iterate_iterate hx hi.le]
  have h1 : n - i = (n - i - 1) + 1 := by omega
  rw [h1, S.symm_source]
  exact iterate_succ_mem_target (orbitIn_anti (by omega) hx)

/-- Orbits issued from outside the target never meet at different times. -/
lemma iterate_ne_of_not_mem_target {m n : ℕ} (hmn : m < n) {a b : X}
    (ha : a ∈ orbitIn S m) (hb : b ∈ orbitIn S n) (hat : a ∉ S.target) :
    S^[m] a ≠ S^[n] b := by
  intro h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have h1 : S^[m + k + 1] b = S^[m] (S^[k + 1] b) := by
    rw [← Function.iterate_add_apply]; congr 1
  rw [h1] at h
  have h2 : S^[k + 1] b ∈ orbitIn S m := orbitIn_iterate (by
    have : k + 1 + m = m + k + 1 := by omega
    rw [this]; exact hb)
  have h3 : a = S^[k + 1] b := injOn_iterate m ha h2 h
  exact hat (h3 ▸ iterate_succ_mem_target (orbitIn_anti (by omega) hb))

section Measure

variable [MeasurableSpace X] {μ : Measure X}

lemma measure_image_iterate
    (hμ : ∀ A : Set X, IsOpen A → A ⊆ S.source → μ (S '' A) = μ A)
    (n : ℕ) {A : Set X} (hA : IsOpen A) (hAn : A ⊆ orbitIn S n) :
    μ (S^[n] '' A) = μ A := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : A ⊆ orbitIn S n := hAn.trans (orbitIn_anti n.le_succ)
    rw [Function.iterate_succ', image_comp, hμ _ (isOpen_image_iterate n hA h1), ih h1]
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_orbitIn_succ.mp (hAn hx)).2

/-- **No wandering open set.** A nonempty open set outside the target cannot have all its
images inside a source of finite measure. -/
theorem exists_leaves [BorelSpace X] [μ.IsOpenPosMeasure]
    (hμ : ∀ A : Set X, IsOpen A → A ⊆ S.source → μ (S '' A) = μ A)
    (hfin : μ S.source ≠ ⊤) {E : Set X} (hE : IsOpen E) (hne : E.Nonempty)
    (hEt : Disjoint E S.target) : ∃ n, ¬ E ⊆ orbitIn S n := by
  by_contra hcon
  push Not at hcon
  have hpos : μ E ≠ 0 := (hE.measure_pos μ hne).ne'
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => S^[n] '' E) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rcases lt_or_gt_of_ne hmn with h | h
    · exact iterate_ne_of_not_mem_target h (hcon m ha) (hcon n hb)
        (Set.disjoint_left.mp hEt ha) hab.symm
    · exact iterate_ne_of_not_mem_target h (hcon n hb) (hcon m ha)
        (Set.disjoint_left.mp hEt hb) hab
  have hsub : (⋃ n : ℕ, S^[n] '' E) ⊆ S.source := by
    refine iUnion_subset fun n => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_orbitIn_succ.mp (hcon (n + 1) hx)).2
  have h1 : μ (⋃ n : ℕ, S^[n] '' E) = ∑' n : ℕ, μ (S^[n] '' E) :=
    measure_iUnion hdisj fun n => (isOpen_image_iterate n hE (hcon n)).measurableSet
  have h2 : ∀ n : ℕ, μ (S^[n] '' E) = μ E := fun n => measure_image_iterate hμ n hE (hcon n)
  simp_rw [h2] at h1
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hpos] at h1
  exact hfin (top_le_iff.mp (h1 ▸ measure_mono hsub))

end Measure

end ThreeBody

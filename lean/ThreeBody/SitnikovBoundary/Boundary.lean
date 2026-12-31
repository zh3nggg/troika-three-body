import ThreeBody.SitnikovBoundary.Strata

/-!
# Exact closures and a filtration of the common escape boundary

The downward closure of the allowed counts, not merely the allowed counts
themselves, controls the frontier. The result also covers any choice about
including the zero-terminal-speed part of a selected count.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

/-- Select strata according to a set of exact crossing counts. -/
def selectCounts (A : Set ℕ) (E : ℕ → Set Start) : Set Start :=
  {p | ∃ n ∈ A, p ∈ E n}

/-- Parabolic layers at or before one of the selected counts. -/
def seams (S : System) (A : Set ℕ) : Set Start :=
  {p | ∃ n ∈ A, ∃ k ≤ n, p ∈ parabolicAt S k}

lemma escapeAt_of_not_through (h : p ∉ through S (n+1)) :
    ∃ k ≤ n, p ∈ escapeAt S k := by
  classical
  have hex : ∃ k, k < n+1 ∧ ¬ Returns S.Z (S.land^[k] p) := by
    by_contra! h'
    exact h h'
  obtain ⟨hl, hr⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.le_of_lt_succ hl, ⟨?_, hr⟩⟩
  intro i hi
  by_contra h'
  exact Nat.find_min hex hi ⟨hi.trans hl, h'⟩

/-- A limit of launches with a fixed return count can lose returns.
If it loses any, it has zero terminal speed. -/
lemma closure_escapeAt_upper :
    closure (escapeAt S n) ⊆ hyperbolicAt S n ∪ {p | ∃ k ≤ n, p ∈ parabolicAt S k} := by
  intro p hp
  have hnot : p ∉ through S (n+1) := by
    intro ht
    obtain ⟨q, hq, he⟩ := mem_closure_iff.mp hp _ (isOpen_through _ _) ht
    exact he.2 (hq n n.lt_succ_self)
  obtain ⟨k, hk, he⟩ := escapeAt_of_not_through hnot
  by_cases hh : p ∈ hyperbolicAt S k
  · obtain ⟨q, hq, he'⟩ := mem_closure_iff.mp hp _ (isOpen_hyperbolicAt _ _) hh
    have := escapeAt_unique (hyperbolicAt_subset hq) he'
    exact Or.inl (this ▸ hh)
  · exact Or.inr ⟨k, hk, he, hh⟩

lemma closure_hyperbolicAt_eq_closure_escapeAt (H : S.Symmetric) :
    closure (hyperbolicAt S n) = closure (escapeAt S n) :=
  subset_antisymm (closure_mono hyperbolicAt_subset)
    (closure_minimal (escapeAt_subset_closure_hyperbolicAt H) isClosed_closure)

lemma parabolicAt_disjoint_hyperbolicAt (hp : p ∈ parabolicAt S n) :
    p ∉ hyperbolicAt S m := fun hh =>
  hp.2 ((escapeAt_unique hp.1 (hyperbolicAt_subset hh)).symm ▸ hh)

lemma closure_parabolicAt_upper :
    closure (parabolicAt S n) ⊆ {p | ∃ k ≤ n, p ∈ parabolicAt S k} := by
  intro p hp
  rcases closure_escapeAt_upper
    (closure_mono (show parabolicAt S n ⊆ escapeAt S n from fun _ h => h.1) hp) with h | h
  · obtain ⟨q, hq, he⟩ := mem_closure_iff.mp hp _ (isOpen_hyperbolicAt _ _) h
    exact (parabolicAt_disjoint_hyperbolicAt he hq).elim
  · exact h

lemma isOpen_selectCounts_hyperbolicAt (S : System) (A : Set ℕ) :
    IsOpen (selectCounts A (hyperbolicAt S)) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨n, hn, hp⟩
  filter_upwards [(isOpen_hyperbolicAt S n).mem_nhds hp] with q hq using ⟨n, hn, hq⟩

lemma selectCounts_escapeAt_subset (A : Set ℕ) :
    selectCounts A (escapeAt S) ⊆ S.escaping :=
  fun _ ⟨n, _, hn⟩ => escaping_iff.mpr ⟨n, hn⟩

variable (g : S.Gates) (H : S.Symmetric)

include g H in
theorem closure_parabolicAt :
    closure (parabolicAt S n) = {p | ∃ k ≤ n, p ∈ parabolicAt S k} := by
  refine subset_antisymm closure_parabolicAt_upper ?_
  rintro p ⟨k, hk, hp⟩
  exact parabolicAt_subset_closure_later g H hk hp

include g H in
theorem closure_escapeAt :
    closure (escapeAt S n) = hyperbolicAt S n ∪ {p | ∃ k ≤ n, p ∈ parabolicAt S k} := by
  refine subset_antisymm closure_escapeAt_upper ?_
  rintro p (hp | ⟨k, hk, hp⟩)
  · exact subset_closure (hyperbolicAt_subset hp)
  · exact closure_mono (show parabolicAt S n ⊆ escapeAt S n from fun _ h => h.1)
      (parabolicAt_subset_closure_later g H hk hp)

include g H in
theorem not_isClosed_escapeAt (hn : 0 < n) :
    ¬ IsClosed (escapeAt S n) := by
  obtain ⟨p, hp, _⟩ := exists_parabolicAt_zero S 0
  have h : p ∈ closure (escapeAt S n) := by
    rw [closure_escapeAt g H]
    exact Or.inr ⟨0, hn.le, hp⟩
  intro hc
  rw [hc.closure_eq] at h
  exact hn.ne (escapeAt_unique hp.1 h)

include g H in
lemma seams_subset_closure_oscillatory (A : Set ℕ) :
    seams S A ⊆ closure S.oscillatory :=
  fun _ ⟨_, _, _, _, h⟩ => parabolicAt_subset_closure_oscillatory g H h

variable {A : Set ℕ} {B : Set Start}

include g H in
lemma seams_subset_closure (hlo : selectCounts A (hyperbolicAt S) ⊆ B) :
    seams S A ⊆ closure B := by
  rintro p ⟨n, hn, k, hk, hp⟩
  have hu : hyperbolicAt S n ⊆ B := fun _ h => hlo ⟨n, hn, h⟩
  apply closure_mono hu
  rw [closure_hyperbolicAt_eq_closure_escapeAt H, closure_escapeAt g H]
  exact Or.inr ⟨k, hk, hp⟩

/-- Connected neighbourhoods rule out extra accumulation points created by a
sequence that moves through infinitely many distinct return counts. -/
lemma closure_selectCounts_upper :
    closure (selectCounts A (escapeAt S)) ⊆
      selectCounts A (hyperbolicAt S) ∪ closure (seams S A) := by
  intro p hp
  by_cases he : p ∈ closure (seams S A)
  · exact Or.inr he
  have : LocallyConnectedSpace Start :=
    (isOpen_lt continuous_const continuous_snd :
      IsOpen {p : ℝ × ℝ | 0 < p.2}).locallyConnectedSpace
  let U := (closure (seams S A))ᶜ
  let K := connectedComponentIn U p
  have hpK : p ∈ K := mem_connectedComponentIn he
  have hKo : IsOpen K := isClosed_closure.isOpen_compl.connectedComponentIn
  have hKc : IsPreconnected K := isPreconnected_connectedComponentIn
  have hns {q : Start} (hq : q ∈ K) : q ∉ seams S A :=
    fun h => connectedComponentIn_subset U p hq (subset_closure h)
  obtain ⟨q, hq, n, hn, heq⟩ := mem_closure_iff.mp hp _ hKo hpK
  have hhq : q ∈ hyperbolicAt S n := by
    by_contra h
    exact hns hq ⟨n, hn, n, le_rfl, heq, h⟩
  refine Or.inl ⟨n, hn, hKc.subset_of_closure_inter_subset
    (isOpen_hyperbolicAt S n) ⟨q, hq, hhq⟩ ?_ hpK⟩
  rintro x ⟨hx, hxK⟩
  rcases closure_escapeAt_upper (closure_mono hyperbolicAt_subset hx) with h | ⟨k, hk, hh⟩
  · exact h
  · exact (hns hxK ⟨n, hn, k, hk, hh⟩).elim

include g H in
theorem interior_selectCounts (hlo : selectCounts A (hyperbolicAt S) ⊆ B)
    (hhi : B ⊆ selectCounts A (escapeAt S)) :
    interior B = selectCounts A (hyperbolicAt S) := by
  refine subset_antisymm ?_ (interior_maximal hlo (isOpen_selectCounts_hyperbolicAt S A))
  intro p hp
  obtain ⟨n, hn, he⟩ := hhi (interior_subset hp)
  refine ⟨n, hn, ?_⟩
  by_contra hh
  obtain ⟨q, hq, ho⟩ := mem_closure_iff.mp
    (parabolicAt_subset_closure_oscillatory g H (show p ∈ parabolicAt S n from ⟨he, hh⟩))
    _ isOpen_interior hp
  exact Set.disjoint_left.mp disjoint_escaping_oscillatory
    (selectCounts_escapeAt_subset A (hhi (interior_subset hq))) ho

include g H in
theorem closure_selectCounts (hlo : selectCounts A (hyperbolicAt S) ⊆ B)
    (hhi : B ⊆ selectCounts A (escapeAt S)) :
    closure B = selectCounts A (hyperbolicAt S) ∪ closure (seams S A) :=
  subset_antisymm ((closure_mono hhi).trans closure_selectCounts_upper)
    (union_subset (hlo.trans subset_closure)
      (closure_minimal (seams_subset_closure g H hlo) isClosed_closure))

include g H in
theorem frontier_selectCounts (hlo : selectCounts A (hyperbolicAt S) ⊆ B)
    (hhi : B ⊆ selectCounts A (escapeAt S)) :
    frontier B = closure (seams S A) := by
  rw [frontier_eq_closure_inter_closure]
  refine subset_antisymm ?_ (subset_inter
    (closure_minimal (seams_subset_closure g H hlo) isClosed_closure) ?_)
  · rintro p ⟨hp, hc⟩
    rcases closure_selectCounts_upper (closure_mono hhi hp) with hh | hs
    · obtain ⟨q, hq, hn⟩ := mem_closure_iff.mp hc _ (isOpen_selectCounts_hyperbolicAt S A) hh
      exact (hn (hlo hq)).elim
    · exact hs
  · refine (closure_minimal (seams_subset_closure_oscillatory g H A) isClosed_closure).trans
      (closure_mono ?_)
    exact fun _ ho h => Set.disjoint_left.mp disjoint_escaping_oscillatory
      (selectCounts_escapeAt_subset A (hhi h)) ho

lemma seams_of_infinite (hA : A.Infinite) : seams S A = parabolicEscapes S := by
  ext p
  rw [parabolicEscapes, mem_iUnion]
  constructor
  · rintro ⟨n, _, k, _, hp⟩
    exact ⟨k, hp⟩
  · rintro ⟨k, hp⟩
    obtain ⟨n, hn, hl⟩ := hA.exists_gt k
    exact ⟨n, hn, k, hl.le, hp⟩

lemma all_hyperbolicAt (S : System) :
    selectCounts univ (hyperbolicAt S) = S.escapingHyperbolic := by
  ext p
  simp [selectCounts, escapingHyperbolic_iff]

lemma all_escapeAt (S : System) :
    selectCounts univ (escapeAt S) = S.escaping := by
  ext p
  simp [selectCounts, escaping_iff]

lemma selectCounts_mono (A : Set ℕ) :
    selectCounts A (hyperbolicAt S) ⊆ selectCounts A (escapeAt S) :=
  fun _ ⟨n, hn, hp⟩ => ⟨n, hn, hyperbolicAt_subset hp⟩

include g H in
theorem closure_parabolicEscapes :
    closure (parabolicEscapes S) = closure S.oscillatory := by
  refine subset_antisymm (closure_minimal ?_ isClosed_closure)
    (closure_minimal ?_ isClosed_closure)
  · intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    exact parabolicAt_subset_closure_oscillatory g H hn
  · intro p hp
    have hc := g.oscillatory_subset_closure H hp
    rw [← all_escapeAt] at hc
    rcases closure_selectCounts_upper hc with hh | hs
    · exact (Set.disjoint_left.mp disjoint_escaping_oscillatory
        (selectCounts_escapeAt_subset univ (selectCounts_mono univ hh)) hp).elim
    · rwa [seams_of_infinite Set.infinite_univ] at hs

include g H in
/-- Every infinite subfamily of escape counts has the same frontier, even
when zero-speed escapes are included only selectively. -/
theorem frontier_infinite (hA : A.Infinite)
    (hlo : selectCounts A (hyperbolicAt S) ⊆ B)
    (hhi : B ⊆ selectCounts A (escapeAt S)) :
    frontier B = closure S.oscillatory := by
  rw [frontier_selectCounts g H hlo hhi, seams_of_infinite hA, closure_parabolicEscapes g H]

include g H in
theorem frontier_escaping : frontier S.escaping = closure S.oscillatory := by
  rw [← all_escapeAt]
  exact frontier_infinite g H Set.infinite_univ (selectCounts_mono _) (Subset.refl _)

include g H in
theorem frontier_hyperbolic : frontier S.escapingHyperbolic = closure S.oscillatory := by
  rw [← all_hyperbolicAt]
  exact frontier_infinite g H Set.infinite_univ (Subset.refl _) (selectCounts_mono _)

include g H in
theorem interior_escaping : interior S.escaping = S.escapingHyperbolic := by
  rw [← all_escapeAt, ← all_hyperbolicAt]
  exact interior_selectCounts g H (selectCounts_mono _) (Subset.refl _)

include g H in
/-- Every neighbourhood of any point of the common boundary contains
parabolic escapes and hyperbolic escapes with *every* sufficiently large
exact crossing count. -/
theorem all_late_counts (hp : p ∈ closure S.oscillatory)
    {U : Set Start} (hu : U ∈ 𝓝 p) :
    ∀ᶠ n in atTop, (U ∩ parabolicAt S n).Nonempty ∧ (U ∩ hyperbolicAt S n).Nonempty := by
  rw [← closure_parabolicEscapes g H] at hp
  obtain ⟨V, hv, ho, hpv⟩ := mem_nhds_iff.mp hu
  obtain ⟨q, hq, he⟩ := mem_closure_iff.mp hp V ho hpv
  obtain ⟨k, hk⟩ := mem_iUnion.mp he
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨r, hr, hp'⟩ := mem_closure_iff.mp
    (parabolicAt_subset_closure_later g H hn hk) _ ho hq
  obtain ⟨s, hs, hh⟩ := mem_closure_iff.mp
    (escapeAt_subset_closure_hyperbolicAt H hp'.1) _ ho hr
  exact ⟨⟨r, hv hr, hp'⟩, ⟨s, hv hs, hh⟩⟩

end ThreeBody.Sitnikov.EscapeStrata

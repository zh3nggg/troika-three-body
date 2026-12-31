import ThreeBody.Pinning
import ThreeBody.Dichotomy

/-!
# The containment theorem, in any dimension

`Collar S` is a collar of the outgoing parabolic set inside the domain of the return map,
with the phase advance `τ` of the excursion; `τ` is large exactly for deep excursions.
`PhaseLift` is the only place where dimension or topology matters: on the part of the collar
that avoids the two gates, the phase advance has to agree modulo `2π` with a bounded
continuous function.
-/

open Set Filter Topology MeasureTheory

namespace ThreeBody

variable {X : Type*} [TopologicalSpace X] {S : OpenPartialHomeomorph X X}

/-- A collar of the outgoing parabolic set, with the phase advance of the excursion. -/
structure Collar (S : OpenPartialHomeomorph X X) where
  C : Set X
  τ : X → ℝ
  T₀ : ℝ
  isOpen_C : IsOpen C
  subset_source : C ⊆ S.source
  continuousOn_τ : ContinuousOn τ C
  deep_closed : ∀ x ∈ S.source, x ∈ closure {y ∈ C | T₀ ≤ τ y} → x ∈ C

/-- The phase advance lifts to a bounded function away from the gates `U` and `V`. -/
structure PhaseLift (c : Collar S) (U V : Set X) where
  φ : X → ℝ
  M : ℝ
  continuousOn_φ : ContinuousOn φ {x ∈ c.C | x ∉ U ∧ S x ∉ V}
  bound : ∀ x ∈ c.C, x ∉ U → S x ∉ V → |φ x| ≤ M
  period : ∀ x ∈ c.C, x ∉ U → S x ∉ V → ∃ n : ℤ, c.τ x - φ x = n * (2 * Real.pi)

/-- Never escaping points with arbitrarily deep excursions, infinitely often. -/
def oscillating (c : Collar S) : Set X :=
  {x ∈ neverEscape S | ∀ T : ℝ, ∃ᶠ n in atTop, S^[n] x ∈ c.C ∧ T ≤ c.τ (S^[n] x)}

/-- **Containment.**  Let `K` be a connected set of never escaping points.  If after `n > j`
returns one point of `K` makes a deep excursion, then *all* of `S^n K` is in the collar and
the phase advance is the same up to `2 M`. -/
theorem containment (c : Collar S) {U V : Set X} (L : PhaseLift c U V) {j : ℕ}
    (hU : Disjoint U (orbitIn S.symm (j + 1))) (hV : Disjoint V (neverEscape S))
    {K : Set X} (hK : IsPreconnected K) (hKN : K ⊆ neverEscape S) {n : ℕ} (hn : j < n)
    {x : X} (hx : x ∈ K) (hxC : S^[n] x ∈ c.C) (hT : c.T₀ + 2 * L.M ≤ c.τ (S^[n] x)) :
    S^[n] '' K ⊆ c.C ∧ ∀ y ∈ K, |c.τ (S^[n] y) - c.τ (S^[n] x)| ≤ 2 * L.M := by
  have hKo : K ⊆ orbitIn S n := hKN.trans (neverEscape_subset_orbitIn n)
  have hK' : IsPreconnected (S^[n] '' K) := hK.image _ ((continuousOn_iterate n).mono hKo)
  have hnU : ∀ y ∈ S^[n] '' K, y ∉ U := by
    rintro _ ⟨y, hy, rfl⟩ hyU
    exact Set.disjoint_left.mp hU hyU
      (orbitIn_anti (by omega) (iterate_mem_orbitIn_symm (hKo hy)))
  have hnV : ∀ y ∈ S^[n] '' K, S y ∉ V := by
    rintro _ ⟨y, hy, rfl⟩ hyV
    refine Set.disjoint_left.mp hV hyV ?_
    rw [← Function.iterate_succ_apply' S n y]
    exact neverEscape_iterate (hKN hy) (n + 1)
  have hsub : S^[n] '' K ∩ c.C ⊆ {x ∈ c.C | x ∉ U ∧ S x ∉ V} :=
    fun y hy => ⟨hy.2, hnU y hy.1, hnV y hy.1⟩
  have key := pinning hK' c.isOpen_C (c.continuousOn_τ.mono inter_subset_right)
    (L.continuousOn_φ.mono hsub) (M := L.M) (T₀ := c.T₀)
    (fun y hy => L.bound y hy.2 (hnU y hy.1) (hnV y hy.1))
    (fun y hy => L.period y hy.2 (hnU y hy.1) (hnV y hy.1))
    (by
      rintro _ ⟨y, hy, rfl⟩ hcl
      refine c.deep_closed _ (hKN hy n) (closure_mono ?_ hcl)
      exact fun z hz => ⟨hz.1.2, hz.2⟩)
    ⟨mem_image_of_mem _ hx, hxC⟩ hT
  exact ⟨key.1, fun y hy => key.2 _ (mem_image_of_mem _ hy)⟩

section Measure

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

omit [BorelSpace X] in
/-- **Island law.**  A connected open set of never escaping points is no larger than the
slab of the collar on which the phase advance is pinned. -/
theorem island_law (c : Collar S) {U V : Set X} (L : PhaseLift c U V) {j : ℕ}
    (hμ : ∀ A : Set X, IsOpen A → A ⊆ S.source → μ (S '' A) = μ A)
    (hU : Disjoint U (orbitIn S.symm (j + 1))) (hV : Disjoint V (neverEscape S))
    {K : Set X} (hKo : IsOpen K) (hK : IsPreconnected K) (hKN : K ⊆ neverEscape S)
    {n : ℕ} (hn : j < n) {x : X} (hx : x ∈ K) (hxC : S^[n] x ∈ c.C)
    (hT : c.T₀ + 2 * L.M ≤ c.τ (S^[n] x)) :
    μ K ≤ μ {y ∈ c.C | |c.τ y - c.τ (S^[n] x)| ≤ 2 * L.M} := by
  obtain ⟨h1, h2⟩ := containment c L hU hV hK hKN hn hx hxC hT
  rw [← measure_image_iterate hμ n hKo (hKN.trans (neverEscape_subset_orbitIn n))]
  refine measure_mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨h1 (mem_image_of_mem _ hy), h2 y hy⟩

/-- The deep part of a collar of finite measure has small measure. -/
lemma tendsto_measure_deep (c : Collar S) (hfin : μ S.source ≠ ⊤) :
    Tendsto (fun k : ℕ => μ {y ∈ c.C | (k : ℝ) ≤ c.τ y}) atTop (𝓝 0) := by
  have hmeas : ∀ k : ℕ, MeasurableSet {y ∈ c.C | (k : ℝ) ≤ c.τ y} := by
    intro k
    have h1 : IsOpen (c.C ∩ c.τ ⁻¹' Iio (k : ℝ)) :=
      c.continuousOn_τ.isOpen_inter_preimage c.isOpen_C isOpen_Iio
    have h2 : {y ∈ c.C | (k : ℝ) ≤ c.τ y} = c.C \ (c.C ∩ c.τ ⁻¹' Iio (k : ℝ)) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_Iio]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨h3, fun h5 => absurd h5.2 (not_lt.mpr h4)⟩
      · rintro ⟨h3, h4⟩; exact ⟨h3, not_lt.mp fun h5 => h4 ⟨h3, h5⟩⟩
    rw [h2]; exact c.isOpen_C.measurableSet.diff h1.measurableSet
  have hanti : Antitone fun k : ℕ => {y ∈ c.C | (k : ℝ) ≤ c.τ y} := by
    intro k l hkl y hy
    exact ⟨hy.1, le_trans (by exact_mod_cast hkl) hy.2⟩
  have hinter : (⋂ k : ℕ, {y ∈ c.C | (k : ℝ) ≤ c.τ y}) = ∅ := by
    ext y
    simp only [mem_iInter, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨k, hk⟩ := exists_nat_gt (c.τ y)
    exact ⟨k, fun h => absurd h.2 (not_le.mpr hk)⟩
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun k => (hmeas k).nullMeasurableSet) hanti
    ⟨0, ne_top_of_le_ne_top hfin (measure_mono fun y hy => c.subset_source hy.1)⟩
  rw [hinter, measure_empty] at h
  exact h

/-- **Every oscillating orbit is a limit of orbits that leave**, in any dimension, as soon
as the phase lifts away from the gates. -/
theorem oscillating_subset_closure [LocallyConnectedSpace X] [μ.IsOpenPosMeasure]
    (c : Collar S) {U V : Set X} (L : PhaseLift c U V) {j : ℕ}
    (hμ : ∀ A : Set X, IsOpen A → A ⊆ S.source → μ (S '' A) = μ A)
    (hfin : μ S.source ≠ ⊤)
    (hU : Disjoint U (orbitIn S.symm (j + 1))) (hV : Disjoint V (neverEscape S)) :
    oscillating c ⊆ closure (neverEscape S)ᶜ := by
  rintro x ⟨hxN, hosc⟩
  by_contra hcon
  have hxi : x ∈ interior (neverEscape S) := by
    rw [closure_compl] at hcon
    exact not_not.mp hcon
  set K := connectedComponentIn (interior (neverEscape S)) x with hKdef
  have hKo : IsOpen K := isOpen_interior.connectedComponentIn
  have hK : IsPreconnected K := isPreconnected_connectedComponentIn
  have hxK : x ∈ K := mem_connectedComponentIn hxi
  have hKN : K ⊆ neverEscape S :=
    (connectedComponentIn_subset _ _).trans interior_subset
  have hpos : 0 < μ K := hKo.measure_pos μ ⟨x, hxK⟩
  have hle : ∀ k : ℕ, μ K ≤ μ {y ∈ c.C | (k : ℝ) ≤ c.τ y} := by
    intro k
    obtain ⟨n, hn, hnC, hnT⟩ := (frequently_atTop'.mp
      (hosc (max (c.T₀ + 2 * L.M) (k + 2 * L.M)))) j
    refine (island_law c L hμ hU hV hKo hK hKN hn hxK hnC
      ((le_max_left _ _).trans hnT)).trans (measure_mono ?_)
    rintro y ⟨hyC, hy⟩
    refine ⟨hyC, ?_⟩
    have h1 := (le_max_right (c.T₀ + 2 * L.M) (k + 2 * L.M)).trans hnT
    have h2 := (abs_le.mp hy).1
    linarith
  have h0 : μ K ≤ 0 := ge_of_tendsto' (tendsto_measure_deep c hfin) hle
  exact absurd h0 (not_le.mpr hpos)

end Measure

end ThreeBody

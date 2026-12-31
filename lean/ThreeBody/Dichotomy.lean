import ThreeBody.Iterate

/-!
# The dichotomy: rigid scattering, or two gates

`Ein` is the region of points that have just arrived from infinity along hyperbolic orbits,
`Eout` the region of points about to leave to infinity along hyperbolic orbits.  What is left
over, `(S.source ∪ Eout)ᶜ` and `(S.target ∪ Ein)ᶜ`, consists of the parabolic orbits.
-/

open Set Filter Topology MeasureTheory

namespace ThreeBody

/-- A measure preserving return map together with its incoming and outgoing regions. -/
structure ScatteringMap (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  S : OpenPartialHomeomorph X X
  measure_image : ∀ A : Set X, IsOpen A → A ⊆ S.source → μ (S '' A) = μ A
  finite_source : μ S.source ≠ ⊤
  Ein : Set X
  Eout : Set X
  isOpen_Ein : IsOpen Ein
  isOpen_Eout : IsOpen Eout
  nonempty_Ein : Ein.Nonempty
  nonempty_Eout : Eout.Nonempty
  preconnected_Ein : IsPreconnected Ein
  preconnected_Eout : IsPreconnected Eout
  disjoint_in : Disjoint Ein S.target
  disjoint_out : Disjoint Eout S.source
  compl_source_subset : S.sourceᶜ ⊆ closure Eout
  compl_target_subset : S.targetᶜ ⊆ closure Ein
  parabolic_out : (S.source ∪ Eout)ᶜ ⊆ closure S.source
  parabolic_in : (S.target ∪ Ein)ᶜ ⊆ closure S.target

namespace ScatteringMap

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Time reversal. -/
def symm (F : ScatteringMap X μ) : ScatteringMap X μ where
  S := F.S.symm
  measure_image := by
    intro A hA hAt
    have h1 : IsOpen (F.S.symm '' A) := F.S.symm.isOpen_image_of_subset_source hA hAt
    have h2 : F.S.symm '' A ⊆ F.S.source := by
      rintro _ ⟨x, hx, rfl⟩; exact F.S.map_target (hAt hx)
    have h3 : F.S '' (F.S.symm '' A) = A := by
      rw [← image_comp]
      calc (F.S ∘ F.S.symm) '' A = id '' A :=
            image_congr fun x hx => F.S.right_inv (hAt hx)
        _ = A := image_id A
    rw [← F.measure_image _ h1 h2, h3]
  finite_source := by
    have h1 := F.measure_image _ F.S.open_source subset_rfl
    rw [F.S.image_source_eq_target] at h1
    change μ F.S.target ≠ ⊤
    rw [h1]; exact F.finite_source
  Ein := F.Eout
  Eout := F.Ein
  isOpen_Ein := F.isOpen_Eout
  isOpen_Eout := F.isOpen_Ein
  nonempty_Ein := F.nonempty_Eout
  nonempty_Eout := F.nonempty_Ein
  preconnected_Ein := F.preconnected_Eout
  preconnected_Eout := F.preconnected_Ein
  disjoint_in := F.disjoint_out
  disjoint_out := F.disjoint_in
  compl_source_subset := F.compl_target_subset
  compl_target_subset := F.compl_source_subset
  parabolic_out := F.parabolic_in
  parabolic_in := F.parabolic_out

/-- Some incoming orbit leaves again after exactly `j` returns. -/
def Hit (F : ScatteringMap X μ) (j : ℕ) : Prop :=
  ∃ x ∈ F.Ein, x ∈ orbitIn F.S j ∧ F.S^[j] x ∈ F.Eout

lemma Hit.symm {F : ScatteringMap X μ} {j : ℕ} (h : F.Hit j) : F.symm.Hit j := by
  obtain ⟨x, hx, hxj, hxo⟩ := h
  refine ⟨F.S^[j] x, hxo, iterate_mem_orbitIn_symm hxj, ?_⟩
  change F.S.symm^[j] (F.S^[j] x) ∈ F.Ein
  rw [symm_iterate_iterate hxj le_rfl]
  simpa using hx

lemma Ein_subset_orbitIn (F : ScatteringMap X μ) {j : ℕ} (h : ∀ i < j, ¬ F.Hit i) :
    F.Ein ⊆ orbitIn F.S j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih fun i hi => h i (hi.trans j.lt_succ_self)
    intro x hx
    refine mem_orbitIn_succ.mpr ⟨h1 hx, ?_⟩
    by_contra hcon
    have h2 : F.S^[j] x ∈ closure F.Eout := F.compl_source_subset hcon
    obtain ⟨y, ⟨x', hx', rfl⟩, hyo⟩ := mem_closure_iff.mp h2 _
      (isOpen_image_iterate j F.isOpen_Ein h1) (mem_image_of_mem _ hx)
    exact h j j.lt_succ_self ⟨x', hx', h1 hx', hyo⟩

/-- The exit time of an orbit is unique. -/
lemma exit_unique (F : ScatteringMap X μ) {x : X} {m n : ℕ}
    (hm : x ∈ orbitIn F.S m) (hmo : F.S^[m] x ∈ F.Eout)
    (hn : x ∈ orbitIn F.S n) (hno : F.S^[n] x ∈ F.Eout) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact absurd (hn m h) (Set.disjoint_left.mp F.disjoint_out hmo)
  · exact h
  · exact absurd (hm n h) (Set.disjoint_left.mp F.disjoint_out hno)

/-- An image that avoids the parabolic set and meets the outgoing region lies inside it. -/
lemma image_subset_or_gate (F : ScatteringMap X μ) {j : ℕ} (hmin : ∀ i < j, ¬ F.Hit i)
    (hj : F.Hit j) : F.S^[j] '' F.Ein ⊆ F.Eout ∨
      (F.S^[j] '' F.Ein ∩ (F.S.source ∪ F.Eout)ᶜ).Nonempty := by
  have hEin : F.Ein ⊆ orbitIn F.S j := F.Ein_subset_orbitIn hmin
  by_cases hg : (F.S^[j] '' F.Ein ∩ (F.S.source ∪ F.Eout)ᶜ).Nonempty
  · exact Or.inr hg
  left
  have h1 : F.S^[j] '' F.Ein ⊆ F.S.source ∪ F.Eout := by
    intro y hy
    by_contra hcon
    exact hg ⟨y, hy, hcon⟩
  have h2 : IsPreconnected (F.S^[j] '' F.Ein) :=
    F.preconnected_Ein.image _ ((continuousOn_iterate j).mono hEin)
  obtain ⟨x, hx, -, hxo⟩ := hj
  exact h2.subset_right_of_subset_union F.S.open_source F.isOpen_Eout F.disjoint_out.symm h1
    ⟨_, mem_image_of_mem _ hx, hxo⟩

/-- Two scattering orbits with different numbers of returns exclude the rigid case. -/
theorem not_rigid_of_two_orbits (F : ScatteringMap X μ) {x y : X} {m n : ℕ}
    (hx : x ∈ F.Ein) (hxm : x ∈ orbitIn F.S m) (hxo : F.S^[m] x ∈ F.Eout)
    (hy : y ∈ F.Ein) (hyn : y ∈ orbitIn F.S n) (hyo : F.S^[n] y ∈ F.Eout) (hmn : m ≠ n) :
    ¬ ∃ j, F.Ein ⊆ orbitIn F.S j ∧ F.S^[j] '' F.Ein = F.Eout := by
  rintro ⟨j, h1, h2⟩
  have hx' := F.exit_unique hxm hxo (h1 hx) (h2 ▸ mem_image_of_mem _ hx)
  have hy' := F.exit_unique hyn hyo (h1 hy) (h2 ▸ mem_image_of_mem _ hy)
  exact hmn (hx'.trans hy'.symm)

variable [BorelSpace X] [μ.IsOpenPosMeasure]

lemma exists_hit (F : ScatteringMap X μ) : ∃ j, F.Hit j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := exists_leaves F.measure_image F.finite_source F.isOpen_Ein
    F.nonempty_Ein F.disjoint_in
  exact hn (F.Ein_subset_orbitIn fun i _ => hcon i)

/-- If the incoming region is carried *into* the outgoing one, then conversely the outgoing
region, run backwards, lands in the incoming one. -/
lemma symm_image_subset (F : ScatteringMap X μ) {j : ℕ} (hmin : ∀ i < j, ¬ F.Hit i)
    (hj : F.Hit j) (hsub : F.S^[j] '' F.Ein ⊆ F.Eout) :
    F.S.symm^[j] '' F.Eout ⊆ F.Ein := by
  have hEin : F.Ein ⊆ orbitIn F.S j := F.Ein_subset_orbitIn hmin
  have hmin' : ∀ i < j, ¬ F.symm.Hit i := fun i hi h => hmin i hi h.symm
  have hEout : F.Eout ⊆ orbitIn F.S.symm j := F.symm.Ein_subset_orbitIn hmin'
  set V := F.S.symm^[j] '' F.Eout with hV
  have hVo : IsOpen V := isOpen_image_iterate j F.isOpen_Eout hEout
  -- no point of `V` lies in the target
  have hVt : Disjoint V F.S.target := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, he, rfl⟩ het
    set R : Set X := F.Eout ∩ orbitIn F.S.symm (j + 1) with hR
    have hRo : IsOpen R := F.isOpen_Eout.inter (isOpen_orbitIn _)
    have hRne : R.Nonempty := ⟨e, he, mem_orbitIn_succ.mpr ⟨hEout he, het⟩⟩
    have hRd : Disjoint R F.S.symm.target := F.disjoint_out.mono_left inter_subset_left
    obtain ⟨n, hn⟩ := exists_leaves F.symm.measure_image F.symm.finite_source hRo hRne hRd
    refine hn ?_
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      intro r hr
      refine mem_orbitIn_succ.mpr ⟨ih hr, ?_⟩
      by_contra hcon
      have h2 : F.S.symm^[n] r ∈ closure F.Ein := F.compl_target_subset hcon
      obtain ⟨y, ⟨r', hr', rfl⟩, hyi⟩ := mem_closure_iff.mp h2 _
        (isOpen_image_iterate n hRo ih) (mem_image_of_mem _ hr)
      have h3 : F.S.symm^[n] r' ∈ orbitIn F.S n := by
        have h := iterate_mem_orbitIn_symm (S := F.S.symm) (ih hr')
        rwa [F.S.symm_symm] at h
      have h4 : F.S^[n] (F.S.symm^[n] r') = r' := by
        have h := symm_iterate_iterate (S := F.S.symm) (ih hr') le_rfl
        rw [F.S.symm_symm] at h
        simpa using h
      have h5 : n = j := F.exit_unique h3 (by rw [h4]; exact hr'.1) (hEin hyi)
        (hsub (mem_image_of_mem _ hyi))
      subst h5
      exact Set.disjoint_left.mp F.disjoint_in hyi (mem_orbitIn_succ.mp hr'.2).2
  -- hence `V` avoids the parabolic set as well
  have hVu : V ⊆ F.Ein := by
    intro v hv
    by_contra hvi
    have h1 : v ∈ (F.S.target ∪ F.Ein)ᶜ := by
      rintro (h | h)
      · exact Set.disjoint_left.mp hVt hv h
      · exact hvi h
    obtain ⟨w, hwV, hwt⟩ := mem_closure_iff.mp (F.parabolic_in h1) V hVo hv
    exact Set.disjoint_left.mp hVt hwV hwt
  exact hVu

/-- **Dichotomy.**  Either every hyperbolic scattering orbit makes the same number `j` of
returns and `S^j` carries the incoming region exactly onto the outgoing one, or both
parabolic sets contain a *gate*: an outgoing parabolic point reached from the incoming
region, and an incoming parabolic point that is carried to the outgoing region. -/
theorem dichotomy (F : ScatteringMap X μ) :
    ∃ j, F.Ein ⊆ orbitIn F.S j ∧ F.Eout ⊆ orbitIn F.S.symm j ∧
      (F.S^[j] '' F.Ein = F.Eout ∨
        ((F.S^[j] '' F.Ein ∩ (F.S.source ∪ F.Eout)ᶜ).Nonempty ∧
          (F.S.symm^[j] '' F.Eout ∩ (F.S.target ∪ F.Ein)ᶜ).Nonempty)) := by
  classical
  have hex := F.exists_hit
  set j := Nat.find hex with hjdef
  have hj : F.Hit j := Nat.find_spec hex
  have hmin : ∀ i < j, ¬ F.Hit i := fun i hi => Nat.find_min hex hi
  have hmin' : ∀ i < j, ¬ F.symm.Hit i := fun i hi h => hmin i hi h.symm
  have hEin : F.Ein ⊆ orbitIn F.S j := F.Ein_subset_orbitIn hmin
  have hEout : F.Eout ⊆ orbitIn F.S.symm j := F.symm.Ein_subset_orbitIn hmin'
  refine ⟨j, hEin, hEout, ?_⟩
  rcases F.image_subset_or_gate hmin hj with hU | hU
  · left
    refine hU.antisymm fun e he => ?_
    have h1 : F.S.symm^[j] e ∈ F.Ein :=
      F.symm_image_subset hmin hj hU (mem_image_of_mem _ he)
    refine ⟨_, h1, ?_⟩
    have := symm_iterate_iterate (hEout he) le_rfl
    rw [F.S.symm_symm] at this
    simpa using this
  · right
    refine ⟨hU, ?_⟩
    rcases F.symm.image_subset_or_gate hmin' hj.symm with hV | hV
    · exfalso
      have h1 : F.S.symm.symm^[j] '' F.Ein ⊆ F.Eout :=
        F.symm.symm_image_subset hmin' hj.symm hV
      rw [F.S.symm_symm] at h1
      obtain ⟨y, hy, hyn⟩ := hU
      exact hyn (Or.inr (h1 hy))
    · exact hV

end ScatteringMap

end ThreeBody

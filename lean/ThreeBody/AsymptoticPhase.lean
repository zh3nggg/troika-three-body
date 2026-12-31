import ThreeBody.Sections
import ThreeBody.FibredCollar

/-!
# The interface used for concrete systems: asymptotic phases

`FibredCollar` asks for parametrised collars.  In celestial mechanics one obtains less, and
less is enough: departure and arrival phases that extend continuously to the parabolic sets
`Γout`, `Γin`, and the exact relation "arrival phase = departure phase + phase advance".
-/

open Set Filter Topology MeasureTheory

namespace ThreeBody

variable {X : Type*} [TopologicalSpace X] {S : OpenPartialHomeomorph X X}

/-- Departure and arrival phases of deep excursions. -/
structure AsymptoticPhase (S : OpenPartialHomeomorph X X) extends Collar S where
  Γout : Set X
  Γin : Set X
  αout : X → Circle
  αin : X → Circle
  near_out : ∀ W, IsOpen W → Γout ⊆ W → ∃ T, ∀ x ∈ C, T ≤ τ x → x ∈ W
  near_in : ∀ W, IsOpen W → Γin ⊆ W → ∃ T, ∀ x ∈ C, T ≤ τ x → S x ∈ W
  αout_cont : ContinuousOn αout (C ∪ Γout)
  αin_cont : ContinuousOn αin (S '' C ∪ Γin)
  twist : ∀ x ∈ C, αin (S x) = αout x * Circle.exp (τ x)

/-- Near a set `Γ`, a phase that avoids the section on `Γ \ U` avoids it outside `U`. -/
lemma exists_open_avoid {A Γ U : Set X} (hU : IsOpen U) {α σ : X → Circle}
    (hα : ContinuousOn α (A ∪ Γ)) (hσ : ContinuousOn σ (A ∪ Γ))
    (h : ∀ x ∈ Γ, α x = σ x → x ∈ U) :
    ∃ W, IsOpen W ∧ Γ ⊆ W ∧ ∀ x ∈ W, x ∈ A → α x = σ x → x ∈ U := by
  have h1 : ContinuousOn (fun x => α x / σ x) (A ∪ Γ) := hα.div' hσ
  obtain ⟨O, hO, hOe⟩ := continuousOn_iff'.mp h1 {1}ᶜ isOpen_compl_singleton
  refine ⟨U ∪ O, hU.union hO, ?_, ?_⟩
  · intro x hx
    by_cases hxe : α x = σ x
    · exact Or.inl (h x hx hxe)
    · refine Or.inr (hOe.subset ⟨?_, Or.inr hx⟩).1
      exact fun hcon => hxe (div_eq_one.mp hcon)
  · rintro x (hx | hx) hxA hxe
    · exact hx
    · have h2 := (hOe.superset ⟨hx, Or.inl hxA⟩).1
      exact absurd (div_eq_one.mpr hxe) h2

/-- Gates containing sections yield a deeper collar with a phase lift. -/
theorem AsymptoticPhase.exists_lift (a : AsymptoticPhase S) {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) {σout σin : X → Circle} {h : X → ℝ} {H : ℝ}
    (hσout : ContinuousOn σout (a.C ∪ a.Γout)) (hσin : ContinuousOn σin (S '' a.C ∪ a.Γin))
    (hh : ContinuousOn h a.C) (hH : ∀ x ∈ a.C, |h x| ≤ H)
    (hsec : ∀ x ∈ a.C, σin (S x) = σout x * Circle.exp (h x))
    (hgU : ∀ x ∈ a.Γout, a.αout x = σout x → x ∈ U)
    (hgV : ∀ x ∈ a.Γin, a.αin x = σin x → x ∈ V) :
    ∃ c : Collar S, Nonempty (PhaseLift c U V) ∧ c.τ = a.τ ∧
      ∃ T, ∀ x ∈ a.C, T ≤ a.τ x → x ∈ c.C := by
  obtain ⟨W₁, hW₁, hΓ₁, h₁⟩ := exists_open_avoid hU a.αout_cont hσout hgU
  obtain ⟨W₂, hW₂, hΓ₂, h₂⟩ := exists_open_avoid hV a.αin_cont hσin hgV
  obtain ⟨T₁, hT₁⟩ := a.near_out W₁ hW₁ hΓ₁
  obtain ⟨T₂, hT₂⟩ := a.near_in W₂ hW₂ hΓ₂
  set T := max a.T₀ (max T₁ T₂) with hT
  have hTa : a.T₀ ≤ T := le_max_left _ _
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  let c : Collar S :=
    { C := a.C ∩ a.τ ⁻¹' Ioi T
      τ := a.τ
      T₀ := T + 1
      isOpen_C := a.continuousOn_τ.isOpen_inter_preimage a.isOpen_C isOpen_Ioi
      subset_source := inter_subset_left.trans a.subset_source
      continuousOn_τ := a.continuousOn_τ.mono inter_subset_left
      deep_closed := by
        intro x hxS hx
        have hxC : x ∈ a.C := a.deep_closed x hxS
          (closure_mono (show {y ∈ a.C ∩ a.τ ⁻¹' Ioi T | T + 1 ≤ a.τ y} ⊆
            {y ∈ a.C | a.T₀ ≤ a.τ y} from fun y hy => ⟨hy.1.1, by linarith [hy.2]⟩) hx)
        refine ⟨hxC, ?_⟩
        change T < a.τ x
        by_contra hcon
        have h3 : a.τ x < T + 1 := by linarith [not_lt.mp hcon]
        have h4 : IsOpen (a.C ∩ a.τ ⁻¹' Iio (T + 1)) :=
          a.continuousOn_τ.isOpen_inter_preimage a.isOpen_C isOpen_Iio
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hx _ h4 ⟨hxC, h3⟩
        exact absurd hy2.2 (not_le.mpr hy1.2) }
  have hsub : c.C ⊆ a.C := inter_subset_left
  have hmono : {x ∈ c.C | x ∉ U ∧ S x ∉ V} ⊆ a.C ∪ a.Γout := fun x hx => Or.inl (hsub hx.1)
  refine ⟨c, ⟨phaseLiftOfSections c a.αout σout h H (a.αout_cont.mono hmono)
    (hσout.mono hmono) (hh.mono fun x hx => hsub hx.1) (fun x hx => hH x (hsub hx)) ?_ ?_⟩,
    rfl, T + 1, fun x hx hxT => ⟨hx, by change T < a.τ x; linarith⟩⟩
  · intro x hx hxU heq
    exact hxU (h₁ x (hT₁ x hx.1 (hT1.trans hx.2.le)) hx.1 heq)
  · intro x hx hxV heq
    refine hxV (h₂ (S x) (hT₂ x hx.1 (hT2.trans hx.2.le)) (mem_image_of_mem _ hx.1) ?_)
    rw [a.twist x hx.1, hsec x hx.1]; exact heq

section Measure

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- **Any dimension, asymptotic phases.** -/
theorem AsymptoticPhase.oscillating_subset_closure [LocallyConnectedSpace X]
    [μ.IsOpenPosMeasure] (a : AsymptoticPhase S)
    (hμ : ∀ A : Set X, IsOpen A → A ⊆ S.source → μ (S '' A) = μ A)
    (hfin : μ S.source ≠ ⊤) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {j : ℕ}
    (hUg : Disjoint U (orbitIn S.symm (j + 1))) (hVg : Disjoint V (neverEscape S))
    {σout σin : X → Circle} {h : X → ℝ} {H : ℝ}
    (hσout : ContinuousOn σout (a.C ∪ a.Γout)) (hσin : ContinuousOn σin (S '' a.C ∪ a.Γin))
    (hh : ContinuousOn h a.C) (hH : ∀ x ∈ a.C, |h x| ≤ H)
    (hsec : ∀ x ∈ a.C, σin (S x) = σout x * Circle.exp (h x))
    (hgU : ∀ x ∈ a.Γout, a.αout x = σout x → x ∈ U)
    (hgV : ∀ x ∈ a.Γin, a.αin x = σin x → x ∈ V) :
    oscillating a.toCollar ⊆ closure (neverEscape S)ᶜ := by
  obtain ⟨c, ⟨L⟩, hcτ, T, hdeep⟩ := a.exists_lift hU hV hσout hσin hh hH hsec hgU hgV
  refine Subset.trans ?_ (ThreeBody.oscillating_subset_closure (μ := μ) c L hμ hfin hUg hVg)
  rintro x ⟨hxN, hx⟩
  refine ⟨hxN, fun T' => (hx (max T T')).mono ?_⟩
  rintro n ⟨hn, hnT⟩
  refine ⟨hdeep _ hn ((le_max_left _ _).trans hnT), ?_⟩
  rw [hcτ]; exact (le_max_right _ _).trans hnT

/-- **Two degrees of freedom, asymptotic phases.**  A parabolic orbit is determined by its
asymptotic phase, and scattering is not rigid.  Then every orbit with arbitrarily deep
excursions infinitely often is a limit of hyperbolically escaping orbits, and these orbits
form a nowhere dense set. -/
theorem ScatteringMap.oscillatory_boundary_of_phase [LocallyConnectedSpace X]
    [μ.IsOpenPosMeasure] (F : ScatteringMap X μ) (a : AsymptoticPhase F.S)
    (hout : (F.S.source ∪ F.Eout)ᶜ ⊆ a.Γout) (hin : (F.S.target ∪ F.Ein)ᶜ ⊆ a.Γin)
    (iout : InjOn a.αout a.Γout) (iin : InjOn a.αin a.Γin)
    (hnr : ¬ ∃ j, F.Ein ⊆ orbitIn F.S j ∧ F.S^[j] '' F.Ein = F.Eout) :
    oscillating a.toCollar ⊆ closure F.escaping ∧
      IsNowhereDense (oscillating a.toCollar) := by
  have key : oscillating a.toCollar ⊆ closure F.escaping := by
    obtain ⟨j, hEin, hEout, hrig | ⟨⟨u, huU, hu⟩, ⟨v, hvV, hv⟩⟩⟩ := F.dichotomy
    · exact absurd ⟨j, hEin, hrig⟩ hnr
    refine (a.oscillating_subset_closure (μ := μ) F.measure_image F.finite_source
      (isOpen_image_iterate j F.isOpen_Ein hEin) (isOpen_image_iterate j F.isOpen_Eout hEout)
      (F.gate_out hEin) (F.gate_in hEout) (σout := fun _ => a.αout u)
      (σin := fun _ => a.αin v) (h := fun _ => Complex.arg ((a.αin v / a.αout u : Circle) : ℂ))
      (H := Real.pi) continuousOn_const continuousOn_const continuousOn_const
      (fun _ _ => Complex.abs_arg_le_pi _) ?_ ?_ ?_).trans
      (closure_minimal F.compl_neverEscape_subset isClosed_closure)
    · intro x _; rw [Circle.exp_arg]; exact (mul_div_cancel _ _).symm
    · intro x hx hxe; rw [iout hx (hout hu) hxe]; exact huU
    · intro x hx hxe; rw [iin hx (hin hv) hxe]; exact hvV
  refine ⟨key, ?_⟩
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨p, hpO, hpA⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
  obtain ⟨b, hbO, hbE⟩ := mem_closure_iff.mp (key hpA) _ isOpen_interior hpO
  obtain ⟨d, hdE, hdA⟩ := mem_closure_iff.mp (interior_subset hbO) _ F.isOpen_escaping hbE
  exact Set.disjoint_left.mp F.disjoint_escaping hdE hdA.1

end Measure

end ThreeBody

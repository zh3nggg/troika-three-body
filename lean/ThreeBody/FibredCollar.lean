import ThreeBody.Sections
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Compactness.Compact

/-!
# Parametrised collars and the final theorems

`FibredCollar S Y` records what McGehee-type theorems give near parabolic infinity:
the outgoing parabolic set is `P (y,0)`, the incoming one `Q (y,0)`, `y ∈ Y` compact; the
excursion starting at depth `s` changes the fibre coordinate by `ρ` and the phase by `tw`,
and `tw → ∞` uniformly as `s → 0`.
-/

open Set Filter Topology MeasureTheory

namespace ThreeBody

variable {X : Type*} [TopologicalSpace X] {S : OpenPartialHomeomorph X X}
variable {Y : Type*} [TopologicalSpace Y]

structure FibredCollar (S : OpenPartialHomeomorph X X) (Y : Type*) [TopologicalSpace Y] where
  P : OpenPartialHomeomorph (Y × ℝ) X
  Q : Y × ℝ → X
  ρ : Y × ℝ → Y
  dp : Y × ℝ → ℝ
  tw : Y × ℝ → ℝ
  P_source : P.source = univ ×ˢ Ioo 0 1
  P_cont : ContinuousOn P (univ ×ˢ Ico 0 1)
  Q_cont : ContinuousOn Q (univ ×ˢ Ico 0 1)
  P_mem : P.target ⊆ S.source
  P_zero : ∀ y, P (y, 0) ∉ S.source
  tw_cont : ContinuousOn tw (univ ×ˢ Ioo 0 1)
  tw_top : ∀ T : ℝ, ∃ ε > 0, ∀ y, ∀ s ∈ Ioo (0 : ℝ) ε, T ≤ tw (y, s)
  dp_zero : ∀ δ > 0, ∃ ε > 0, ∀ y, ∀ s ∈ Ioo (0 : ℝ) ε, dp (y, s) ∈ Ico (0 : ℝ) δ
  return_eq : ∀ y, ∀ s ∈ Ioo (0 : ℝ) 1, dp (y, s) ∈ Ico (0 : ℝ) 1 →
    S (P (y, s)) = Q (ρ (y, s), dp (y, s))

/-- Never escaping points whose returns accumulate on the outgoing parabolic set. -/
def accumulating (D : FibredCollar S Y) : Set X :=
  {x ∈ neverEscape S | ∀ ε > 0, ∃ᶠ n in atTop, ∃ y, ∃ s ∈ Ioo (0 : ℝ) ε, S^[n] x = D.P (y, s)}

lemma tube [CompactSpace Y] {R : Y × ℝ → X} (hR : ContinuousOn R (univ ×ˢ Ico (0 : ℝ) 1))
    {K₀ : Set Y} (hK₀ : IsClosed K₀) {W : Set X} (hW : IsOpen W)
    (h : ∀ y ∈ K₀, R (y, 0) ∈ W) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ y ∈ K₀, ∀ s ∈ Ico (0 : ℝ) ε, R (y, s) ∈ W := by
  have hc : IsCompact K₀ := hK₀.isCompact
  have h1 : ∀ᶠ z in 𝓝ˢ (K₀ ×ˢ ({0} : Set ℝ)),
      z ∈ (univ ×ˢ Ico (0 : ℝ) 1 : Set (Y × ℝ)) → R z ∈ W := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    obtain rfl : s = 0 := hs
    exact eventually_nhdsWithin_iff.mp
      ((hR (y, 0) ⟨trivial, by simp⟩).tendsto.eventually (hW.mem_nhds (h y hy)))
  rw [hc.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at h1
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.mp h1
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.mp hpb
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun y hy s hs => ?_⟩
  refine hab (hpa.self_of_nhdsSet y hy) (hεb ?_)
    ⟨trivial, hs.1, hs.2.trans_le (min_le_right _ _)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  exact hs.2.trans_le (min_le_left _ _)

/-- Gates that contain sections of the phase circle yield a collar with a phase lift. -/
theorem exists_collar [CompactSpace Y] [T2Space X] (D : FibredCollar S Y) {U V : Set X}
    (hUo : IsOpen U) (hVo : IsOpen V) {α σ₀ σ₁ : Y → Circle} {h : Y × ℝ → ℝ} {H : ℝ}
    (hα : Continuous α) (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hh : ContinuousOn h (univ ×ˢ Ioo 0 1)) (hH : ∀ y, ∀ s ∈ Ioo (0 : ℝ) 1, |h (y, s)| ≤ H)
    (hphase : ∀ y, ∀ s ∈ Ioo (0 : ℝ) 1, α (D.ρ (y, s)) = α y * Circle.exp (D.tw (y, s)))
    (hsec : ∀ y, ∀ s ∈ Ioo (0 : ℝ) 1, σ₁ (D.ρ (y, s)) = σ₀ y * Circle.exp (h (y, s)))
    (hU : ∀ y, α y = σ₀ y → D.P (y, 0) ∈ U) (hV : ∀ y, α y = σ₁ y → D.Q (y, 0) ∈ V) :
    ∃ c : Collar S, Nonempty (PhaseLift c U V) ∧
      ∀ T, ∃ ε > 0, ∀ y, ∀ s ∈ Ioo (0 : ℝ) ε, D.P (y, s) ∈ c.C ∧ T ≤ c.τ (D.P (y, s)) := by
  obtain ⟨ε₁, hε₁, hε₁1, hU'⟩ := tube D.P_cont (isClosed_eq hα hσ₀) hUo hU
  obtain ⟨ε₂, hε₂, hε₂1, hV'⟩ := tube D.Q_cont (isClosed_eq hα hσ₁) hVo hV
  obtain ⟨ε₃, hε₃, hdp⟩ := D.dp_zero ε₂ hε₂
  set ε := min ε₁ ε₃ / 2 with hεdef
  have hmin : 0 < min ε₁ ε₃ := lt_min hε₁ hε₃
  have hε : 0 < ε := by positivity
  have hεlt₁ : ε < ε₁ := by have := min_le_left ε₁ ε₃; linarith
  have hεlt₃ : ε < ε₃ := by have := min_le_right ε₁ ε₃; linarith
  have hε1 : ε < 1 := hεlt₁.trans_le hε₁1
  have hsrc : (univ ×ˢ Ioo (0 : ℝ) ε : Set (Y × ℝ)) ⊆ D.P.source := by
    rw [D.P_source]; exact prod_mono subset_rfl (Ioo_subset_Ioo_right hε1.le)
  have hinv : ∀ y, ∀ s ∈ Ioo (0 : ℝ) ε, D.P.symm (D.P (y, s)) = (y, s) :=
    fun y s hs => D.P.left_inv (hsrc ⟨trivial, hs⟩)
  -- `tw` is bounded on the outer half of the collar
  obtain ⟨B, hB⟩ : ∃ B, ∀ y, ∀ s ∈ Icc (ε / 2) ε, D.tw (y, s) ≤ B := by
    have hK : IsCompact (univ ×ˢ Icc (ε / 2) ε : Set (Y × ℝ)) :=
      isCompact_univ.prod isCompact_Icc
    have hco : ContinuousOn D.tw (univ ×ˢ Icc (ε / 2) ε) :=
      D.tw_cont.mono (prod_mono subset_rfl fun s hs =>
        ⟨(half_pos hε).trans_le hs.1, hs.2.trans_lt hε1⟩)
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hco).bddAbove
    exact ⟨B, fun y s hs => hB (mem_image_of_mem _ ⟨trivial, hs⟩)⟩
  set C : Set X := D.P '' (univ ×ˢ Ioo (0 : ℝ) ε) with hC
  have hCo : IsOpen C := D.P.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) hsrc
  have hCt : C ⊆ D.P.target := by
    rintro _ ⟨z, hz, rfl⟩; exact D.P.map_source (hsrc hz)
  have hsymm : ContinuousOn D.P.symm C := D.P.continuousOn_symm.mono hCt
  let c : Collar S :=
    { C := C
      τ := fun x => D.tw (D.P.symm x)
      T₀ := B + 1
      isOpen_C := hCo
      subset_source := hCt.trans D.P_mem
      continuousOn_τ := by
        refine D.tw_cont.comp hsymm ?_
        rintro _ ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
        rw [hinv y s hs]
        exact ⟨trivial, hs.1, hs.2.trans hε1⟩
      deep_closed := by
        intro x hxS hx
        have hZ : IsClosed (D.P '' (univ ×ˢ Icc (0 : ℝ) (ε / 2))) := by
          refine ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
            (D.P_cont.mono (prod_mono subset_rfl fun s hs => ?_))).isClosed
          exact ⟨hs.1, by linarith [hs.2]⟩
        have hsub : {y ∈ C | B + 1 ≤ D.tw (D.P.symm y)} ⊆
            D.P '' (univ ×ˢ Icc (0 : ℝ) (ε / 2)) := by
          rintro _ ⟨⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩, hT⟩
          rw [hinv y s hs] at hT
          refine ⟨(y, s), ⟨trivial, hs.1.le, ?_⟩, rfl⟩
          by_contra hcon
          have := hB y s ⟨(not_le.mp hcon).le, hs.2.le⟩
          linarith
        obtain ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩ := closure_minimal hsub hZ hx
        refine ⟨(y, s), ⟨trivial, lt_of_le_of_ne hs.1 ?_, by linarith [hs.2]⟩, rfl⟩
        rintro h0
        have h0' : s = 0 := h0.symm
        subst h0'
        exact D.P_zero y hxS }
  have hcC : c.C = C := rfl
  have hcτ : ∀ x, c.τ x = D.tw (D.P.symm x) := fun _ => rfl
  have hmaps : MapsTo D.P.symm C (univ ×ˢ Ioo 0 1) := by
    rintro _ ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
    rw [hinv y s hs]; exact ⟨trivial, hs.1, hs.2.trans hε1⟩
  have hfst : ContinuousOn (fun x => (D.P.symm x).1) C := continuous_fst.comp_continuousOn hsymm
  have hmono : {x ∈ c.C | x ∉ U ∧ S x ∉ V} ⊆ C := fun x hx => hx.1
  refine ⟨c, ⟨phaseLiftOfSections c (fun x => α (D.P.symm x).1) (fun x => σ₀ (D.P.symm x).1)
    (fun x => h (D.P.symm x)) H
    ((hα.comp_continuousOn hfst).mono hmono) ((hσ₀.comp_continuousOn hfst).mono hmono)
    ((hh.comp hsymm hmaps).mono hmono) ?_ ?_ ?_⟩, ?_⟩
  · intro x hx
    exact hH _ _ (hmaps hx).2
  · rintro _ ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩ hnU heq
    simp only [hinv y s hs] at heq
    exact hnU (hU' y heq s ⟨hs.1.le, hs.2.trans hεlt₁⟩)
  · rintro _ ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩ hnV heq
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hε1⟩
    simp only [hcτ, hinv y s hs] at heq
    rw [← hphase y s hs1, ← hsec y s hs1] at heq
    have hd := hdp y s ⟨hs.1, hs.2.trans hεlt₃⟩
    refine hnV ?_
    rw [D.return_eq y s hs1 ⟨hd.1, hd.2.trans_le hε₂1⟩]
    exact hV' _ heq _ hd
  · intro T
    obtain ⟨ε', hε', hT⟩ := D.tw_top T
    refine ⟨min ε ε', lt_min hε hε', fun y s hs => ?_⟩
    have hs' : s ∈ Ioo (0 : ℝ) ε := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    refine ⟨⟨(y, s), ⟨trivial, hs'⟩, rfl⟩, ?_⟩
    rw [hcτ, hinv y s hs']
    exact hT y s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- **Any dimension.**  If the gates contain sections of the phase circle over the whole
(compact) parabolic set, then every never escaping orbit that accumulates on parabolic
infinity is a limit of orbits that leave. -/
theorem accumulating_subset_closure [CompactSpace Y] [T2Space X] [LocallyConnectedSpace X]
    [μ.IsOpenPosMeasure] (D : FibredCollar S Y)
    (hμ : ∀ A : Set X, IsOpen A → A ⊆ S.source → μ (S '' A) = μ A)
    (hfin : μ S.source ≠ ⊤) {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V) {j : ℕ}
    (hUg : Disjoint U (orbitIn S.symm (j + 1))) (hVg : Disjoint V (neverEscape S))
    {α σ₀ σ₁ : Y → Circle} {h : Y × ℝ → ℝ} {H : ℝ}
    (hα : Continuous α) (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hh : ContinuousOn h (univ ×ˢ Ioo 0 1)) (hH : ∀ y, ∀ s ∈ Ioo (0 : ℝ) 1, |h (y, s)| ≤ H)
    (hphase : ∀ y, ∀ s ∈ Ioo (0 : ℝ) 1, α (D.ρ (y, s)) = α y * Circle.exp (D.tw (y, s)))
    (hsec : ∀ y, ∀ s ∈ Ioo (0 : ℝ) 1, σ₁ (D.ρ (y, s)) = σ₀ y * Circle.exp (h (y, s)))
    (hU : ∀ y, α y = σ₀ y → D.P (y, 0) ∈ U) (hV : ∀ y, α y = σ₁ y → D.Q (y, 0) ∈ V) :
    accumulating D ⊆ closure (neverEscape S)ᶜ := by
  obtain ⟨c, ⟨L⟩, hdeep⟩ := exists_collar D hUo hVo hα hσ₀ hσ₁ hh hH hphase hsec hU hV
  refine Subset.trans ?_ (oscillating_subset_closure (μ := μ) c L hμ hfin hUg hVg)
  rintro x ⟨hxN, hx⟩
  refine ⟨hxN, fun T => ?_⟩
  obtain ⟨ε, hε, hT⟩ := hdeep T
  refine (hx ε hε).mono ?_
  rintro n ⟨y, s, hs, hn⟩
  rw [hn]; exact hT y s hs

namespace ScatteringMap

/-- Points that leave through the outgoing region after finitely many returns. -/
def escaping (F : ScatteringMap X μ) : Set X :=
  {x | ∃ n, x ∈ orbitIn F.S n ∧ F.S^[n] x ∈ F.Eout}

omit [BorelSpace X] in
lemma isOpen_escaping (F : ScatteringMap X μ) : IsOpen F.escaping := by
  have : F.escaping = ⋃ n, orbitIn F.S n ∩ F.S^[n] ⁻¹' F.Eout := by
    ext x; simp [escaping]
  rw [this]
  exact isOpen_iUnion fun n =>
    (continuousOn_iterate n).isOpen_inter_preimage (isOpen_orbitIn n) F.isOpen_Eout

omit [BorelSpace X] in
lemma disjoint_escaping (F : ScatteringMap X μ) : Disjoint F.escaping (neverEscape F.S) := by
  rw [Set.disjoint_left]
  rintro x ⟨n, -, hn⟩ hx
  exact Set.disjoint_left.mp F.disjoint_out hn (hx n)

omit [BorelSpace X] in
lemma compl_neverEscape_subset (F : ScatteringMap X μ) :
    (neverEscape F.S)ᶜ ⊆ closure F.escaping := by
  classical
  intro x hx
  have hex : ∃ n, F.S^[n] x ∉ F.S.source := by
    by_contra hcon; push Not at hcon; exact hx hcon
  set n := Nat.find hex
  have hn : F.S^[n] x ∉ F.S.source := Nat.find_spec hex
  have hxn : x ∈ orbitIn F.S n := fun i hi => not_not.mp (Nat.find_min hex hi)
  rw [mem_closure_iff]
  intro O hO hxO
  have h1 : IsOpen (F.S^[n] '' (O ∩ orbitIn F.S n)) :=
    isOpen_image_iterate n (hO.inter (isOpen_orbitIn n)) inter_subset_right
  obtain ⟨_, ⟨z, hz, rfl⟩, hzo⟩ := mem_closure_iff.mp (F.compl_source_subset hn) _ h1
    (mem_image_of_mem _ ⟨hxO, hxn⟩)
  exact ⟨z, hz.1, n, hz.2, hzo⟩

omit [BorelSpace X] in
/-- Points that came from the incoming region `j` returns ago have no longer past. -/
lemma gate_out (F : ScatteringMap X μ) {j : ℕ} (hEin : F.Ein ⊆ orbitIn F.S j) :
    Disjoint (F.S^[j] '' F.Ein) (orbitIn F.S.symm (j + 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hcon
  have h1 := (mem_orbitIn_succ.mp hcon).2
  rw [symm_iterate_iterate (hEin hx) le_rfl] at h1
  exact Set.disjoint_left.mp F.disjoint_in hx (by simpa using h1)

omit [BorelSpace X] in
/-- Points that reach the outgoing region after `j` returns do escape. -/
lemma gate_in (F : ScatteringMap X μ) {j : ℕ} (hEout : F.Eout ⊆ orbitIn F.S.symm j) :
    Disjoint (F.S.symm^[j] '' F.Eout) (neverEscape F.S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, he, rfl⟩ hcon
  have h1 := hcon j
  have h2 := symm_iterate_iterate (S := F.S.symm) (hEout he) le_rfl
  rw [F.S.symm_symm] at h2
  rw [h2] at h1
  exact Set.disjoint_left.mp F.disjoint_out he (by simpa using h1)

/-- **Two degrees of freedom.**  If scattering is not rigid, every never escaping orbit that
accumulates on parabolic infinity (in particular every oscillatory orbit) is a limit of
hyperbolically escaping orbits, and these orbits form a nowhere dense set. -/
theorem oscillatory_boundary [T2Space X] [LocallyConnectedSpace X] [μ.IsOpenPosMeasure]
    (F : ScatteringMap X μ) (D : FibredCollar F.S Circle)
    (hρ : ∀ y, ∀ s ∈ Ioo (0 : ℝ) 1, D.ρ (y, s) = y * Circle.exp (D.tw (y, s)))
    (hP : ∀ x ∈ (F.S.source ∪ F.Eout)ᶜ, ∃ y, D.P (y, 0) = x)
    (hQ : ∀ x ∈ (F.S.target ∪ F.Ein)ᶜ, ∃ y, D.Q (y, 0) = x)
    (hnr : ¬ ∃ j, F.Ein ⊆ orbitIn F.S j ∧ F.S^[j] '' F.Ein = F.Eout) :
    accumulating D ⊆ closure F.escaping ∧ IsNowhereDense (accumulating D) := by
  have key : accumulating D ⊆ closure F.escaping := by
    obtain ⟨j, hEin, hEout, hrig | ⟨⟨u, huU, hu⟩, ⟨v, hvV, hv⟩⟩⟩ := F.dichotomy
    · exact absurd ⟨j, hEin, hrig⟩ hnr
    obtain ⟨y₀, rfl⟩ := hP u hu
    obtain ⟨y₁, rfl⟩ := hQ v hv
    have hUg := F.gate_out hEin
    have hVg := F.gate_in hEout
    refine (accumulating_subset_closure (μ := μ) D F.measure_image F.finite_source
      (isOpen_image_iterate j F.isOpen_Ein hEin) (isOpen_image_iterate j F.isOpen_Eout hEout)
      hUg hVg (α := id) (σ₀ := fun _ => y₀) (σ₁ := fun _ => y₁)
      (h := fun _ => Complex.arg ((y₁ / y₀ : Circle) : ℂ)) (H := Real.pi) continuous_id
      continuous_const continuous_const continuousOn_const
      (fun _ _ _ => Complex.abs_arg_le_pi _) ?_ ?_ ?_ ?_).trans
      (closure_minimal F.compl_neverEscape_subset isClosed_closure)
    · intro y s hs; exact hρ y s hs
    · intro y s _; rw [Circle.exp_arg]; exact (mul_div_cancel y₀ y₁).symm
    · rintro y rfl; exact huU
    · rintro y rfl; exact hvV
  refine ⟨key, ?_⟩
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨a, haO, haA⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
  obtain ⟨b, hbO, hbE⟩ := mem_closure_iff.mp (key haA) _ isOpen_interior haO
  obtain ⟨d, hdE, hdA⟩ := mem_closure_iff.mp (interior_subset hbO) _ F.isOpen_escaping hbE
  exact Set.disjoint_left.mp F.disjoint_escaping hdE hdA.1

end ScatteringMap

end ThreeBody

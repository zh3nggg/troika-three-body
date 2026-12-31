import ThreeBody.SitnikovOscillation
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# How many oscillatory motions are there?

Every arc of launches that crosses the parabolic curve contains oscillatory launches.  So at
every date there are launch speeds, accumulating at the parabolic speed from below, for which the
motion is oscillatory, and the set of oscillatory launches has Hausdorff dimension at least `1`
in the plane, for every eccentricity `0 < e < 1`.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

namespace System

variable {S : System}

/-- An arc of launches that all come back, except the last one. -/
structure EdgeOfReturns (S : System) (γ : ℝ → Start) (a b : ℝ) : Prop where
  lt : a < b
  cont : ContinuousOn γ (Icc a b)
  returns : ∀ s ∈ Ico a b, Returns S.Z (γ s)
  last : ¬ Returns S.Z (γ b)

/-- Launches with infinitely many flights whose durations exceed any prescribed sequence. -/
def LongFlights (S : System) (N : ℕ → ℝ) (p : Start) : Prop :=
  ∀ n, Returns S.Z (S.land^[n] p) ∧ N n ≤ returnTime S.Z (S.land^[n] p)

namespace Gates

variable (g : S.Gates)

include g in
/-- The step for arbitrary arcs. -/
lemma edge_step (H : S.Symmetric) {γ : ℝ → Start} {a b : ℝ} (h : EdgeOfReturns S γ a b) (N : ℝ) :
    ∃ a' b', a < a' ∧ a' ≤ b' ∧ b' < b ∧
      (∀ s ∈ Icc a' b', Returns S.Z (γ s) ∧ N ≤ returnTime S.Z (γ s)) ∧
      EdgeOfReturns S (S.land ∘ γ) a' b' := by
  have hαβ := g.lt
  have hπ := pi_pos
  -- close to the end all flights are long
  have hlong (M : ℝ) : ∀ᶠ s in 𝓝[<] b, M < returnTime S.Z (γ s) := by
    have h1 : ∀ᶠ q in 𝓝 (γ b), Returns S.Z q → M < returnTime S.Z q :=
      S.launch.eventually_lt_returnTime fun s hs => pos_of_not_returns h.last hs.1
    have h2 : Tendsto γ (𝓝[Ico a b] b) (𝓝 (γ b)) :=
      (h.cont b ⟨h.lt.le, le_rfl⟩).mono Ico_subset_Icc_self
    have h3 := (h2.eventually h1).and self_mem_nhdsWithin
    rw [nhdsWithin_Ico_eq_nhdsLT h.lt] at h3
    exact h3.mono fun s hs => hs.1 (h.returns s hs.2)
  obtain ⟨c, hcb, hcs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp
    ((hlong (max N g.threshold)).and (Ioo_mem_nhdsLT h.lt))
  set c' := (c + b) / 2 with hc'
  have hc'b : c' < b := by have : c < b := hcb; linarith
  have hcc' : c < c' := by have : c < b := hcb; linarith
  have hsubc : Ico c' b ⊆ Ioo a b := fun s hs => (hcs ⟨hcc'.trans_le hs.1, hs.2⟩).2
  have hT : ∀ s ∈ Ico c' b, max N g.threshold < returnTime S.Z (γ s) := fun s hs =>
    (hcs ⟨hcc'.trans_le hs.1, hs.2⟩).1
  have hret : ∀ s ∈ Ico c' b, Returns S.Z (γ s) := fun s hs =>
    h.returns s (Ioo_subset_Ico_self (hsubc hs))
  have hcont : ∀ s ∈ Ico c' b, ContinuousWithinAt (S.land ∘ γ) (Icc a b) s := fun s hs =>
    (continuousAt_land (hret s hs)).comp_continuousWithinAt
      (h.cont s (Ioo_subset_Icc_self (hsubc hs)))
  -- a year that the landings have not reached yet at `c'`
  obtain ⟨k, hk⟩ := exists_nat_gt (((S.land (γ c')).1.1 - g.α) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hk
  set A := g.α + 2 * π * (k : ℤ) with hA
  set B := g.β + 2 * π * (k : ℤ) with hB
  -- dates of launch stay bounded below near the end
  have hdate : ∀ᶠ s in 𝓝[<] b, (γ b).1.1 - 1 < (γ s).1.1 := by
    have h2 : Tendsto (fun s => (γ s).1.1) (𝓝[Ico a b] b) (𝓝 (γ b).1.1) :=
      ((by fun_prop : Continuous fun q : Start => q.1.1).tendsto _).comp
        ((h.cont b ⟨h.lt.le, le_rfl⟩).mono Ico_subset_Icc_self)
    rw [nhdsWithin_Ico_eq_nhdsLT h.lt] at h2
    exact h2.eventually (lt_mem_nhds (by linarith))
  obtain ⟨d, ⟨hd1, hd2⟩, hd3⟩ := ((hdate.and (hlong (B - (γ b).1.1 + 1))).and
    (Ioo_mem_nhdsLT hc'b)).exists
  have hdB : B < (S.land (γ d)).1.1 := by
    rw [land_date (hret d ⟨hd3.1.le, hd3.2⟩)]; linarith
  have hsubd : Icc c' d ⊆ Ico c' b := fun x hx => ⟨hx.1, hx.2.trans_lt hd3.2⟩
  obtain ⟨s, t, hs, hst, ht, hfs, hft, -⟩ := exists_crossing (f := fun s => (S.land (γ s)).1.1)
    (A := A) (B := B) hd3.1.le
    (fun x hx => ((by fun_prop : Continuous fun q : Start => q.1.1).continuousAt.comp_continuousWithinAt
      (hcont x (hsubd hx))).mono fun y hy =>
        Ioo_subset_Icc_self (hsubc (hsubd hy)))
    (by rw [hA]; push_cast; linarith) (by rw [hA, hB]; linarith) hdB
  have hsub : Icc s t ⊆ Ico c' b := fun x hx => ⟨hs.le.trans hx.1, hx.2.trans_lt (ht.trans hd3.2)⟩
  have hSc : ContinuousOn (S.land ∘ γ) (Icc s t) := fun x hx =>
    (hcont x (hsub hx)).mono fun y hy => Ioo_subset_Icc_self (hsubc (hsub hy))
  have hs1 := (g.land_returns H (hret s (hsub ⟨le_rfl, hst.le⟩)) k hfs).1
  have ht1 := g.land_escapes H (hret t (hsub ⟨hst.le, le_rfl⟩)) k hft
    ((le_max_right _ _).trans_lt (hT t (hsub ⟨hst.le, le_rfl⟩)))
  set U := Icc s t ∩ (S.land ∘ γ) ⁻¹' {q | Returns S.Z q}ᶜ with hU
  have hUc : IsClosed U :=
    hSc.preimage_isClosed_of_isClosed isClosed_Icc S.launch.isOpen_returns.isClosed_compl
  have hUb : BddBelow U := ⟨s, fun x hx => hx.1.1⟩
  have hu := hUc.csInf_mem ⟨t, ⟨hst.le, le_rfl⟩, ht1⟩ hUb
  set u := sInf U
  have hsu : s < u := lt_of_le_of_ne hu.1.1 fun he => by
    have h1 : ¬ Returns S.Z (S.land (γ u)) := hu.2
    rw [← he] at h1; exact h1 hs1
  have hsubu : Icc s u ⊆ Icc s t := Icc_subset_Icc_right hu.1.2
  have hac' : a < c' := (hsubc ⟨le_rfl, hc'b⟩).1
  refine ⟨s, u, hac'.trans hs, hsu.le, hu.1.2.trans_lt (ht.trans hd3.2), fun x hx =>
    ⟨hret x (hsub (hsubu hx)), ((le_max_left _ _).trans_lt (hT x (hsub (hsubu hx)))).le⟩,
    hsu, hSc.mono hsubu, fun x hx => ?_, hu.2⟩
  by_contra hc
  exact absurd (csInf_le hUb ⟨⟨hx.1, hx.2.le.trans hu.1.2⟩, hc⟩) (not_le.mpr hx.2)

include g in
/-- **Every arc that ends on the parabolic curve contains oscillatory launches**, with flights
at least as long as prescribed. -/
theorem exists_longFlights (H : S.Symmetric) {γ : ℝ → Start} {a b : ℝ}
    (h : EdgeOfReturns S γ a b) (N : ℕ → ℝ) : ∃ s ∈ Ioo a b, LongFlights S N (γ s) :=
  nested_arcs S.land (fun n => {q | Returns S.Z q ∧ N n ≤ returnTime S.Z q})
    (fun _ γ a b => EdgeOfReturns S γ a b)
    (fun n _ _ _ h => by
      obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := g.edge_step H h (N n)
      exact ⟨a', b', h1, h2, h3, h4, h5⟩) h

include g in
/-- **At every date** the parabolic speed is a limit of speeds of oscillatory launches. -/
theorem exists_speed (H : S.Symmetric) (N : ℕ → ℝ) (t : ℝ) : ∃ p : Start, p.1.1 = t ∧
    ¬ Returns S.Z p ∧ ∀ ε > 0, ∃ q : Start, q.1.1 = t ∧ p.1.2 - ε < q.1.2 ∧ q.1.2 < p.1.2 ∧
      LongFlights S N q := by
  obtain ⟨p, hp1, hp2, hp3, -⟩ := exists_critical (S := S) t
  refine ⟨p, hp1, hp2, fun ε hε => ?_⟩
  have hp := p.2
  set a := max (p.1.2 / 2) (p.1.2 - ε / 2) with ha
  have ha0 : 0 < a := lt_max_of_lt_left (by linarith)
  have hab : a < p.1.2 := max_lt (by linarith) (by linarith)
  let γ : ℝ → Start := fun u => start t (max u a) (lt_max_of_lt_right ha0)
  have hγb : γ p.1.2 = p := Subtype.ext (Prod.ext hp1.symm (max_eq_left hab.le))
  obtain ⟨s, hs, hsN⟩ := g.exists_longFlights H (γ := γ) (a := a) (b := p.1.2)
    ⟨hab, (Continuous.subtype_mk (by fun_prop) _).continuousOn,
      fun s hs => hp3 _ rfl (max_lt hs.2 hab), by rwa [hγb]⟩ N
  have hsa : (γ s).1.2 = s := max_eq_left hs.1.le
  refine ⟨γ s, rfl, ?_, by rw [hsa]; exact hs.2, hsN⟩
  rw [hsa]
  have := le_max_right (p.1.2 / 2) (p.1.2 - ε / 2)
  linarith [hs.1]

end Gates

/-- The launch leads to an oscillatory motion: unbounded, but back at the centre for ever. -/
def Oscillatory (S : System) (p : Start) : Prop :=
  (∀ R T, ∃ t, T ≤ t ∧ R < |S.Z p t|) ∧ ∀ T, ∃ t, T ≤ t ∧ S.Z p t = 0

/-- Flights of unbounded duration mean oscillation. -/
theorem oscillatory_of_longFlights {p : Start} (h : LongFlights S (fun n => n + 1) p) :
    S.Oscillatory p := by
  have hret := fun n => (h n).1
  have hstep (n : ℕ) : (S.land^[n + 1] p).1.1
      = (S.land^[n] p).1.1 + returnTime S.Z (S.land^[n] p) := by
    rw [Function.iterate_succ', Function.comp_apply, land_date (hret n)]
  have hlate (n : ℕ) : (n : ℝ) ≤ (S.land^[n] p).1.1 - p.1.1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (h n).2
      rw [hstep]; push_cast
      linarith [n.cast_nonneg (α := ℝ)]
  refine ⟨fun R T => ?_, fun T => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (max T (π * √((R ^ 2 + S.M) * √(R ^ 2 + S.M))))
    by_contra hcon
    push Not at hcon
    have h1 := returnTime_le_of_bounded (hret N) (R := R) fun s hs => by
      have h2 := hcon ((S.land^[N] p).1.1 - p.1.1 + s) (by
        linarith [hlate N, hs.1, (le_max_left _ _).trans hN])
      rw [Z_iterate hret N s, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h2
      exact (le_abs_self _).trans h2
    have h3 := (h N).2
    linarith [(le_max_right _ _).trans hN]
  · obtain ⟨N, hN⟩ := exists_nat_ge T
    refine ⟨(S.land^[N] p).1.1 - p.1.1, hN.trans (hlate N), ?_⟩
    have := Z_iterate hret N 0
    simpa using this

/-- The set of dates and speeds of oscillatory launches. -/
def oscillatorySet (S : System) : Set (ℝ × ℝ) := {x | ∃ h : 0 < x.2, S.Oscillatory ⟨x, h⟩}

/-- **Dimension.**  If there are gates, the oscillatory launches project onto all dates, so their
Hausdorff dimension is at least `1`. -/
theorem Gates.one_le_dimH (g : S.Gates) (H : S.Symmetric) : 1 ≤ dimH S.oscillatorySet := by
  have h1 : Prod.fst '' S.oscillatorySet = (univ : Set ℝ) := by
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨p, -, -, hp⟩ := g.exists_speed H (fun n => n + 1) t
    obtain ⟨q, hq1, -, -, hq2⟩ := hp 1 one_pos
    exact ⟨q.1, ⟨q.2, oscillatory_of_longFlights hq2⟩, hq1⟩
  have h2 := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).dimH_image_le S.oscillatorySet
  rwa [h1, Real.dimH_univ] at h2

end System

/-- **For every eccentricity `0 < e < 1`** and at every date the parabolic launch speed is a limit
of speeds of oscillatory launches, and the set of oscillatory launches has Hausdorff dimension at
least `1`. -/
theorem oscillatory_launches {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∃ (E : ℝ → ℝ) (K : Kepler e E), 1 ≤ dimH K.system.oscillatorySet ∧
      ∀ t, ∃ w > 0, ∀ ε > 0, ∃ u, w - ε < u ∧ u < w ∧ (t, u) ∈ K.system.oscillatorySet := by
  obtain ⟨E, K⟩ := exists_kepler h0 h1
  obtain ⟨g, -, -⟩ := K.exists_gates
  refine ⟨E, K, g.one_le_dimH K.symmetric, fun t => ?_⟩
  obtain ⟨p, -, -, hp⟩ := g.exists_speed K.symmetric (fun n => n + 1) t
  refine ⟨p.1.2, p.2, fun ε hε => ?_⟩
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hp ε hε
  refine ⟨q.1.2, hq2, hq3, ?_⟩
  subst hq1
  exact ⟨q.2, System.oscillatory_of_longFlights hq4⟩

end ThreeBody.Sitnikov

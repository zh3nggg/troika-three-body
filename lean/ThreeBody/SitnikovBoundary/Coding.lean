import ThreeBody.SitnikovBoundary.Boundary

/-!
# An arbitrary long gateway flight followed by prescribed symbols

An arbitrary neighbourhood of the common boundary contains an arc whose
first prescribed landing falls in any sufficiently late year. After that
landing one can prescribe any finite string of admissible year increments
and force a parabolic escape after the string.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

variable (g : S.Gates) (H : S.Symmetric)

/-- Closed year strip used in the crossing argument. -/
def strip (g : S.Gates) (k : ℤ) (p : Start) : Prop :=
  p.1.1 ∈ Icc (g.α + 2 * π * k) (g.β + 2 * π * k)

/-- A sufficiently long positive increment of the year index. -/
def allowed (g : S.Gates) (d : ℤ) : Prop :=
  g.threshold + (g.β - g.α) < 2 * π * d

/-- An open time window for a successful flight. For the Kepler gates,
the integer is the uniquely nearest integer number of years. -/
def symbol (g : S.Gates) (d : ℤ) : Set Start :=
  {p | Returns S.Z p ∧ returnTime S.Z p ∈
    Ioo (2 * π * d - (g.β - g.α)) (2 * π * d + (g.β - g.α))}

/-- All symbols in a prescribed prefix. -/
def word (g : S.Gates) (d : ℕ → ℤ) (ℓ : ℕ) : Set Start :=
  {p | ∀ j < ℓ, S.land^[j] p ∈ symbol g (d j)}

/- Landing along a fixed launch-date edge crosses a whole year strip
and cuts out a subarc ending at its first non-returning landing. -/
include H in
lemma enter_strip {γ : ℝ → Start} {a b t : ℝ} (h : EdgeOfReturns S γ a b)
    (ht : ∀ s ∈ Icc a b, (γ s).1.1 = t) {k : ℤ} {T : ℝ}
    (hk : (S.land (γ a)).1.1 < g.α + 2 * π * k)
    (hl : t + max T g.threshold < g.α + 2 * π * k) :
    ∃ c d, Icc c d ⊆ Ico a b ∧
      (∀ s ∈ Icc c d, max T g.threshold < returnTime S.Z (γ s)) ∧
      g.IsArc k (S.land ∘ γ) c d := by
  let A := g.α + 2 * π * k
  let B := g.β + 2 * π * k
  let f : ℝ → ℝ := fun s => (S.land (γ s)).1.1
  have hc : ContinuousOn (S.land ∘ γ) (Ico a b) := fun s hs =>
    (continuousAt_land (h.returns s hs)).comp_continuousWithinAt
      ((h.cont s (Ico_subset_Icc_self hs)).mono Ico_subset_Icc_self)
  have hc' : ContinuousOn f (Ico a b) :=
    (by fun_prop : Continuous fun p : Start => p.1.1).comp_continuousOn hc
  have hdate (s : ℝ) (hs : s ∈ Ico a b) : f s = t + returnTime S.Z (γ s) := by
    rw [show f s = _ from land_date (h.returns s hs), ht s (Ico_subset_Icc_self hs)]
  have he : ∀ᶠ q in 𝓝 (γ b), Returns S.Z q → B - t < returnTime S.Z q :=
    S.launch.eventually_lt_returnTime fun _ hs => pos_of_not_returns h.last hs.1
  have hb : Tendsto γ (𝓝[Ico a b] b) (𝓝 (γ b)) :=
    (h.cont b ⟨h.lt.le, le_rfl⟩).mono Ico_subset_Icc_self
  have : (𝓝[Ico a b] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h.lt.ne]
    exact ⟨h.lt.le, le_rfl⟩
  obtain ⟨x, hx, hx'⟩ := ((hb.eventually he).and self_mem_nhdsWithin).exists
  have hb' : B < f x := by
    rw [hdate x hx']
    linarith [hx (h.returns x hx')]
  have hsub : Icc a x ⊆ Ico a b := fun _ hy => ⟨hy.1, hy.2.trans_lt hx'.2⟩
  have hab : A < B := add_lt_add_left g.lt _
  obtain ⟨c, v, hac, hcv, hvx, hfc, hfv, hf⟩ :=
    exists_crossing (f := f) hx'.1 (hc'.mono hsub) hk hab hb'
  have hcv' : Icc c v ⊆ Ico a b := fun _ hy =>
    ⟨hac.le.trans hy.1, hy.2.trans_lt (hvx.trans hx'.2)⟩
  have hlong (s : ℝ) (hs : s ∈ Icc c v) : max T g.threshold < returnTime S.Z (γ s) := by
    have ha : t + max T g.threshold < A := hl
    have := (hf s hs).1
    rw [hdate s (hcv' hs)] at this
    linarith
  have hv : v ∈ Icc c v := ⟨hcv.le, le_rfl⟩
  have hvn := g.land_escapes H (h.returns v (hcv' hv)) k hfv
    ((le_max_right _ _).trans_lt (hlong v hv))
  obtain ⟨hcr, hsoon⟩ := g.land_returns H
    (h.returns c (hcv' ⟨le_rfl, hcv.le⟩)) k hfc
  let F := Icc c v ∩ (S.land ∘ γ) ⁻¹' {p | Returns S.Z p}ᶜ
  have hF : IsClosed F := (hc.mono hcv').preimage_isClosed_of_isClosed
    isClosed_Icc S.launch.isOpen_returns.isClosed_compl
  have hB : BddBelow F := ⟨c, fun _ hs => hs.1.1⟩
  let d := sInf F
  have hd : d ∈ F := hF.csInf_mem ⟨v, hv, hvn⟩ hB
  have hcd : c < d := lt_of_le_of_ne hd.1.1 fun e =>
    (show ¬ Returns S.Z (S.land (γ d)) from hd.2) (e ▸ hcr)
  have hcd' : Icc c d ⊆ Icc c v := Icc_subset_Icc_right hd.1.2
  refine ⟨c, d, hcd'.trans hcv', fun s hs => hlong s (hcd' hs),
    hcd, hc.mono (hcd'.trans hcv'), ?_, hd.2, fun s hs => hf s (hcd' hs), hsoon⟩
  intro s hs
  by_contra hn
  exact hs.2.not_ge (csInf_le hB ⟨hcd' (Ico_subset_Icc_self hs), hn⟩)

/- The next long return cannot start at either gate. This supplies strict
open windows, avoiding ambiguous symbols at half-integer flight durations. -/
include H in
lemma strict_symbol {x : Start} {k d : ℤ} (ha : allowed g d)
    (hx : Returns S.Z x) (hxl : g.threshold < returnTime S.Z x) (hxp : S.land x = p)
    (hp : Returns S.Z p) (hps : strip g k p) (hqs : strip g (k+d) (S.land p)) :
    p ∈ symbol g d ∧ g.threshold < returnTime S.Z p := by
  obtain ⟨hlo, hhi⟩ := hps
  obtain ⟨hlo', hhi'⟩ := hqs
  rw [land_date hp, Int.cast_add] at hlo' hhi'
  unfold allowed at ha
  have hlong : g.threshold < returnTime S.Z p := by linarith
  have h1 : g.α + 2 * π * k < p.1.1 := hlo.lt_of_ne fun e => by
    have h := (g.land_returns H hx k (by rw [hxp, e])).2
    rw [hxp] at h
    exact hlong.not_ge h
  have h2 : p.1.1 < g.β + 2 * π * k := hhi.lt_of_ne fun e => by
    have h := g.land_escapes H hx k (by rw [hxp, e]) hxl
    rw [hxp] at h
    exact h hp
  exact ⟨⟨hp, by constructor <;> linarith⟩, hlong⟩

/- A finite word is realised with parabolic escape precisely at its end. -/
include H in
lemma arc_word {γ : ℝ → Start} {a b : ℝ} {k : ℤ} (h : g.IsArc k γ a b)
    (d : ℕ → ℤ) (hd : ∀ i, allowed g (d i)) (ℓ : ℕ) :
    ∃ s ∈ Icc a b, γ s ∈ parabolicAt S ℓ ∧
      ∀ x : Start, Returns S.Z x → g.threshold < returnTime S.Z x → S.land x = γ s →
        γ s ∈ word g d ℓ := by
  induction ℓ generalizing γ a b k d with
  | zero =>
    exact ⟨b, ⟨h.lt.le, le_rfl⟩, end_of_edge ⟨h.lt, h.cont, h.returns, h.last⟩,
      fun _ _ _ _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ ℓ ih =>
    have hstep : g.threshold + (g.β - g.α) < 2 * π * ((k + d 0 : ℤ) - (k : ℝ)) := by
      rw [Int.cast_add, add_sub_cancel_left]
      exact hd 0
    obtain ⟨c, v, hc, _, hv, hr, h'⟩ := h.step g H (k' := k + d 0) hstep
    obtain ⟨s, hs, hpar, htail⟩ := ih h' (fun i => d (i+1)) (fun i => hd (i+1))
    have hsr := hr s hs
    have hs' : s ∈ Icc a b := ⟨hc.le.trans hs.1, hs.2.trans hv.le⟩
    refine ⟨s, hs', parabolicAt_add_iff.mpr ⟨through_succ_iff.mpr ⟨through_zero _, hsr⟩,
      hpar⟩, ?_⟩
    intro x hx hxl hxp
    obtain ⟨hsym, hl⟩ := strict_symbol g H (hd 0) hx hxl hxp hsr (h.year s hs') (h'.year s hs)
    intro j hj
    cases j with
    | zero => exact hsym
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact htail _ hsr hl rfl j (Nat.lt_of_succ_lt_succ hj)

/- The extra closed set in the nested-arc argument keeps the point on
the common boundary even for a bounded, eventually periodic code. -/
include H in
lemma arc_schedule {γ : ℝ → Start} {a b : ℝ} (k : ℕ → ℤ)
    (hk : ∀ i, g.threshold + (g.β - g.α) < 2 * π * ((k (i+1) : ℝ) - k i))
    (h : g.IsArc (k 0) γ a b) :
    ∃ s ∈ Icc a b, γ s ∈ closure S.oscillatory ∧
      ∀ i, Returns S.Z (S.land^[i] (γ s)) ∧ strip g (k i) (S.land^[i] (γ s)) := by
  let Arc (i : ℕ) := {I : ℝ × ℝ // g.IsArc (k i) (S.land^[i] ∘ γ) I.1 I.2}
  have next (i : ℕ) (I : Arc i) : ∃ J : Arc (i+1), I.1.1 < J.1.1 ∧ J.1.2 < I.1.2 := by
    obtain ⟨c, d, hc, _, hd, _, hcd⟩ := I.2.step g H (k' := k (i+1)) (hk i)
    refine ⟨⟨(c,d), ?_⟩, hc, hd⟩
    simp only [Function.iterate_succ', Function.comp_assoc]
    exact hcd
  choose step hstep using next
  let I : (i : ℕ) → Arc i := fun i => Nat.rec ⟨(a,b), h⟩ step i
  let K (i : ℕ) := Icc (I i).1.1 (I i).1.2
  have hi (i : ℕ) : K (i+1) ⊆ Ico (I i).1.1 (I i).1.2 := fun _ hs =>
    ⟨(hstep i (I i)).1.le.trans hs.1, hs.2.trans_lt (hstep i (I i)).2⟩
  have hK : Antitone K := antitone_nat_of_succ_le fun i => (hi i).trans Ico_subset_Icc_self
  have hret (i : ℕ) (s : ℝ) (hs : s ∈ K (i+1)) :
      Returns S.Z (S.land^[i] (γ s)) := (I i).2.returns s (hi i hs)
  let G := Icc a b ∩ γ ⁻¹' closure S.oscillatory
  have hGc : IsClosed G := h.cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  have hGn (i : ℕ) : (K i ∩ G).Nonempty := by
    let s := (I i).1.2
    have hs : s ∈ K i := ⟨(I i).2.lt.le, le_rfl⟩
    have hpar : γ s ∈ parabolicAt S i := by
      refine mem_parabolicAt_iff.mpr ⟨fun j hj => hret j s (hK hj hs), ?_⟩
      exact end_of_edge ⟨(I i).2.lt, (I i).2.cont, (I i).2.returns, (I i).2.last⟩
    exact ⟨s, hs, hK (Nat.zero_le i) hs, parabolicAt_subset_closure_oscillatory g H hpar⟩
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => K i ∩ G) (fun i => inter_subset_inter (hK i.le_succ) (Subset.refl _))
    hGn (isCompact_Icc.inter_right hGc) (fun _ => isClosed_Icc.inter hGc)
  rw [mem_iInter] at hs
  exact ⟨s, (hs 0).2.1, (hs 0).2.2, fun i => ⟨hret i s (hs (i+1)).1,
    (I i).2.year s (hs i).1⟩⟩

/-- Year increments recursively determine a landing calendar. -/
def calendar (k : ℤ) (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => k
  | i+1 => calendar k d i + d i

include H in
lemma arc_infinite_word {γ : ℝ → Start} {a b : ℝ} {k : ℤ} (h : g.IsArc k γ a b)
    (d : ℕ → ℤ) (hd : ∀ i, allowed g (d i)) :
    ∃ s ∈ Icc a b, γ s ∈ closure S.oscillatory ∧
      (∀ i, strip g (calendar k d i) (S.land^[i] (γ s))) ∧
      ∀ x : Start, Returns S.Z x → g.threshold < returnTime S.Z x → S.land x = γ s →
        ∀ i, S.land^[i] (γ s) ∈ symbol g (d i) := by
  have hcal (i : ℕ) :
      g.threshold + (g.β - g.α) < 2 * π * ((calendar k d (i+1) : ℝ) - calendar k d i) := by
    rw [calendar, Int.cast_add, add_sub_cancel_left]
    exact hd i
  obtain ⟨s, hs, hc, hr⟩ := arc_schedule g H (calendar k d) hcal h
  refine ⟨s, hs, hc, fun i => (hr i).2, ?_⟩
  intro x hx hxl hxp
  have hsym (i : ℕ) : S.land^[i] (γ s) ∈ symbol g (d i) ∧
      g.threshold < returnTime S.Z (S.land^[i] (γ s)) := by
    have hyn := (hr (i+1)).2
    rw [Function.iterate_succ_apply', calendar] at hyn
    induction i with
    | zero => exact strict_symbol g H (hd 0) hx hxl hxp (hr 0).1 (hr 0).2 hyn
    | succ i ih =>
      have hprev := (hr (i+1)).2
      rw [Function.iterate_succ_apply', calendar] at hprev
      exact strict_symbol g H (hd (i+1)) (hr i).1 (ih hprev).2
        (Function.iterate_succ_apply' S.land i (γ s)).symm (hr (i+1)).1 (hr (i+1)).2 hyn
  exact fun i => (hsym i).1

/-- The entry arc lifts back into the requested neighbourhood. -/
def accessible (g : S.Gates) (U : Set Start) (n : ℕ) (T : ℝ) (k : ℤ) : Prop :=
  ∃ γ a b, g.IsArc k γ a b ∧ ∀ s ∈ Icc a b,
    ∃ q ∈ U, q ∈ through S (n+1) ∧ max T g.threshold < returnTime S.Z (S.land^[n] q) ∧
      S.land^[n+1] q = γ s

include H in
lemma accessible_from_parabolic (hp : p ∈ parabolicAt S n) {U : Set Start} (hu : U ∈ 𝓝 p)
    (T : ℝ) : ∀ᶠ k : ℤ in atTop, accessible g U n T k := by
  obtain ⟨hn, he⟩ := mem_parabolicAt_iff.mp hp
  have hv := H.image_iterate_mem_nhds hn (inter_mem hu ((isOpen_through S n).mem_nhds hn))
  obtain ⟨γ, a, b, hedge, _, hU⟩ := edge_in_nhds he hv
  obtain ⟨K, hK⟩ := exists_int_gt
    ((max (S.land (γ a)).1.1 ((S.land^[n] p).1.1 + max T g.threshold) - g.α) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hK
  filter_upwards [eventually_ge_atTop K] with k hk
  have hle : (K : ℝ) ≤ k := by exact_mod_cast hk
  have hmax : max (S.land (γ a)).1.1 ((S.land^[n] p).1.1 + max T g.threshold) <
      g.α + 2 * π * k := by nlinarith [pi_pos]
  obtain ⟨c, v, hs, hl, hcv⟩ := enter_strip g H hedge (fun s h => (hU s h).2)
    ((le_max_left _ _).trans_lt hmax) ((le_max_right _ _).trans_lt hmax)
  refine ⟨S.land ∘ γ, c, v, hcv, ?_⟩
  intro s h
  have hs' := hs h
  obtain ⟨q, hq, eq⟩ := (hU s (Ico_subset_Icc_self hs')).1
  refine ⟨q, hq.1, through_succ_iff.mpr ⟨hq.2, ?_⟩, ?_, ?_⟩
  · rw [eq]
    exact hedge.returns s hs'
  · rw [eq]
    exact hl s h
  · rw [Function.iterate_succ_apply', eq]
    rfl

/- Every neighbourhood meeting the boundary admits all sufficiently late
entry counts. For each such count and any minimum duration of the entry
flight, it admits every sufficiently late entry year. -/
include H in
theorem accessible_all_late (hp : p ∈ closure S.oscillatory) {U : Set Start} (hu : U ∈ 𝓝 p) :
    ∀ᶠ n in atTop, ∀ T, ∀ᶠ k : ℤ in atTop, accessible g U n T k := by
  obtain ⟨V, hV, ho, hpV⟩ := mem_nhds_iff.mp hu
  filter_upwards [all_late_counts g H hp (ho.mem_nhds hpV)] with n hn
  obtain ⟨q, hq, hpar⟩ := hn.1
  exact accessible_from_parabolic g H hpar (mem_of_superset (ho.mem_nhds hq) hV)

/- Realization with a prescribed exact escape count at the end of the word. -/
include H in
theorem finite_realization {U : Set Start} {T : ℝ} {k : ℤ} (ha : accessible g U n T k)
    (d : ℕ → ℤ) (hd : ∀ i, allowed g (d i)) (ℓ : ℕ) :
    ∃ q ∈ U, q ∈ parabolicAt S (n+1+ℓ) ∧
      T < returnTime S.Z (S.land^[n] q) ∧ strip g k (S.land^[n+1] q) ∧
      S.land^[n+1] q ∈ word g d ℓ := by
  obtain ⟨γ, a, b, h, hU⟩ := ha
  obtain ⟨s, hs, hpar, hw⟩ := arc_word g H h d hd ℓ
  obtain ⟨q, hq, hr, hl, he⟩ := hU s hs
  have he' : S.land (S.land^[n] q) = γ s := (Function.iterate_succ_apply' _ _ _).symm.trans he
  refine ⟨q, hq, ?_, (le_max_left _ _).trans_lt hl, he.symm ▸ h.year s hs, ?_⟩
  · rw [add_comm, parabolicAt_add_iff, he]
    exact ⟨hr, hpar⟩
  · rw [he]
    exact hw _ (through_succ_iff.mp hr).2 ((le_max_right _ _).trans_lt hl) he'

/- Infinite symbolic realization on the boundary, with no restriction
that the tail itself be unbounded. -/
include H in
theorem infinite_realization {U : Set Start} {T : ℝ} {k : ℤ} (ha : accessible g U n T k)
    (d : ℕ → ℤ) (hd : ∀ i, allowed g (d i)) :
    ∃ q ∈ U, q ∈ closure S.oscillatory ∧
      (∀ j, Returns S.Z (S.land^[j] q)) ∧ T < returnTime S.Z (S.land^[n] q) ∧
      ∀ i, strip g (calendar k d i) (S.land^[n+1+i] q) ∧
        S.land^[n+1+i] q ∈ symbol g (d i) := by
  obtain ⟨γ, a, b, h, hU⟩ := ha
  obtain ⟨s, hs, hc, hst, hw⟩ := arc_infinite_word g H h d hd
  obtain ⟨q, hq, hr, hl, he⟩ := hU s hs
  have he' : S.land (S.land^[n] q) = γ s := (Function.iterate_succ_apply' _ _ _).symm.trans he
  have hf := hw _ (through_succ_iff.mp hr).2 ((le_max_right _ _).trans_lt hl) he'
  have heq (i : ℕ) : S.land^[n+1+i] q = S.land^[i] (γ s) := by
    rw [add_comm, Function.iterate_add_apply, he]
  refine ⟨q, hq, ?_, ?_, (le_max_left _ _).trans_lt hl, fun i => ?_⟩
  · refine lift_closure H hr (A := S.oscillatory) ?_
      fun _ h' ho => oscillatory_of_tail h' ho
    rwa [he]
  · intro j
    by_cases hj : j < n+1
    · exact hr j hj
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
      rw [heq]
      exact (hf i).1
  · rw [heq]
    exact ⟨hst i, hf i⟩

lemma exists_allowed (R : ℝ) :
    ∃ d : ℤ, allowed g d ∧ R < 2 * π * d - (g.β - g.α) := by
  obtain ⟨d, hd⟩ := exists_int_gt ((max R g.threshold + (g.β - g.α)) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hd
  exact ⟨d, by unfold allowed; linarith [le_max_right R g.threshold],
    by linarith [le_max_left R g.threshold]⟩

/-- Bounded orbits with infinitely many crossings. -/
def boundedLaunches (S : System) : Set Start :=
  {p | (∀ n, Returns S.Z (S.land^[n] p)) ∧ ∃ R, ∀ t ≥ 0, |S.Z p t| ≤ R}

lemma bounded_of_flight_bound (hr : ∀ n, Returns S.Z (S.land^[n] p)) {C : ℝ}
    (ht : ∀ᶠ n in atTop, returnTime S.Z (S.land^[n] p) ≤ C) :
    p ∈ boundedLaunches S := by
  have hno : p ∉ S.oscillatory := by
    intro ho
    obtain ⟨_, h1, h2⟩ := ((ho.2 (C+1)).and_eventually ht).exists
    linarith
  have hlate (T : ℝ) : ∃ t, T ≤ t ∧ S.Z p t = 0 := by
    obtain ⟨n, hn⟩ := ((tendsto_iterate_date hr).eventually (eventually_ge_atTop T)).exists
    exact ⟨_, hn, by simpa [Z_zero] using Z_after_iterate (n := n) (fun i _ => hr i) 0⟩
  have hlim : ¬ (∀ R T, ∃ t, T ≤ t ∧ R < |S.Z p t|) :=
    fun hu => hno (mem_oscillatory_iff.mpr ⟨hu, hlate⟩)
  push Not at hlim
  obtain ⟨R, T, h⟩ := hlim
  have hc : Continuous fun t => |S.Z p t| := (show Continuous (S.Z p) from
    continuous_iff_continuousAt.mpr fun t => ((S.motion p).dz t).continuousAt).abs
  obtain ⟨M, hM⟩ := ((show IsCompact (Icc 0 T) from isCompact_Icc).image hc).bddAbove
  refine ⟨hr, max R M, fun t ht => ?_⟩
  rcases le_total T t with hl | hl
  · exact (h t hl).trans (le_max_left _ _)
  · exact (hM ⟨t, ⟨ht, hl⟩, rfl⟩).trans (le_max_right _ _)

/- Even bounded, infinitely returning points are dense in the common
boundary, independently of any KAM or transversality hypothesis. -/
include g H in
theorem dense_bounded_on_boundary :
    closure S.oscillatory ⊆ closure (closure S.oscillatory ∩ boundedLaunches S) := by
  intro p hp
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨n, hn⟩ := (accessible_all_late g H hp hu).exists
  obtain ⟨k, hk⟩ := (hn 0).exists
  obtain ⟨d, hd, _⟩ := exists_allowed g 0
  obtain ⟨q, hq, hc, hr, _, h⟩ := infinite_realization g H hk (fun _ => d) (fun _ => hd)
  refine ⟨q, hq, hc, bounded_of_flight_bound hr (C := 2 * π * d + (g.β - g.α)) ?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (h i).2.2.2.le

end ThreeBody.Sitnikov.EscapeStrata

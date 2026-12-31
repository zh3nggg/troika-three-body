import ThreeBody.SitnikovConstraintPlane
import ThreeBody.SitnikovDimension

/-!
# Exact return counts in the time and positive launch speed section

The total map `land` is the identity off its physical domain. Every stratum
therefore includes a guard requiring the indicated number of actual crossings.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

/-- At least `n` successful returns. -/
def through (S : System) (n : ℕ) : Set Start :=
  {p | ∀ i < n, Returns S.Z (S.land^[i] p)}

/-- Escape after exactly `n` successful returns. -/
def escapeAt (S : System) (n : ℕ) : Set Start :=
  {p | p ∈ through S n ∧ ¬ Returns S.Z (S.land^[n] p)}

/-- Positive terminal speed after exactly `n` successful returns. -/
def hyperbolicAt (S : System) (n : ℕ) : Set Start :=
  {p | p ∈ through S n ∧ S.land^[n] p ∈ S.hyperbolic}

/-- Zero terminal speed after exactly `n` successful returns. -/
def parabolicAt (S : System) (n : ℕ) : Set Start :=
  escapeAt S n \ hyperbolicAt S n

/-- All parabolic escapes. -/
def parabolicEscapes (S : System) : Set Start := ⋃ n, parabolicAt S n

lemma through_zero (p : Start) : p ∈ through S 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

lemma through_mono (h : m ≤ n) : through S n ⊆ through S m :=
  fun _ hp i hi => hp i (hi.trans_le h)

lemma through_succ_iff :
    p ∈ through S (n+1) ↔ p ∈ through S n ∧ Returns S.Z (S.land^[n] p) := by
  constructor
  · intro h
    exact ⟨through_mono n.le_succ h, h n n.lt_succ_self⟩
  · rintro ⟨h, r⟩ i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
    · exact r
    · exact h i lt

lemma through_add_iff :
    p ∈ through S (m+n) ↔ p ∈ through S n ∧ S.land^[n] p ∈ through S m := by
  constructor
  · intro h
    refine ⟨through_mono (by omega) h, fun i hi => ?_⟩
    rw [← Function.iterate_add_apply]
    exact h _ (by omega)
  · rintro ⟨hn, hm⟩ i hi
    by_cases h : i < n
    · exact hn i h
    · have r := hm (i-n) (by omega)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : n ≤ i)] at r

lemma escapeAt_add_iff :
    p ∈ escapeAt S (m+n) ↔ p ∈ through S n ∧ S.land^[n] p ∈ escapeAt S m := by
  change p ∈ through S (m+n) ∧ ¬ Returns S.Z (S.land^[m+n] p) ↔ _
  rw [through_add_iff, Function.iterate_add_apply, and_assoc]
  rfl

lemma hyperbolicAt_add_iff :
    p ∈ hyperbolicAt S (m+n) ↔ p ∈ through S n ∧ S.land^[n] p ∈ hyperbolicAt S m := by
  change p ∈ through S (m+n) ∧ S.land^[m+n] p ∈ S.hyperbolic ↔ _
  rw [through_add_iff, Function.iterate_add_apply, and_assoc]
  rfl

lemma parabolicAt_add_iff :
    p ∈ parabolicAt S (m+n) ↔ p ∈ through S n ∧ S.land^[n] p ∈ parabolicAt S m := by
  simp only [parabolicAt, Set.mem_sdiff, escapeAt_add_iff, hyperbolicAt_add_iff]
  tauto

lemma isOpen_through (S : System) (n : ℕ) : IsOpen (through S n) := by
  induction n with
  | zero =>
    exact isOpen_iff_mem_nhds.mpr fun _ _ => Eventually.of_forall (through_zero (S := S))
  | succ n ih =>
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    obtain ⟨hn, hr⟩ := through_succ_iff.mp hp
    filter_upwards [ih.mem_nhds hn,
      (continuousAt_iterate_land hn).eventually (S.launch.isOpen_returns.mem_nhds hr)]
      with q hq hq' using through_succ_iff.mpr ⟨hq, hq'⟩

lemma isOpen_hyperbolicAt (S : System) (n : ℕ) : IsOpen (hyperbolicAt S n) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  filter_upwards [(isOpen_through S n).mem_nhds hp.1,
    (continuousAt_iterate_land hp.1).eventually (isOpen_hyperbolic.mem_nhds hp.2)]
    with q hq hq' using ⟨hq, hq'⟩

lemma hyperbolicAt_subset : hyperbolicAt S n ⊆ escapeAt S n := fun _ h => ⟨h.1, h.2.1⟩

lemma escapeAt_unique (hp : p ∈ escapeAt S n) (hq : p ∈ escapeAt S m) : n = m :=
  le_antisymm (le_of_not_gt fun h => hq.2 (hp.1 _ h))
    (le_of_not_gt fun h => hp.2 (hq.1 _ h))

lemma escaping_iff : p ∈ S.escaping ↔ ∃ n, p ∈ escapeAt S n := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk, e⟩ := exists_last hn
    rw [e] at hn
    exact ⟨k, hk, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.2⟩

lemma escapingHyperbolic_iff :
    p ∈ S.escapingHyperbolic ↔ ∃ n, p ∈ hyperbolicAt S n := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk, e⟩ := exists_last hn.1
    rw [e] at hn
    exact ⟨k, hk, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.2⟩

lemma parabolicEscapes_eq (S : System) :
    parabolicEscapes S = S.escaping \ S.escapingHyperbolic := by
  ext p
  rw [parabolicEscapes, mem_iUnion, Set.mem_sdiff, escaping_iff, escapingHyperbolic_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨⟨n, hn.1⟩, ?_⟩
    rintro ⟨k, hk⟩
    exact hn.2 ((escapeAt_unique hn.1 (hyperbolicAt_subset hk)).symm ▸ hk)
  · rintro ⟨⟨n, hn⟩, h⟩
    exact ⟨n, hn, fun hh => h ⟨n, hh⟩⟩

/-- The guarded branch reflects closure at each launch in its domain. -/
lemma lift_closure (H : S.Symmetric) {A B : Set Start}
    (hn : p ∈ through S n) (ha : S.land^[n] p ∈ closure A)
    (hb : ∀ q ∈ through S n, S.land^[n] q ∈ A → q ∈ B) :
    p ∈ closure B := by
  rw [mem_closure_iff_nhds] at ha ⊢
  intro U hU
  obtain ⟨_, ⟨q, ⟨hq, hr⟩, rfl⟩, hq'⟩ :=
    ha _ (H.image_iterate_mem_nhds hn (inter_mem hU ((isOpen_through S n).mem_nhds hn)))
  exact ⟨q, hq, hb q hr hq'⟩

lemma escapeAt_subset_closure_hyperbolicAt (H : S.Symmetric) :
    escapeAt S n ⊆ closure (hyperbolicAt S n) := by
  intro p hp
  refine lift_closure H hp.1 (A := S.hyperbolic) ?_ fun _ hr hq => ⟨hr, hq⟩
  rw [mem_closure_iff_nhds]
  exact fun _ hU => exists_hyperbolic hp.2 hU

lemma mem_parabolicAt_zero :
    p ∈ parabolicAt S 0 ↔ ¬ Returns S.Z p ∧ p ∉ S.hyperbolic := by
  constructor
  · intro h
    exact ⟨h.1.2, fun hh => h.2 ⟨through_zero p, hh⟩⟩
  · rintro ⟨hn, hh⟩
    exact ⟨⟨through_zero p, hn⟩, fun h => hh h.2⟩

lemma mem_parabolicAt_iff :
    p ∈ parabolicAt S n ↔ p ∈ through S n ∧ S.land^[n] p ∈ parabolicAt S 0 := by
  simpa only [zero_add] using (parabolicAt_add_iff (S := S) (m := 0) (n := n) (p := p))

lemma slower_returns (hp : p ∈ parabolicAt S 0) (ht : q.1.1 = p.1.1)
    (hv : q.1.2 < p.1.2) : Returns S.Z q := by
  by_contra h
  exact (mem_parabolicAt_zero.mp hp).2 (exists_escape_speed ht hv h)

lemma parabolic_not_hyperbolic (h : Parabolic (fun s => S.c (p.1.1 + s)) (S.Z p) (S.W p)) :
    p ∉ S.hyperbolic := by
  rintro ⟨_, ε, hε, hv⟩
  obtain ⟨t, hlt, h0⟩ := ((h.v_lim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  exact (hv t h0).not_gt hlt

lemma exists_parabolicAt_zero (S : System) (t : ℝ) :
    ∃ p ∈ parabolicAt S 0, p.1.1 = t := by
  obtain ⟨p, rfl, hr, _, h⟩ := exists_critical (S := S) t
  exact ⟨p, mem_parabolicAt_zero.mpr ⟨hr, parabolic_not_hyperbolic h⟩, rfl⟩

lemma parabolic_of_mem (hp : p ∈ parabolicAt S 0) :
    Parabolic (fun s => S.c (p.1.1 + s)) (S.Z p) (S.W p) := by
  obtain ⟨q, ht, hr, hs, h⟩ := exists_critical (S := S) p.1.1
  have he : q.1.2 = p.1.2 :=
    le_antisymm (le_of_not_gt fun h => (mem_parabolicAt_zero.mp hp).1 (hs p rfl h))
      (le_of_not_gt fun h => hr (slower_returns hp ht h))
  have : q = p := Subtype.ext (Prod.ext ht he)
  rwa [this] at h

/-- Approach every direct parabolic escape within a fixed launch date. -/
lemma edge_in_nhds (hp : p ∈ parabolicAt S 0) {U : Set Start} (hu : U ∈ 𝓝 p) :
    ∃ γ a b, EdgeOfReturns S γ a b ∧ γ b = p ∧
      ∀ t ∈ Icc a b, γ t ∈ U ∧ (γ t).1.1 = p.1.1 := by
  have hv := p.2
  let γ : ℝ → Start := fun s => start p.1.1 (max s (p.1.2 / 2)) (lt_max_of_lt_right (by linarith))
  have hend : γ p.1.2 = p := Subtype.ext (Prod.ext rfl (max_eq_left (by linarith)))
  have hc : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hn : γ ⁻¹' U ∈ 𝓝 p.1.2 :=
    (hc.tendsto p.1.2) (by rwa [hend])
  obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds hn (exists_lt _)
  obtain ⟨a', ha', ha''⟩ := exists_between ha
  refine ⟨γ, a', p.1.2, ⟨ha'', hc.continuousOn, fun t ht => ?_, ?_⟩, hend,
    fun t ht => ⟨hsub ⟨ha'.trans_le ht.1, ht.2⟩, rfl⟩⟩
  · exact slower_returns hp rfl (max_lt ht.2 (by linarith))
  · rw [hend]
    exact (mem_parabolicAt_zero.mp hp).1

lemma end_of_edge {γ : ℝ → Start} {a b : ℝ} (h : EdgeOfReturns S γ a b) :
    γ b ∈ parabolicAt S 0 := by
  refine mem_parabolicAt_zero.mpr ⟨h.last, fun hh => ?_⟩
  have hc := (h.cont b ⟨h.lt.le, le_rfl⟩).mono Ico_subset_Icc_self
  have hb : b ∈ closure (Ico a b) := by
    rw [closure_Ico h.lt.ne]
    exact ⟨h.lt.le, le_rfl⟩
  obtain ⟨_, hq, t, ht, rfl⟩ := mem_closure_iff_nhds.mp
    (hc.mem_closure_image hb) _ (isOpen_hyperbolic.mem_nhds hh)
  exact hq.1 (h.returns t ht)

lemma oscillatory_of_tail (hn : p ∈ through S n) (ho : S.land^[n] p ∈ S.oscillatory) :
    p ∈ S.oscillatory := by
  refine ⟨fun i => ?_, fun T => frequently_atTop.mpr fun k => ?_⟩
  · have h : p ∈ through S (i+1+n) := through_add_iff.mpr ⟨hn, fun j _ => ho.1 j⟩
    exact h i (by omega)
  · obtain ⟨i, hi, ht⟩ := frequently_atTop.mp (ho.2 T) k
    exact ⟨i+n, by omega, by rw [Function.iterate_add_apply]; exact ht⟩

variable (g : S.Gates) (H : S.Symmetric)

include g H in
lemma parabolicAt_subset_closure_oscillatory :
    parabolicAt S n ⊆ closure S.oscillatory := by
  intro p hp
  obtain ⟨hn, h⟩ := mem_parabolicAt_iff.mp hp
  refine lift_closure H hn (A := S.oscillatory) ?_ fun _ hr hq => oscillatory_of_tail hr hq
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨γ, a, b, he, _, hU⟩ := edge_in_nhds h hu
  obtain ⟨t, ht, hq⟩ := g.exists_longFlights H he (fun n => n+1)
  exact ⟨γ t, (hU t (Ioo_subset_Icc_self ht)).1,
    mem_oscillatory_iff.mpr (oscillatory_of_longFlights hq)⟩

include g H in
lemma parabolicAt_subset_closure_succ :
    parabolicAt S n ⊆ closure (parabolicAt S (n+1)) := by
  intro p hp
  obtain ⟨hn, h⟩ := mem_parabolicAt_iff.mp hp
  rw [add_comm]
  refine lift_closure H hn (A := parabolicAt S 1) ?_
    fun _ hr hq => parabolicAt_add_iff.mpr ⟨hr, hq⟩
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨γ, a, b, he, _, hU⟩ := edge_in_nhds h hu
  obtain ⟨a', b', ha, hab, hb, hr, h'⟩ := g.edge_step H he 0
  exact ⟨γ b', (hU b' ⟨(ha.trans_le hab).le, hb.le⟩).1,
    mem_parabolicAt_iff.mpr ⟨through_succ_iff.mpr
      ⟨through_zero _, (hr b' ⟨hab, le_rfl⟩).1⟩, end_of_edge h'⟩⟩

include g H in
theorem parabolicAt_subset_closure_later (h : m ≤ n) :
    parabolicAt S m ⊆ closure (parabolicAt S n) := by
  induction n, h using Nat.le_induction with
  | base => exact subset_closure
  | succ n _ ih =>
    exact ih.trans (closure_minimal (parabolicAt_subset_closure_succ g H) isClosed_closure)

end ThreeBody.Sitnikov.EscapeStrata

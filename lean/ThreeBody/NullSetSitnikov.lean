import ThreeBody.NullSetRandom
import ThreeBody.SitnikovConstraintOpen
import ThreeBody.SitnikovDimension

/-!
# The Sitnikov return map with an extra delay of the long flights

`crit t` is the parabolic launch speed at the date `t`.  By time reversal a landing `(t, w)` has
`w < crit (-t)`; its depth is `crit (-t)² / 2 - w² / 2`.  The delayed return map adds `θ(depth)`
to the date of the landing and keeps the depth.  We construct smooth `θ` for which almost no
launch is oscillatory, although at every date there are oscillatory launches.
-/

open Set Filter Topology Real MeasureTheory

namespace ThreeBody.Sitnikov

namespace System

variable (S : System)

/-- The parabolic launch speed at the date `t`. -/
noncomputable def crit (t : ℝ) : ℝ := (S.exists_critical t).choose.1.2

variable {S}

lemma crit_pos (t : ℝ) : 0 < S.crit t := (S.exists_critical t).choose.2

lemma returns_iff (p : Start) : Returns S.Z p ↔ p.1.2 < S.crit p.1.1 := by
  obtain ⟨h1, h2, h3, -⟩ := (S.exists_critical p.1.1).choose_spec
  refine ⟨fun h => ?_, fun h => h3 p rfl h⟩
  by_contra hc
  exact h2 (returns_of_slower h1 (not_lt.mp hc) h).1

lemma continuous_crit : Continuous S.crit := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h0 := crit_pos (S := S) t
    have hb0 : 0 < max a (S.crit t / 2) := lt_max_of_lt_right (by linarith)
    have hb : Returns S.Z (start t _ hb0) := (returns_iff _).mpr (max_lt ha (by
      show S.crit t / 2 < S.crit t; linarith))
    have hc : Continuous fun u : ℝ => start u _ hb0 := Continuous.subtype_mk (by fun_prop) _
    filter_upwards [hc.continuousAt.eventually (S.launch.isOpen_returns.mem_nhds hb)] with u hu
    exact (le_max_left _ _).trans_lt ((returns_iff _).mp hu)
  · have h0 := crit_pos (S := S) t
    have hb0 : 0 < (S.crit t + a) / 2 := by linarith
    have h1 : ¬ Returns S.Z (start t _ h0) := fun h => lt_irrefl _ ((returns_iff _).mp h)
    have h2 : start t _ hb0 ∈ S.hyperbolic :=
      exists_escape_speed (p := start t _ h0) rfl (by
        show S.crit t < (S.crit t + a) / 2; linarith) h1
    have hc : Continuous fun u : ℝ => start u _ hb0 := Continuous.subtype_mk (by fun_prop) _
    filter_upwards [hc.continuousAt.eventually (isOpen_hyperbolic.mem_nhds h2)] with u hu
    have := (returns_iff _).not.mp hu.1
    have h3 : S.crit u ≤ (S.crit t + a) / 2 := not_lt.mp this
    linarith

lemma Symmetric.crit_shift (H : S.Symmetric) (k : ℤ) (t : ℝ) :
    S.crit (t + 2 * π * k) = S.crit t := by
  have key (w : ℝ) (hw : 0 < w) : w < S.crit (t + 2 * π * k) ↔ w < S.crit t := by
    have h := (H.returns_shift (p := start t w hw) (q := start (t + 2 * π * k) w hw) k rfl rfl).1
    rwa [returns_iff, returns_iff] at h
  refine le_antisymm ?_ ?_
  · by_contra hc
    exact lt_irrefl _ ((key _ (crit_pos t)).mp (not_le.mp hc))
  · by_contra hc
    exact lt_irrefl _ ((key _ (crit_pos _)).mpr (not_le.mp hc))

variable (S) in
/-- Depths below this level can be moved along all phases. -/
noncomputable def shelf : ℝ := 1 / √S.M

lemma shelf_pos : 0 < S.shelf := one_div_pos.mpr (sqrt_pos.mpr S.M_pos)

lemma shelf_le (t : ℝ) : S.shelf ≤ S.crit t ^ 2 / 2 := by
  by_contra hc
  exact lt_irrefl _ ((returns_iff (start t _ (crit_pos t))).mp (returns_of_slow (not_le.mp hc)))

variable (S) in
/-- The depth of the flight that ends with the landing `p`. -/
noncomputable def depth (p : Start) : ℝ := S.crit (-p.1.1) ^ 2 / 2 - p.1.2 ^ 2 / 2

lemma continuous_depth : Continuous S.depth := by
  have := continuous_crit (S := S)
  unfold depth; fun_prop

lemma Symmetric.depth_pos (H : S.Symmetric) {p : Start} (h : Returns S.Z p) :
    0 < S.depth (S.land p) := by
  have h1 := (returns_iff _).mp (H.land_rev_land h).1
  have h2 : (S.land p).1.2 < S.crit (-(S.land p).1.1) := h1
  have := (S.land p).2
  unfold depth; nlinarith

open Classical in
variable (S) in
/-- Move a landing by `s` along its phase, keeping its depth. -/
noncomputable def kick (s : ℝ) (p : Start) : Start :=
  ⟨(if S.depth p < S.shelf then p.1.1 + s else p.1.1,
    if S.depth p < S.shelf then √(S.crit (-(p.1.1 + s)) ^ 2 - 2 * S.depth p) else p.1.2), by
      show 0 < ite _ _ _
      split_ifs with h
      · exact sqrt_pos.mpr (by linarith [S.shelf_le (-(p.1.1 + s))])
      · exact p.2⟩

lemma kick_date {s : ℝ} {p : Start} (h : S.depth p < S.shelf) :
    (S.kick s p).1.1 = p.1.1 + s := by simp [kick, h]

lemma kick_speed {s : ℝ} {p : Start} (h : S.depth p < S.shelf) :
    (S.kick s p).1.2 = √(S.crit (-(p.1.1 + s)) ^ 2 - 2 * S.depth p) := by simp [kick, h]

lemma kick_of_ge {s : ℝ} {p : Start} (h : S.shelf ≤ S.depth p) : S.kick s p = p := by
  simp [kick, not_lt.mpr h]

lemma depth_kick (s : ℝ) (p : Start) : S.depth (S.kick s p) = S.depth p := by
  rcases lt_or_ge (S.depth p) S.shelf with h | h
  · have h1 := S.shelf_le (-(p.1.1 + s))
    rw [depth, kick_date h, kick_speed h, sq_sqrt (by linarith)]; ring
  · rw [kick_of_ge h]

/-- A kick by `0` does nothing. -/
lemma Symmetric.kick_zero (_ : S.Symmetric) (p : Start) : S.kick 0 p = p := by
  rcases lt_or_ge (S.depth p) S.shelf with h | h
  · refine Subtype.ext (Prod.ext (by rw [kick_date h, add_zero]) ?_)
    rw [kick_speed h, add_zero, show S.crit (-p.1.1) ^ 2 - 2 * S.depth p = p.1.2 ^ 2 by
      unfold depth; ring, sqrt_sq p.2.le]
  · exact kick_of_ge h

lemma returns_kick {s : ℝ} {p : Start} (h : S.depth p < S.shelf) :
    Returns S.Z (S.kick s p) ↔
      S.crit (-(p.1.1 + s)) ^ 2 - S.crit (p.1.1 + s) ^ 2 < 2 * S.depth p := by
  rw [returns_iff, kick_date h, kick_speed h, sqrt_lt' (crit_pos _)]
  constructor <;> intro h <;> linarith

lemma measurable_kick : Measurable fun q : ℝ × Start => S.kick q.1 q.2 := by
  have h1 := (continuous_crit (S := S)).measurable
  have h2 := (continuous_depth (S := S)).measurable
  have h3 : MeasurableSet {q : ℝ × Start | S.depth q.2 < S.shelf} :=
    measurableSet_lt (h2.comp measurable_snd) measurable_const
  have h4 : Measurable fun q : ℝ × Start => q.2.1.1 := by fun_prop
  have h5 : Measurable fun q : ℝ × Start => q.2.1.2 := by fun_prop
  refine Measurable.subtype_mk (Measurable.prodMk (.ite h3 (h4.add measurable_fst) h4)
    (.ite h3 (Measurable.sqrt ?_) h5))
  exact ((h1.comp (h4.add measurable_fst).neg).pow_const 2).sub
    ((h2.comp measurable_snd).const_mul 2)

lemma measurable_land : Measurable S.land := by
  classical
  have ho := S.launch.isOpen_returns
  refine measurable_of_isOpen fun U hU => ?_
  have h1 : S.land ⁻¹' U = ({p | Returns S.Z p} ∩ S.land ⁻¹' U) ∪
      ({p | Returns S.Z p}ᶜ ∩ U) := by
    ext p
    by_cases h : Returns S.Z p
    · simp [h]
    · simp [h, land_of_not_returns h]
  rw [h1]
  refine MeasurableSet.union ?_ (ho.measurableSet.compl.inter hU.measurableSet)
  have h2 : ContinuousOn S.land {p | Returns S.Z p} := fun p hp =>
    (continuousAt_land hp).continuousWithinAt
  exact (h2.isOpen_inter_preimage ho hU).measurableSet

/-- The Sitnikov return map with its kicks. -/
noncomputable def Symmetric.kicked (H : S.Symmetric) : NullSet.Kicked Start where
  S := S.land
  D := {p | Returns S.Z p}
  δ := S.depth
  K := S.kick
  measS := measurable_land
  measD := S.launch.isOpen_returns.measurableSet
  measδ := continuous_depth.measurable
  measK := measurable_kick
  depth := depth_kick
  pos := fun _ h => H.depth_pos h

variable (S) in
/-- The return map with the extra delay `θ`, a function of the depth of the flight. -/
noncomputable def delayed (θ : ℝ → ℝ) (p : Start) : Start :=
  S.kick (θ (S.depth (S.land p))) (S.land p)

variable (S) in
/-- Launches that come back for ever under the delayed return map, after flights of unbounded
duration. -/
def oscillatoryDelayed (θ : ℝ → ℝ) : Set Start :=
  {p | (∀ n, Returns S.Z ((S.delayed θ)^[n] p)) ∧
    ∀ N : ℝ, ∃ n, N ≤ returnTime S.Z ((S.delayed θ)^[n] p)}

/-- **Long flights are not deep.** -/
lemma Symmetric.exists_long (H : S.Symmetric) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, ∀ p, Returns S.Z p → N ≤ returnTime S.Z p → S.depth (S.land p) < ε := by
  set η := min ε (S.shelf / 2) with hη
  have hs := S.shelf_pos
  have hη0 : 0 < η := lt_min hε (by linarith)
  have hηs : η < S.shelf := (min_le_right _ _).trans_lt (by linarith)
  have hpos (t : ℝ) : 0 < √(S.crit t ^ 2 - 2 * η) :=
    sqrt_pos.mpr (by linarith [S.shelf_le t])
  let γ : ℝ → Start := fun t => start t _ (hpos t)
  have hγ : Continuous γ := Continuous.subtype_mk
    (continuous_id.prodMk (((continuous_crit.pow 2).sub continuous_const).sqrt)) _
  have hret (t : ℝ) : Returns S.Z (γ t) := by
    refine (returns_iff _).mpr ?_
    show √(S.crit t ^ 2 - 2 * η) < S.crit t
    rw [sqrt_lt' (crit_pos t)]; linarith
  have hc : Continuous fun t => returnTime S.Z (γ t) := continuous_iff_continuousAt.mpr
    fun t => (S.launch.continuousAt_returnTime (hret t)).comp hγ.continuousAt
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := 2 * π)).bddAbove_image hc.continuousOn
  refine ⟨N + 1, fun p hp hT => ?_⟩
  by_contra hcon
  have hd : η ≤ S.depth (S.land p) := (min_le_left _ _).trans (not_lt.mp hcon)
  obtain ⟨h1, h2⟩ := H.returns_reverse (q := rev (S.land p)) hp rfl rfl
  set q := rev (S.land p) with hq
  have hq2 : q.1.2 ≤ (γ q.1.1).1.2 := by
    refine le_sqrt_of_sq_le ?_
    have : S.depth (S.land p) = S.crit q.1.1 ^ 2 / 2 - q.1.2 ^ 2 / 2 := rfl
    linarith
  have h3 := (returns_of_slower (p := q) (q := γ q.1.1) rfl hq2 (hret _)).2
  -- shift the date into one year
  set k := ⌊q.1.1 / (2 * π)⌋ with hk
  have hπ : 0 < 2 * π := by positivity
  have h4 : (γ q.1.1).1.1 = (γ (q.1.1 - 2 * π * k)).1.1 + 2 * π * k := by
    show q.1.1 = q.1.1 - 2 * π * k + 2 * π * k; ring
  have h5 : (γ q.1.1).1.2 = (γ (q.1.1 - 2 * π * k)).1.2 := by
    show √(S.crit q.1.1 ^ 2 - 2 * η) = √(S.crit (q.1.1 - 2 * π * k) ^ 2 - 2 * η)
    rw [← H.crit_shift k (q.1.1 - 2 * π * k), sub_add_cancel]
  have h6 := (H.returns_shift k h4 h5).2
  have h7 := Int.floor_le (q.1.1 / (2 * π))
  have h8 := Int.lt_floor_add_one (q.1.1 / (2 * π))
  rw [← hk] at h7 h8
  rw [le_div_iff₀ hπ] at h7
  rw [div_lt_iff₀ hπ] at h8
  have h9 : returnTime S.Z (γ (q.1.1 - 2 * π * k)) ≤ N :=
    hN (mem_image_of_mem _ (show q.1.1 - 2 * π * k ∈ Icc 0 (2 * π) from
      ⟨by linarith, by linarith⟩))
  linarith

lemma Symmetric.oscillatoryDelayed_subset (H : S.Symmetric) (θ : ℝ → ℝ) :
    S.oscillatoryDelayed θ ⊆ H.kicked.osc θ := by
  rintro p ⟨h1, h2⟩
  refine ⟨h1, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := H.exists_long hε
  obtain ⟨n, hn⟩ := h2 N
  refine ⟨n, ?_⟩
  rw [Function.iterate_succ_apply', NullSet.Kicked.depth_T]
  exact hN _ (h1 n) hn

/-- The two parabolic speeds differ on an arc of phases. -/
lemma Gates.crit_lt (g : S.Gates) : S.crit g.β < S.crit g.α := by
  have h1 := (returns_iff _).mp g.comes_back
  have h2 := (returns_iff _).not.mp g.escapes
  exact (not_lt.mp h2).trans_lt h1

lemma Gates.crit_neg_β (g : S.Gates) (H : S.Symmetric) : S.crit (-g.β) = S.crit g.α := by
  rw [← H.crit_shift g.j (-g.β)]; congr 1; rw [g.opposite]; ring

lemma Gates.crit_neg_α (g : S.Gates) (H : S.Symmetric) : S.crit (-g.α) = S.crit g.β := by
  rw [← H.crit_shift g.j (-g.α)]; congr 1; rw [g.opposite]

/-- **At small depth a definite proportion of the phases escapes.** -/
theorem Gates.leaky (g : S.Gates) (H : S.Symmetric) : ∃ q > 0, q ≤ 1 ∧ ∃ e₁ > 0, e₁ ≤ S.shelf ∧
    NullSet.Kicked.Leaky H.kicked (2 * π) q e₁ := by
  have hπ := pi_pos
  set h : ℝ → ℝ := fun t => S.crit (-t) ^ 2 - S.crit t ^ 2 with hh
  have hhc : Continuous h := by
    have := continuous_crit (S := S)
    fun_prop
  have hβ : 0 < h g.β := by
    have h1 := g.crit_lt
    have h2 := crit_pos (S := S) g.β
    simp only [hh, g.crit_neg_β H]; nlinarith
  have hhp (k : ℤ) (t : ℝ) : h (t + 2 * π * k) = h t := by
    have h1 := H.crit_shift (-k) (-t)
    simp only [hh, H.crit_shift k t]
    rw [← h1]; push_cast; ring_nf
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp
    (hhc.continuousAt.eventually (lt_mem_nhds (half_lt_self hβ)))
  set η := min (r / 2) π with hη
  have hη0 : 0 < η := lt_min (by linarith) hπ
  have hηπ : η ≤ π := min_le_right _ _
  have hηr : η < r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨η / (2 * π), by positivity, by rw [div_le_one (by positivity)]; linarith,
    min (h g.β / 4) S.shelf, lt_min (by linarith) S.shelf_pos, min_le_right _ _, ?_⟩
  intro p hp0 hp1
  have hp2 : S.depth p < S.shelf := hp1.trans_le (min_le_right _ _)
  have hp3 : S.depth p < h g.β / 4 := hp1.trans_le (min_le_left _ _)
  -- the escaping phases contain an arc of length `η` in one year
  set k := ⌈(p.1.1 - g.β) / (2 * π)⌉ with hk
  have h2π : 0 < 2 * π := by positivity
  have h7 := Int.le_ceil ((p.1.1 - g.β) / (2 * π))
  have h8 := Int.ceil_lt_add_one ((p.1.1 - g.β) / (2 * π))
  rw [← hk] at h7 h8
  rw [div_le_iff₀ h2π] at h7
  have h8' : (k : ℝ) * (2 * π) < p.1.1 - g.β + 2 * π := by
    have := mul_lt_mul_of_pos_right h8 h2π
    rwa [add_mul, div_mul_cancel₀ _ h2π.ne', one_mul] at this
  set u := g.β + 2 * π * k - p.1.1 with hu
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u < 2 * π := by linarith
  have hesc : ∀ s, |s - u| ≤ η → ¬ Returns S.Z (S.kick s p) := by
    intro s hs
    rw [returns_kick hp2, not_lt]
    have h9 : h g.β / 2 < h (g.β + (s - u)) := hr (by
      rw [Real.dist_eq, add_sub_cancel_left]; linarith)
    have h10 : h (p.1.1 + s) = h (g.β + (s - u)) := by
      rw [← hhp k (g.β + (s - u))]; congr 1; rw [hu]; ring
    have : 2 * S.depth p ≤ h (p.1.1 + s) := by rw [h10]; linarith
    exact this
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a, 0 ≤ a ∧ a + η ≤ 2 * π ∧
      ∀ s ∈ Icc a (a + η), ¬ Returns S.Z (S.kick s p) := by
    rcases le_total u π with h | h
    · exact ⟨u, hu0, by linarith, fun s hs => hesc s (by
        rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])⟩
    · exact ⟨u - η, by linarith, by linarith, fun s hs => hesc s (by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2])⟩
  have hsub : {s ∈ Icc 0 (2 * π) | S.kick s p ∈ {p | Returns S.Z p}} ⊆
      Icc 0 (2 * π) \ Icc a (a + η) := fun s hs => ⟨hs.1, fun hc => ha s hc hs.2⟩
  refine (measure_mono hsub).trans ?_
  rw [measure_sdiff (Icc_subset_Icc ha0 ha1) measurableSet_Icc.nullMeasurableSet (by simp),
    Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_sub _ (by linarith)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

/-! ### The delayed map still has oscillatory launches -/

lemma continuousAt_delayed {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Ioi 0)) (H : S.Symmetric)
    {p : Start} (h : Returns S.Z p) (hd : S.depth (S.land p) < S.shelf) :
    ContinuousAt (S.delayed θ) p := by
  have h1 : ContinuousAt (fun q => S.depth (S.land q)) p :=
    continuous_depth.continuousAt.comp (continuousAt_land h)
  have h2 : ContinuousAt (fun q => θ (S.depth (S.land q))) p :=
    ContinuousAt.comp (g := θ) (hθ.continuousAt (Ioi_mem_nhds (H.depth_pos h))) h1
  have h3 : ContinuousAt (fun q => (S.land q).1.1 + θ (S.depth (S.land q))) p :=
    ((by fun_prop : Continuous fun q : Start => q.1.1).continuousAt.comp
      (continuousAt_land h)).add h2
  have h4 : ContinuousAt (fun q => (((S.land q).1.1 + θ (S.depth (S.land q)),
      √(S.crit (-((S.land q).1.1 + θ (S.depth (S.land q)))) ^ 2
        - 2 * S.depth (S.land q))) : ℝ × ℝ)) p := by
    refine h3.prodMk (ContinuousAt.sqrt ?_)
    exact ((continuous_crit.continuousAt.comp (f := fun q => -((S.land q).1.1
      + θ (S.depth (S.land q)))) h3.neg).pow 2).sub (continuousAt_const.mul h1)
  refine (Topology.IsInducing.subtypeVal (t := {p : ℝ × ℝ | 0 < p.2})).continuousAt_iff.mpr ?_
  refine h4.congr ?_
  filter_upwards [h1.eventually (gt_mem_nhds hd)] with q hq
  exact Prod.ext (kick_date hq).symm (kick_speed hq).symm

lemma Gates.delayed_returns (g : S.Gates) (H : S.Symmetric) {θ : ℝ → ℝ} {p : Start}
    (h : Returns S.Z p) (hd : S.depth (S.land p) < S.shelf) (k : ℤ)
    (hk : (S.delayed θ p).1.1 = g.α + 2 * π * k) : Returns S.Z (S.delayed θ p) := by
  have h1 := H.depth_pos h
  have h2 : (S.land p).1.1 + θ (S.depth (S.land p)) = g.α + 2 * π * k := by
    rw [← hk]; exact (kick_date hd).symm
  refine (returns_kick hd).mpr ?_
  have h3 : S.crit (-(g.α + 2 * π * k)) = S.crit g.β := by
    rw [← g.crit_neg_α H, ← H.crit_shift (-k) (-g.α)]; congr 1; push_cast; ring
  rw [h2, h3, H.crit_shift k]
  nlinarith [g.crit_lt, crit_pos (S := S) g.β]

lemma Gates.delayed_escapes (g : S.Gates) (H : S.Symmetric) {θ : ℝ → ℝ} {p : Start}
    (hd : S.depth (S.land p) < S.shelf)
    (hd' : S.depth (S.land p) < (S.crit g.α ^ 2 - S.crit g.β ^ 2) / 2) (k : ℤ)
    (hk : (S.delayed θ p).1.1 = g.β + 2 * π * k) : ¬ Returns S.Z (S.delayed θ p) := by
  have h2 : (S.land p).1.1 + θ (S.depth (S.land p)) = g.β + 2 * π * k := by
    rw [← hk]; exact (kick_date hd).symm
  refine (returns_kick hd).not.mpr ?_
  have h3 : S.crit (-(g.β + 2 * π * k)) = S.crit g.α := by
    rw [← g.crit_neg_β H, ← H.crit_shift (-k) (-g.β)]; congr 1; push_cast; ring
  rw [h2, h3, H.crit_shift k]
  linarith

/-- The step for arcs under the delayed map. -/
lemma Gates.edge_step_delayed (g : S.Gates) (H : S.Symmetric) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Ioi 0)) {C : ℝ} (hC : ∀ d > 0, |θ d| ≤ C)
    {γ : ℝ → Start} {a b : ℝ} (h : EdgeOfReturns S γ a b) (N : ℝ) :
    ∃ a' b', a < a' ∧ a' ≤ b' ∧ b' < b ∧
      (∀ s ∈ Icc a' b', Returns S.Z (γ s) ∧ N ≤ returnTime S.Z (γ s)) ∧
      EdgeOfReturns S (S.delayed θ ∘ γ) a' b' := by
  have hαβ := g.lt
  have hπ := pi_pos
  have hgap : 0 < (S.crit g.α ^ 2 - S.crit g.β ^ 2) / 2 := by
    nlinarith [g.crit_lt, crit_pos (S := S) g.β]
  obtain ⟨N₀, hN₀⟩ := H.exists_long (lt_min hgap S.shelf_pos)
  have hlong (M : ℝ) : ∀ᶠ s in 𝓝[<] b, M < returnTime S.Z (γ s) := by
    have h1 : ∀ᶠ q in 𝓝 (γ b), Returns S.Z q → M < returnTime S.Z q :=
      S.launch.eventually_lt_returnTime fun s hs => pos_of_not_returns h.last hs.1
    have h2 : Tendsto γ (𝓝[Ico a b] b) (𝓝 (γ b)) :=
      (h.cont b ⟨h.lt.le, le_rfl⟩).mono Ico_subset_Icc_self
    have h3 := (h2.eventually h1).and self_mem_nhdsWithin
    rw [nhdsWithin_Ico_eq_nhdsLT h.lt] at h3
    exact h3.mono fun s hs => hs.1 (h.returns s hs.2)
  obtain ⟨c, hcb, hcs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp
    ((hlong (max N N₀)).and (Ioo_mem_nhdsLT h.lt))
  set c' := (c + b) / 2 with hc'
  have hc'b : c' < b := by have : c < b := hcb; linarith
  have hcc' : c < c' := by have : c < b := hcb; linarith
  have hsubc : Ico c' b ⊆ Ioo a b := fun s hs => (hcs ⟨hcc'.trans_le hs.1, hs.2⟩).2
  have hT : ∀ s ∈ Ico c' b, max N N₀ < returnTime S.Z (γ s) := fun s hs =>
    (hcs ⟨hcc'.trans_le hs.1, hs.2⟩).1
  have hret : ∀ s ∈ Ico c' b, Returns S.Z (γ s) := fun s hs =>
    h.returns s (Ioo_subset_Ico_self (hsubc hs))
  have hdep : ∀ s ∈ Ico c' b, S.depth (S.land (γ s)) <
      min ((S.crit g.α ^ 2 - S.crit g.β ^ 2) / 2) S.shelf := fun s hs =>
    hN₀ _ (hret s hs) ((le_max_right _ _).trans (hT s hs).le)
  have hsh : ∀ s ∈ Ico c' b, S.depth (S.land (γ s)) < S.shelf := fun s hs =>
    (hdep s hs).trans_le (min_le_right _ _)
  have hcont : ∀ s ∈ Ico c' b, ContinuousWithinAt (S.delayed θ ∘ γ) (Icc a b) s := fun s hs =>
    (continuousAt_delayed hθ H (hret s hs) (hsh s hs)).comp_continuousWithinAt
      (h.cont s (Ioo_subset_Icc_self (hsubc hs)))
  obtain ⟨k, hk⟩ := exists_nat_gt (((S.delayed θ (γ c')).1.1 - g.α) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hk
  set A := g.α + 2 * π * (k : ℤ) with hA
  set B := g.β + 2 * π * (k : ℤ) with hB
  have hdate : ∀ᶠ s in 𝓝[<] b, (γ b).1.1 - 1 < (γ s).1.1 := by
    have h2 : Tendsto (fun s => (γ s).1.1) (𝓝[Ico a b] b) (𝓝 (γ b).1.1) :=
      ((by fun_prop : Continuous fun q : Start => q.1.1).tendsto _).comp
        ((h.cont b ⟨h.lt.le, le_rfl⟩).mono Ico_subset_Icc_self)
    rw [nhdsWithin_Ico_eq_nhdsLT h.lt] at h2
    exact h2.eventually (lt_mem_nhds (by linarith))
  obtain ⟨d, ⟨hd1, hd2⟩, hd3⟩ := ((hdate.and (hlong (B - (γ b).1.1 + 1 + C))).and
    (Ioo_mem_nhdsLT hc'b)).exists
  have hdm : d ∈ Ico c' b := ⟨hd3.1.le, hd3.2⟩
  have hdB : B < (S.delayed θ (γ d)).1.1 := by
    have h1 := (abs_le.mp (hC _ (H.depth_pos (hret d hdm)))).1
    have h2 : (S.delayed θ (γ d)).1.1 = (S.land (γ d)).1.1 + θ (S.depth (S.land (γ d))) :=
      kick_date (hsh d hdm)
    rw [h2, land_date (hret d hdm)]; linarith
  have hsubd : Icc c' d ⊆ Ico c' b := fun x hx => ⟨hx.1, hx.2.trans_lt hd3.2⟩
  obtain ⟨s, t, hs, hst, ht, hfs, hft, -⟩ := exists_crossing
    (f := fun s => (S.delayed θ (γ s)).1.1) (A := A) (B := B) hd3.1.le
    (fun x hx => ((by fun_prop : Continuous fun q : Start => q.1.1).continuousAt.comp_continuousWithinAt
      (hcont x (hsubd hx))).mono fun y hy =>
        Ioo_subset_Icc_self (hsubc (hsubd hy)))
    (by rw [hA]; push_cast; linarith) (by rw [hA, hB]; linarith) hdB
  have hsub : Icc s t ⊆ Ico c' b := fun x hx => ⟨hs.le.trans hx.1, hx.2.trans_lt (ht.trans hd3.2)⟩
  have hSc : ContinuousOn (S.delayed θ ∘ γ) (Icc s t) := fun x hx =>
    (hcont x (hsub hx)).mono fun y hy => Ioo_subset_Icc_self (hsubc (hsub hy))
  have hsm := hsub ⟨le_rfl, hst.le⟩
  have htm := hsub ⟨hst.le, le_rfl⟩
  have hs1 := g.delayed_returns H (hret s hsm) (hsh s hsm) k hfs
  have ht1 := g.delayed_escapes H (hsh t htm) ((hdep t htm).trans_le (min_le_left _ _)) k hft
  set U := Icc s t ∩ (S.delayed θ ∘ γ) ⁻¹' {q | Returns S.Z q}ᶜ with hU
  have hUc : IsClosed U :=
    hSc.preimage_isClosed_of_isClosed isClosed_Icc S.launch.isOpen_returns.isClosed_compl
  have hUb : BddBelow U := ⟨s, fun x hx => hx.1.1⟩
  have hu := hUc.csInf_mem ⟨t, ⟨hst.le, le_rfl⟩, ht1⟩ hUb
  set u := sInf U
  have hsu : s < u := lt_of_le_of_ne hu.1.1 fun he => by
    have h1 : ¬ Returns S.Z (S.delayed θ (γ u)) := hu.2
    rw [← he] at h1; exact h1 hs1
  have hsubu : Icc s u ⊆ Icc s t := Icc_subset_Icc_right hu.1.2
  have hac' : a < c' := (hsubc ⟨le_rfl, hc'b⟩).1
  refine ⟨s, u, hac'.trans hs, hsu.le, hu.1.2.trans_lt (ht.trans hd3.2), fun x hx =>
    ⟨hret x (hsub (hsubu hx)), ((le_max_left _ _).trans_lt (hT x (hsub (hsubu hx)))).le⟩,
    hsu, hSc.mono hsubu, fun x hx => ?_, hu.2⟩
  by_contra hc
  exact absurd (csInf_le hUb ⟨⟨hx.1, hx.2.le.trans hu.1.2⟩, hc⟩) (not_le.mpr hx.2)

/-- For every bounded continuous delay there are oscillatory launches at every date. -/
theorem Gates.exists_oscillatoryDelayed (g : S.Gates) (H : S.Symmetric) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Ioi 0)) {C : ℝ} (hC : ∀ d > 0, |θ d| ≤ C) (t : ℝ) :
    ∃ p ∈ S.oscillatoryDelayed θ, p.1.1 = t := by
  have h0 := crit_pos (S := S) t
  let γ : ℝ → Start := fun u => start t (max u (S.crit t / 2)) (lt_max_of_lt_right (by linarith))
  have hγ (u : ℝ) : Returns S.Z (γ u) ↔ max u (S.crit t / 2) < S.crit t := returns_iff _
  have hedge : EdgeOfReturns S γ (S.crit t / 2) (S.crit t) := by
    refine ⟨by linarith, (Continuous.subtype_mk (by fun_prop) _).continuousOn, fun s hs => ?_, ?_⟩
    · exact (hγ s).mpr (max_lt hs.2 (by linarith))
    · rw [hγ, max_eq_left (by linarith)]; exact lt_irrefl _
  obtain ⟨s, -, hs⟩ := nested_arcs (S.delayed θ)
    (fun n => {q | Returns S.Z q ∧ (n : ℝ) ≤ returnTime S.Z q})
    (fun _ γ a b => EdgeOfReturns S γ a b)
    (fun n _ _ _ h => by
      obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := g.edge_step_delayed H hθ hC h n
      exact ⟨a', b', h1, h2, h3, h4, h5⟩) hedge
  refine ⟨γ s, ⟨fun n => (hs n).1, fun N => ?_⟩, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_ge N
  exact ⟨n, hn.trans (hs n).2⟩

/-- **An arbitrarily remote delay makes oscillation improbable.**  For every `e₀ > 0` there is a
delay `θ`, smooth on `(0, ∞)`, bounded by one period and zero on flights of depth at least `e₀`,
such that the oscillatory launches of the delayed Sitnikov map have Lebesgue measure zero, while
there are oscillatory launches at every date. -/
theorem Gates.exists_null_delay (g : S.Gates) (H : S.Symmetric) {e₀ : ℝ} (he₀ : 0 < e₀) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) θ (Ioi 0) ∧ (∀ d, e₀ ≤ d → θ d = 0) ∧
      (∀ d > 0, |θ d| ≤ 2 * π) ∧
      volume (Subtype.val '' S.oscillatoryDelayed θ : Set (ℝ × ℝ)) = 0 ∧
      ∀ t, ∃ p ∈ S.oscillatoryDelayed θ, p.1.1 = t := by
  obtain ⟨q, hq0, hq1, e₁, he₁, -, hleaky⟩ := g.leaky H
  have hemb : MeasurableEmbedding (Subtype.val : Start → ℝ × ℝ) :=
    MeasurableEmbedding.subtypeVal
      (measurableSet_lt measurable_const measurable_snd : MeasurableSet {p : ℝ × ℝ | 0 < p.2})
  set ν : Measure Start := ((volume : Measure (ℝ × ℝ)).toFinite).comap Subtype.val with hν
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, hemb.comap_apply]; exact measure_lt_top _ _⟩
  obtain ⟨θ, h1, h2, h3, h4⟩ := NullSet.Kicked.exists_delay (M := H.kicked) ν
    (by positivity) hq0 hq1 he₁ hleaky (θ₀ := fun _ => 0) contDiffOn_const he₀
  have h5 : ∀ d > 0, |θ d| ≤ 2 * π := fun d hd => by simpa using h3 d hd
  refine ⟨θ, h1, h2, h5, ?_, g.exists_oscillatoryDelayed H h1.continuousOn h5⟩
  have h6 : ν (S.oscillatoryDelayed θ) = 0 :=
    measure_mono_null (H.oscillatoryDelayed_subset θ) h4
  rw [hν, hemb.comap_apply] at h6
  exact absolutelyContinuous_toFinite (volume : Measure (ℝ × ℝ)) h6

/-- **Almost every random delay makes oscillation improbable.**  The delay has independent values
`ω k`, uniform on `[0, 2π]`, on the plateaus `[e (k + 1), e k - r k]`; the plateaus do not depend on
the noise. -/
theorem Gates.ae_null_delay (g : S.Gates) (H : S.Symmetric) {e₀ : ℝ} (he₀ : 0 < e₀) :
    ∃ (e r : ℕ → ℝ) (θ : (ℕ → ℝ) → ℝ → ℝ), e 0 ≤ e₀ ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ k, 0 < r k ∧ 0 < e (k + 1) ∧ e (k + 1) ≤ e k - r k) ∧
      (∀ ω, ContDiffOn ℝ (⊤ : ℕ∞) (θ ω) (Ioi 0)) ∧
      (∀ ω, ∀ d ≥ e 0, θ ω d = 0) ∧
      (∀ ω k, ∀ d ∈ Icc (e (k + 1)) (e k - r k), θ ω d = ω k) ∧
      ∀ᵐ ω ∂(NullSet.Kicked.noise (2 * π) two_pi_pos), (∀ d > 0, θ ω d ∈ Icc 0 (2 * π)) ∧
        volume (Subtype.val '' S.oscillatoryDelayed (θ ω) : Set (ℝ × ℝ)) = 0 ∧
        ∀ t, ∃ p ∈ S.oscillatoryDelayed (θ ω), p.1.1 = t := by
  obtain ⟨q, hq0, hq1, e₁, he₁, -, hleaky⟩ := g.leaky H
  have hemb : MeasurableEmbedding (Subtype.val : Start → ℝ × ℝ) :=
    MeasurableEmbedding.subtypeVal
      (measurableSet_lt measurable_const measurable_snd : MeasurableSet {p : ℝ × ℝ | 0 < p.2})
  set ν : Measure Start := ((volume : Measure (ℝ × ℝ)).toFinite).comap Subtype.val with hν
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, hemb.comap_apply]; exact measure_lt_top _ _⟩
  have hleaky' : NullSet.Kicked.Leaky H.kicked (2 * π) q (min e₀ e₁) :=
    fun p h1 h2 => hleaky p h1 (h2.trans_le (min_le_right _ _))
  obtain ⟨e, r, θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := NullSet.Kicked.ae_null (M := H.kicked) ν
    two_pi_pos hq0 hq1 (lt_min he₀ he₁) hleaky'
  refine ⟨e, r, θ, h1.trans_le (min_le_left _ _), h2, h3, h4, fun ω d hd => h5 ω d (h1 ▸ hd),
    h6, ?_⟩
  filter_upwards [h8, NullSet.Kicked.ae_mem_noise two_pi_pos] with ω hω hω'
  have h9 := h7 ω hω'
  refine ⟨h9, ?_, g.exists_oscillatoryDelayed H (h4 ω).continuousOn (C := 2 * π)
    fun d hd => by rw [abs_of_nonneg (h9 d hd).1]; exact (h9 d hd).2⟩
  have h10 : ν (S.oscillatoryDelayed (θ ω)) = 0 :=
    measure_mono_null (H.oscillatoryDelayed_subset _) hω
  rw [hν, hemb.comap_apply] at h10
  exact absolutelyContinuous_toFinite (volume : Measure (ℝ × ℝ)) h10

end System

/-- The same for the Kepler problem with every eccentricity `0 < e < 1`. -/
theorem exists_null_delay {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∃ (E : ℝ → ℝ) (K : Kepler e E), ∀ e₀ > 0,
      ∃ θ : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) θ (Ioi 0) ∧ (∀ d, e₀ ≤ d → θ d = 0) ∧
        (∀ d > 0, |θ d| ≤ 2 * π) ∧
        volume (Subtype.val '' K.system.oscillatoryDelayed θ : Set (ℝ × ℝ)) = 0 ∧
        ∀ t, ∃ p ∈ K.system.oscillatoryDelayed θ, p.1.1 = t := by
  obtain ⟨E, K⟩ := exists_kepler h0 h1
  obtain ⟨g, -, -⟩ := K.exists_gates
  exact ⟨E, K, fun e₀ he₀ => g.exists_null_delay K.symmetric he₀⟩

end ThreeBody.Sitnikov

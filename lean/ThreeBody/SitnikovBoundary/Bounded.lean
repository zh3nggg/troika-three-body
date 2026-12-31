import ThreeBody.SitnikovBoundary.SitnikovEscape

/-!
# Physical meaning of the bounded and hyperbolic terminal classes

The height bound includes the entire half-line of elapsed times. On either
escaping end the velocity has an actual finite limit of the indicated sign.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {d : ℝ} {x : ℝ × ℝ}

/-- A forward bound on the actual height, with no restriction on the past. -/
def planeBounded (S : System) (d : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ R : ℝ, ∀ t ≥ 0, |(S.state d x t).1| ≤ R}

lemma bounded_of_eventually {R : ℝ}
    (h : ∀ᶠ t in atTop, |(S.state d x t).1| ≤ R) : x ∈ planeBounded S d := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp h
  have hc := (S.motion_state d x).continuous_z.abs
  obtain ⟨C, hC⟩ := ((show IsCompact (Icc 0 T) from isCompact_Icc).image hc).bddAbove
  refine ⟨max C R, fun t h₀ => ?_⟩
  rcases le_total t T with h₁ | h₁
  · exact (hC ⟨t, ⟨h₀, h₁⟩, rfl⟩).trans (le_max_left _ _)
  · exact (ht t h₁).trans (le_max_right _ _)

/-- The equilibrium is included. All other nonescaping motions are launched
at a transverse zero, and every subsequent crossing exists. -/
lemma late_zeros_of_not_escaping (hx : x ∉ Escaping S.c d) :
    ∀ T : ℝ, ∃ t ≥ T, (S.state d x t).1 = 0 := by
  intro T
  by_cases h0 : x = 0
  · exact ⟨T, le_rfl, by rw [h0, state_zero_orbit]; rfl⟩
  obtain ⟨p, hp⟩ := exists_trace_of_ne_zero S d h0
  have hr (n : ℕ) : Returns S.Z (S.land^[n] p) := by
    by_contra hn
    exact hx (mem_Escaping_of_trace hp ⟨n, hn⟩)
  obtain ⟨n, hn⟩ := ((tendsto_iterate_date hr).eventually
    (eventually_ge_atTop (T + (d - p.1.1)))).exists
  have hz : S.Z p ((S.land^[n] p).1.1 - p.1.1) = 0 := by
    simpa using Z_after_iterate (n := n) (fun i _ => hr i) 0
  refine ⟨(S.land^[n] p).1.1 - p.1.1 - (d - p.1.1), by linarith, abs_eq_zero.mp ?_⟩
  rw [← abs_state_of_trace hp, add_sub_cancel, hz, abs_zero]

theorem planeBounded_eq (S : System) (d : ℝ) :
    planeBounded S d = (Escaping S.c d ∪ Oscillatory S.c d)ᶜ := by
  ext x
  constructor
  · rintro ⟨R, hR⟩ (he | ho)
    · obtain ⟨t, ht, h₀⟩ := (((mem_Escaping_iff.mp he).eventually
        (eventually_gt_atTop R)).and (eventually_ge_atTop 0)).exists
      exact ht.not_ge (hR t h₀)
    · obtain ⟨t, h₀, ht⟩ := (mem_Oscillatory_iff.mp ho).1 R 0
      exact ht.not_ge (hR t h₀)
  · intro hn
    have hu : ¬ (∀ R T : ℝ, ∃ t ≥ T, R < |(S.state d x t).1|) :=
      fun h => hn (Or.inr (mem_Oscillatory_iff.mpr ⟨h,
        late_zeros_of_not_escaping (fun he => hn (Or.inl he))⟩))
    push Not at hu
    obtain ⟨R, T, h⟩ := hu
    exact bounded_of_eventually (R := R) (eventually_atTop.mpr ⟨T, h⟩)

lemma escaping_not_oscillatory (he : x ∈ Escaping S.c d) : x ∉ Oscillatory S.c d := by
  intro ho
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((mem_Escaping_iff.mp he).eventually
    (eventually_gt_atTop 0))
  obtain ⟨t, ht, hz⟩ := (mem_Oscillatory_iff.mp ho).2 T
  exact abs_pos.mp (hT t ht) hz

lemma velocity_limit_up (h : x ∈ planeUp S d) :
    ∃ L ≥ 0, Tendsto (fun t => (S.state d x t).2) atTop (𝓝 L) := by
  change Tendsto (fun t => (S.state d x t).1) atTop atTop at h
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h.eventually (eventually_gt_atTop 0))
  let v (t : ℝ) := (S.state d x t).2
  have hm := S.motion_state d x
  have ha {s t : ℝ} (hs : T ≤ s) (hst : s ≤ t) : v t ≤ v s :=
    hm.slowing hst fun r hr => (hT r (hs.trans hr.1.le)).le
  have hv (s : ℝ) (hs : T ≤ s) : 0 ≤ v s := by
    by_contra! hneg
    obtain ⟨t, ht, hst⟩ := ((h.eventually (eventually_gt_atTop (S.state d x s).1)).and
      (eventually_ge_atTop s)).exists
    have hmono := mono_of_deriv (f := fun u => -(S.state d x u).1)
      (f' := fun u => -v u) hst hm.continuous_z.neg.continuousOn
      (fun r _ => (hm.dz r).neg) fun r hr => neg_nonneg.mpr ((ha hs hr.1.le).trans hneg.le)
    exact ht.not_ge (neg_le_neg_iff.mp hmono)
  let w (s : ℝ) := v (max T s)
  have hw : Antitone w := fun s t hst => ha (le_max_left _ _) (max_le_max le_rfl hst)
  have hb : ∀ s, 0 ≤ w s := fun s => hv _ (le_max_left _ _)
  have ht := tendsto_atTop_ciInf hw (show BddBelow (range w) from
    ⟨0, by rintro _ ⟨s, rfl⟩; exact hb s⟩)
  refine ⟨_, ge_of_tendsto ht (Eventually.of_forall hb), ht.congr' ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  exact congrArg v (max_eq_right ht)

theorem nonzero_terminal_up (h : x ∈ planeUp S d) :
    x ∉ planeZeroSpeed S d ↔ ∃ L > 0, Tendsto (fun t => (S.state d x t).2) atTop (𝓝 L) := by
  obtain ⟨L, hL, ht⟩ := velocity_limit_up h
  constructor
  · intro hn
    exact ⟨L, hL.lt_of_ne (fun he => hn (by unfold planeZeroSpeed; simp only [Set.mem_ofPred_eq]; rwa [he])), ht⟩
  · rintro ⟨c, hc, h⟩ h₀
    exact hc.ne (tendsto_nhds_unique h₀ h)

theorem nonzero_terminal_down (h : x ∈ planeDown S d) :
    x ∉ planeZeroSpeed S d ↔ ∃ L < 0, Tendsto (fun t => (S.state d x t).2) atTop (𝓝 L) := by
  constructor
  · intro hn
    obtain ⟨L, hL, ht⟩ := (nonzero_terminal_up (neg_up.mpr h)).mp
      fun h₀ => hn (neg_zeroSpeed.mp h₀)
    exact ⟨-L, neg_neg_of_pos hL, by simpa only [state_neg_state, Prod.snd_neg, neg_neg] using ht.neg⟩
  · rintro ⟨L, hL, ht⟩ h₀
    exact hL.ne (tendsto_nhds_unique ht h₀)

end ThreeBody.Sitnikov.EscapeStrata

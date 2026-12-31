import ThreeBody.SitnikovMeasureLiouville
import ThreeBody.SitnikovOscillation

/-!
# Long flights fill little area, and a connected family of long flights stays together

* `S.deep R T`: states of size at most `R` that meet the plane again, but not before the time `T`.
  Their area tends to `0` as `T → ∞`.
* `strip_of_connected`: a connected set of pairs (departure date, arrival date) which avoids the
  departure phase `α` and the arrival phase `β` whenever the flight is long, and which contains one
  very long flight, consists of long flights that depart within one and the same year.
* `mem_nhds_state`: the launches near `p₀` fill a neighbourhood of the state of `p₀`.
-/

open Set Filter Topology Real MeasureTheory

namespace ThreeBody.Sitnikov

namespace System

variable (S : System)

/-! ### Long flights -/

/-- States at the date `0` that stay off the plane during `[0, T]`. -/
def off (T : ℝ) : Set (ℝ × ℝ) := {x | ∀ s ∈ Icc 0 T, (S.state 0 x s).1 ≠ 0}

/-- States of size at most `R` that meet the plane again, but not before the time `T`. -/
def deep (R T : ℝ) : Set (ℝ × ℝ) :=
  {x ∈ Metric.closedBall 0 R | x ∈ S.off T ∧ ∃ s, 0 ≤ s ∧ (S.state 0 x s).1 = 0}

lemma isOpen_off (T : ℝ) : IsOpen (S.off T) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have hc : Continuous fun q : (ℝ × ℝ) × ℝ => (S.state 0 q.1 q.2).1 :=
    continuous_fst.comp (S.continuous_state.comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (((0 : ℝ), q.1), q.2)))
  exact hc.continuousAt.eventually (isOpen_ne.mem_nhds (hx s hs))

lemma off_anti {T T' : ℝ} (h : T ≤ T') : S.off T' ⊆ S.off T :=
  fun _ hx s hs => hx s ⟨hs.1, hs.2.trans h⟩

lemma deep_eq (R T : ℝ) :
    S.deep R T = Metric.closedBall 0 R ∩ (S.off T ∩ ⋃ n : ℕ, (S.off n)ᶜ) := by
  ext x
  constructor
  · rintro ⟨h1, h2, s, hs0, hs⟩
    refine ⟨h1, h2, mem_iUnion.mpr ⟨⌈s⌉₊, fun h => h s ⟨hs0, Nat.le_ceil _⟩ hs⟩⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp h3
    have hn' : ¬ ∀ s ∈ Icc (0 : ℝ) n, (S.state 0 x s).1 ≠ 0 := hn
    push Not at hn'
    obtain ⟨s, hs, hz⟩ := hn'
    exact ⟨h1, h2, s, hs.1, hz⟩

lemma measurableSet_deep (R T : ℝ) : MeasurableSet (S.deep R T) := by
  rw [deep_eq]
  exact Metric.isClosed_closedBall.measurableSet.inter ((S.isOpen_off T).measurableSet.inter
    (MeasurableSet.iUnion fun n => (S.isOpen_off n).measurableSet.compl))

/-- **Long flights fill little area.** -/
lemma tendsto_volume_deep (R : ℝ) :
    Tendsto (fun k : ℕ => volume (S.deep R k)) atTop (𝓝 0) := by
  have hanti : Antitone fun k : ℕ => S.deep R k := fun k l hkl x hx =>
    ⟨hx.1, S.off_anti (by exact_mod_cast hkl) hx.2.1, hx.2.2⟩
  have hinter : (⋂ k : ℕ, S.deep R k) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_iInter] at hx
    obtain ⟨-, -, s, hs0, hs⟩ := hx 0
    exact (hx ⌈s⌉₊).2.1 s ⟨hs0, Nat.le_ceil _⟩ hs
  have h := tendsto_measure_iInter_atTop (μ := (volume : Measure (ℝ × ℝ)))
    (fun k : ℕ => (S.measurableSet_deep R k).nullMeasurableSet) hanti
    ⟨0, ne_top_of_le_ne_top (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top.ne
      (measure_mono fun x hx => hx.1)⟩
  rw [hinter, measure_empty] at h
  exact h

/-! ### Launches and states -/

/-- The launches near `p₀` fill a neighbourhood of the state of `p₀` at its date. -/
lemma mem_nhds_state {p₀ : Start} {K : Set Start} (hK : K ∈ 𝓝 p₀) :
    {x | ∃ p ∈ K, S.state p.1.1 (0, p.1.2) (p₀.1.1 - p.1.1) = x} ∈ 𝓝 ((0, p₀.1.2) : ℝ × ℝ) := by
  set d := p₀.1.1 with hd
  set x₀ : ℝ × ℝ := (0, p₀.1.2) with hx₀
  -- the state of nearby motions at nearby dates, as a date and a speed
  have hF : Continuous fun q : (ℝ × ℝ) × ℝ => (d + q.2, (S.state d q.1 q.2).2) := by
    refine (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => d + q.2).prodMk ?_
    exact continuous_snd.comp (S.continuous_state.comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => ((d, q.1), q.2)))
  obtain ⟨O, hO, hOK⟩ := (mem_nhds_induced (Subtype.val : Start → ℝ × ℝ) p₀ K).mp hK
  have hF0 : (d + (0 : ℝ), (S.state d x₀ 0).2) = p₀.1 := by simp [hx₀, hd]
  have h1 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 (x₀, 0),
      (d + q.2, (S.state d q.1 q.2).2) ∈ O ∩ {q | 0 < q.2} := by
    refine hF.continuousAt.eventually_mem ?_
    show O ∩ {q | 0 < q.2} ∈ 𝓝 (d + (0 : ℝ), (S.state d x₀ 0).2)
    rw [hF0]
    exact inter_mem hO ((isOpen_lt continuous_const continuous_snd).mem_nhds p₀.2)
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨A, hA, B, hB, hAB⟩ := h1
  -- the launch `p₀` crosses the plane upwards
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < S.W p₀ s := by
    refine (S.launch.continuous_right' p₀).continuousAt.eventually (lt_mem_nhds ?_)
    simpa using p₀.2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hB.and h2)
  set η := δ / 2 with hη
  have hη0 : 0 < η := by positivity
  have hsmall : ∀ s ∈ Icc (-η) η, B s ∧ 0 < S.W p₀ s := fun s hs => hball (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hmono := S.launch.strictMonoOn (p := p₀) (a := -η) (b := η) fun s hs => (hsmall s hs).2
  have hneg : S.Z p₀ (-η) < 0 := by
    simpa using hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, hη0.le⟩ (by linarith : -η < 0)
  have hpos : 0 < S.Z p₀ η := by
    simpa using hmono ⟨by linarith, hη0.le⟩ ⟨by linarith, le_rfl⟩ hη0
  have hcη (s : ℝ) : Continuous fun x => (S.state d x s).1 :=
    continuous_fst.comp (S.continuous_state_left d s)
  filter_upwards [hA, (hcη (-η)).continuousAt.eventually (gt_mem_nhds hneg),
    (hcη η).continuousAt.eventually (lt_mem_nhds hpos)] with x hxA hx1 hx2
  -- hence so do its neighbours
  obtain ⟨σ, hσ, hσ0⟩ := intermediate_value_Icc (by linarith : -η ≤ η)
    (continuous_fst.comp (S.continuous_state_right d x)).continuousOn
    (⟨hx1.le, hx2.le⟩ : (0 : ℝ) ∈ Icc _ _)
  have h3 := hAB hxA (hsmall σ hσ).1
  have h4 : S.state d x σ = (0, (S.state d x σ).2) := Prod.ext hσ0 rfl
  refine ⟨⟨(d + σ, (S.state d x σ).2), h3.2⟩, hOK h3.1, ?_⟩
  show S.state (d + σ) (0, (S.state d x σ).2) (d - (d + σ)) = x
  rw [← h4, show d - (d + σ) = -σ by ring, S.state_neg]

end System

/-! ### Connected families of long flights -/

/-- **Pinning.**  `E` is a connected set of pairs (departure date, arrival date).  Long flights
neither depart at the phase `α` nor arrive at the phase `β`.  If one flight is very long, then all
are long, and all depart within the same year. -/
lemma strip_of_connected {E : Set (ℝ × ℝ)} (hE : IsPreconnected E) {α β θ : ℝ}
    (hα : ∀ x ∈ E, θ < x.2 - x.1 → ∀ k : ℤ, x.1 ≠ α + 2 * π * k)
    (hβ : ∀ x ∈ E, θ < x.2 - x.1 → ∀ k : ℤ, x.2 ≠ β + 2 * π * k)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ E) (h : θ + 4 * π < x₀.2 - x₀.1) :
    ∃ k : ℤ, ∀ x ∈ E, x.1 ∈ Ioo (α + 2 * π * k) (α + 2 * π * (k + 1)) ∧
      x₀.2 - x₀.1 - 4 * π < x.2 - x.1 := by
  have hπ := pi_pos
  have h2π : 0 < 2 * π := by positivity
  -- the year of a date
  have year (t a : ℝ) (hne : ∀ k : ℤ, t ≠ a + 2 * π * k) :
      ∃ k : ℤ, t ∈ Ioo (a + 2 * π * k) (a + 2 * π * (k + 1)) := by
    refine ⟨⌊(t - a) / (2 * π)⌋, lt_of_le_of_ne ?_ (hne _).symm, ?_⟩
    · have := Int.floor_le ((t - a) / (2 * π))
      rw [le_div_iff₀ h2π] at this; linarith
    · have := Int.lt_floor_add_one ((t - a) / (2 * π))
      rw [div_lt_iff₀ h2π] at this; linarith
  obtain ⟨k, hk⟩ := year x₀.1 α (hα x₀ hx₀ (by linarith))
  obtain ⟨l, hl⟩ := year x₀.2 β (hβ x₀ hx₀ (by linarith))
  set u : Set (ℝ × ℝ) := Ioo (α + 2 * π * k) (α + 2 * π * (k + 1)) ×ˢ
    Ioo (β + 2 * π * l) (β + 2 * π * (l + 1)) with hu
  have hsub : E ⊆ u := by
    refine hE.subset_of_closure_inter_subset (isOpen_Ioo.prod isOpen_Ioo) ⟨x₀, hx₀, hk, hl⟩ ?_
    rintro x ⟨hxu, hxE⟩
    rw [hu, closure_prod_eq, closure_Ioo (by nlinarith), closure_Ioo (by nlinarith)] at hxu
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hxu
    have h5 : θ < x.2 - x.1 := by linarith [hk.1, hk.2, hl.1, hl.2]
    have h6 := hα x hxE h5
    have h7 := hβ x hxE h5
    refine ⟨⟨lt_of_le_of_ne h1 (h6 k).symm, lt_of_le_of_ne h2 ?_⟩,
      ⟨lt_of_le_of_ne h3 (h7 l).symm, lt_of_le_of_ne h4 ?_⟩⟩
    · have := h6 (k + 1); push_cast at this; exact this
    · have := h7 (l + 1); push_cast at this; exact this
  refine ⟨k, fun x hx => ⟨(hsub hx).1, ?_⟩⟩
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hsub hx
  linarith [hk.1, hk.2, hl.1, hl.2]

end ThreeBody.Sitnikov

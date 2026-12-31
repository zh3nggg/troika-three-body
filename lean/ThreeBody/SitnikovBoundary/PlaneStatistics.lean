import ThreeBody.SitnikovBoundary.EscapePlane
import ThreeBody.SitnikovBoundary.Historic

/-!
# Physical-time statistics at every fixed date

Density is transferred through the signed launch charts. Category is
then applied anew in the plane, so no image-of-a-residual-set assumption
is needed. The constants controlling the central region are date-independent.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

variable {d : ℝ} {x : ℝ × ℝ} {V W : Set (ℝ × ℝ)} (g : S.Gates) (H : S.Symmetric)

abbrev PlaneEdge (S : System) (d : ℝ) := ↥(closure (Oscillatory S.c d))

lemma continuous_plane (S : System) (d : ℝ) :
    Continuous (fun q : (ℝ × ℝ) × ℝ => S.state d q.1 q.2) :=
  S.continuous_state.comp (by fun_prop :
    Continuous fun q : (ℝ × ℝ) × ℝ => ((d, q.1), q.2))

lemma plane_baire (S : System) (d : ℝ) : BaireSpace (PlaneEdge S d) := by
  let : TopologicalSpace.IsCompletelyMetrizableSpace (PlaneEdge S d) :=
    isClosed_closure.isCompletelyMetrizableSpace
  infer_instance

lemma transport_chart {f : Start → ℝ × ℝ} (hf : Continuous f)
    (ho : f ⁻¹' Oscillatory S.c d = S.oscillatory) (σ : ℝ × ℝ → ℝ × ℝ)
    (hs : ∀ p : Start, ∀ t, S.state d (f p) t = σ (trajectory S p (d - p.1.1 + t)))
    (hw : ∀ x ∈ W, σ x ∈ V)
    (hd : denseRegime (trajectory S) (closure S.oscillatory) W)
    (hp : p ∈ S.oscillatory) :
    f p ∈ closure (closure (Oscillatory S.c d) ∩
      {x | ∀ᶠ t in atTop, S.state d x t ∈ V}) := by
  refine closure_mono ?_ (mem_closure_image hf.continuousAt (hd (subset_closure hp)))
  rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
  refine ⟨closure_mono ?_ (mem_closure_image hf.continuousAt hq), ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (show p ∈ f ⁻¹' Oscillatory S.c d by rwa [ho])
  · have htime := (tendsto_atTop_add_const_left _ (d - q.1.1)
      (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)).eventually hq'
    change ∀ᶠ t in atTop, S.state d (f q) t ∈ V
    filter_upwards [htime] with t ht
    rw [hs]
    exact hw _ ht

theorem transport_dense (d : ℝ)
    (hv : denseRegime (trajectory S) (closure S.oscillatory) V)
    (hw : denseRegime (trajectory S) (closure S.oscillatory) W)
    (hneg : ∀ x ∈ W, -x ∈ V) :
    denseRegime (S.state d) (closure (Oscillatory S.c d)) V := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  obtain ⟨p, hp⟩ := exists_start_of_Oscillatory hx
  have ho := (mem_Oscillatory_of_trace hp).mp hx
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, hq'⟩
  · obtain rfl : q = p := hq
    exact transport_chart (S.continuous_stateAt d) (preimage_oscillatory S d) id
      (state_of_launch S d) (fun _ h => h) hv ho
  · obtain rfl : q = p := hq
    have e : x = -S.stateAt d q := by rw [hq', neg_neg]
    rw [e]
    exact transport_chart (S.continuous_stateAt d).neg (preimage_negative_oscillatory S d)
      Neg.neg (fun p t => by rw [Pi.neg_apply, state_neg_state, state_of_launch]; rfl) hneg hw ho

include g H in
theorem plane_end_regimes (d : ℝ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    denseRegime (S.state d) (closure (Oscillatory S.c d)) (upperEnd R δ) ∧
    denseRegime (S.state d) (closure (Oscillatory S.c d)) (lowerEnd R δ) := by
  have h₁ : denseRegime (trajectory S) (closure S.oscillatory) (upperEnd R δ) := upper_dense g H R hδ
  have h₂ : denseRegime (trajectory S) (closure S.oscillatory) (lowerEnd R δ) := lower_dense g H R hδ
  constructor
  · refine transport_dense d h₁ h₂ fun x h => ?_
    change R < -x.1 ∧ -δ < -x.2 ∧ -x.2 < δ
    have h1 : x.1 < -R := h.1
    have h2 := h.2.1
    have h3 := h.2.2
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine transport_dense d h₂ h₁ fun x h => ?_
    change -x.1 < -R ∧ -δ < -x.2 ∧ -x.2 < δ
    have h1 : R < x.1 := h.1
    have h2 := h.2.1
    have h3 := h.2.2
    exact ⟨by linarith, by linarith, by linarith⟩

include g H in
theorem plane_dense_core :
    ∃ C > 0, ∀ d : ℝ, denseRegime (S.state d) (closure (Oscillatory S.c d)) (core C) := by
  obtain ⟨C, hC, h⟩ := exists_dense_core g H
  have hc : denseRegime (trajectory S) (closure S.oscillatory) (core C) := h
  refine ⟨C, hC, fun d => transport_dense d hc hc ?_⟩
  intro x hx
  exact ⟨abs_lt.mp (by rw [Prod.fst_neg, abs_neg]; exact abs_lt.mpr hx.1),
    abs_lt.mp (by rw [Prod.snd_neg, abs_neg]; exact abs_lt.mpr hx.2)⟩

lemma late_point_of_visits {u : ℝ → ℝ × ℝ}
    (h : signalVisits u V univ squareEnd) (T : ℝ) :
    ∃ t ≥ T, u t ∈ V := by
  obtain ⟨n, ⟨_, hn⟩, hT, h1⟩ := (h.and_eventually
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop T)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))))).exists
  exact ⟨n, hT.le, hn n ⟨le_rfl, by unfold squareEnd; nlinarith⟩⟩

lemma oscillatory_of_regimes {C : ℝ}
    (h : signalRegimes (S.state d x) C univ squareEnd) :
    x ∈ Oscillatory S.c d := by
  rw [mem_Oscillatory_iff]
  constructor
  · intro R T
    obtain ⟨t, ht, h₁, _⟩ := late_point_of_visits (h.2 R 1 one_pos).1 T
    exact ⟨t, ht, lt_of_lt_of_le h₁ (le_abs_self _)⟩
  · intro T
    obtain ⟨t, ht, h₁, _⟩ := late_point_of_visits (h.2 0 1 one_pos).1 T
    obtain ⟨u, hu, h₂, _⟩ := late_point_of_visits (h.2 0 1 one_pos).2 t
    have h₂' : (S.state d x u).1 ≤ 0 := by
      have hh : (S.state d x u).1 < -0 := h₂
      linarith
    have h₁' : 0 < (S.state d x t).1 := h₁
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hu
      (S.motion_state d x).continuous_z.continuousOn ⟨h₂', h₁'.le⟩
    exact ⟨s, ht.trans hs.1, hs'⟩

def planeHistoric (S : System) (d C : ℝ) (x : ℝ × ℝ) : Prop :=
  x ∈ Oscillatory S.c d ∧
  (∀ D > 0, cluster (signalMean (S.state d x) (clippedHeight D)) = Icc (-1) 1) ∧
  (∀ D ≥ C, cluster (signalMean (S.state d x) (farFromPlane D)) = Icc 0 1)

include g H in
/-- The box is uniform across absolute dates. At each date and for each
fixed countable family of schedules, there is a dense residual set relative
to the whole common boundary satisfying all schedules and both statistics. -/
theorem plane_historic_schedules :
    ∃ C > 0, ∀ d : ℝ, ∀ {ι : Type} [Countable ι] {A : ι → Set ℕ}, (∀ j, (A j).Infinite) →
      ∀ F : ι → ℕ → ℝ,
      (∀ᶠ x : PlaneEdge S d in residual (PlaneEdge S d), planeHistoric S d C x.1 ∧
        ∀ j, signalRegimes (S.state d x.1) C (A j) (F j)) ∧
      Dense {x : PlaneEdge S d | planeHistoric S d C x.1 ∧
        ∀ j, signalRegimes (S.state d x.1) C (A j) (F j)} := by
  obtain ⟨C, hC, hc⟩ := plane_dense_core g H
  refine ⟨C, hC, ?_⟩
  intro d ι _ A hA F
  have hr {B : Set ℕ} (hB : B.Infinite) (f : ℕ → ℝ) :
      ∀ᶠ x : PlaneEdge S d in residual (PlaneEdge S d), signalRegimes (S.state d x.1) C B f :=
    (residual_signal_visits (z := S.state d) (continuous_plane S d)
      (isOpen_Ioo.prod isOpen_Ioo) (hc d) hB f).and
      (residual_signal_ends (z := S.state d) (X := closure (Oscillatory S.c d))
        (continuous_plane S d) (fun R _ hδ => (plane_end_regimes g H d R hδ).1)
        (fun R _ hδ => (plane_end_regimes g H d R hδ).2) hB f)
  have he : ∀ᶠ x : PlaneEdge S d in residual (PlaneEdge S d), planeHistoric S d C x.1 := by
    filter_upwards [hr Set.infinite_univ squareEnd] with x hx
    exact ⟨oscillatory_of_regimes hx,
      fun _ h => signed_statistics (S.continuous_state_right d x.1) hx h,
      fun _ h => unsigned_statistics (S.continuous_state_right d x.1) hx h⟩
  have hall := he.and (eventually_countable_forall.mpr fun j => hr (hA j) (F j))
  let := plane_baire S d
  exact ⟨hall, dense_of_mem_residual hall⟩

end ThreeBody.Sitnikov.EscapeStrata

import ThreeBody.SitnikovConstraintMotion

/-!
# The constraint theorem in the plane of initial states

At a given date `d` the motions are parametrised by their state (height, speed).  The theorem on
launches is carried over to this plane; its statement mentions only solutions of the equation.
-/

open Set Filter Topology Real MeasureTheory
open scoped Pointwise

namespace ThreeBody.Sitnikov

/-- States at the date `d` of the oscillatory motions: the height is unbounded, and the motion
meets the plane of the primaries at arbitrarily late times. -/
def Oscillatory (c : ℝ → ℝ) (d : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ z v, Motion c d z v ∧ (z 0, v 0) = x ∧
    (∀ R T, ∃ t, T ≤ t ∧ R < |z t|) ∧ ∀ T, ∃ t, T ≤ t ∧ z t = 0}

/-- States at the date `d` of the motions whose distance from the plane tends to infinity. -/
def Escaping (c : ℝ → ℝ) (d : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ z v, Motion c d z v ∧ (z 0, v 0) = x ∧ Tendsto (fun t => |z t|) atTop atTop}

namespace System

variable (S : System)

lemma state_neg_state (d : ℝ) (x : ℝ × ℝ) (s : ℝ) : S.state d (-x) s = -S.state d x s := by
  have hM := S.motion_state d x
  have h : Motion S.c d (fun s => -(S.state d x s).1) (fun s => -(S.state d x s).2) := by
    refine ⟨fun s => (hM.dz s).neg, fun s => (hM.dv s).neg.congr_deriv ?_⟩
    rw [neg_sq]; ring
  have := state_eq_of_motion h s
  simp only [state_zero] at this
  exact this

variable {S}

/-- A property of the motion is a property of the flow of states. -/
lemma exists_motion_iff {d : ℝ} {x : ℝ × ℝ} {P : (ℝ → ℝ) → Prop} :
    (∃ z v, Motion S.c d z v ∧ (z 0, v 0) = x ∧ P z) ↔ P fun s => (S.state d x s).1 := by
  constructor
  · rintro ⟨z, v, hM, rfl, hP⟩
    have : (fun s => (S.state d (z 0, v 0) s).1) = z := by
      funext s; rw [state_eq_of_motion hM]
    rwa [this]
  · intro hP
    exact ⟨_, _, S.motion_state d x, by simp, hP⟩

lemma mem_Oscillatory_iff {d : ℝ} {x : ℝ × ℝ} : x ∈ Oscillatory S.c d ↔
    (∀ R T, ∃ t, T ≤ t ∧ R < |(S.state d x t).1|) ∧ ∀ T, ∃ t, T ≤ t ∧ (S.state d x t).1 = 0 :=
  exists_motion_iff (P := fun z => (∀ R T, ∃ t, T ≤ t ∧ R < |z t|) ∧ ∀ T, ∃ t, T ≤ t ∧ z t = 0)

lemma mem_Escaping_iff {d : ℝ} {x : ℝ × ℝ} : x ∈ Escaping S.c d ↔
    Tendsto (fun t => |(S.state d x t).1|) atTop atTop :=
  exists_motion_iff (P := fun z => Tendsto (fun t => |z t|) atTop atTop)

variable (S)

/-- The state at the date `d` of the launch `p`. -/
noncomputable def stateAt (d : ℝ) (p : Start) : ℝ × ℝ := S.state p.1.1 (0, p.1.2) (d - p.1.1)

lemma continuous_stateAt (d : ℝ) : Continuous (S.stateAt d) :=
  S.continuous_state.comp (by fun_prop : Continuous fun p : Start =>
    ((p.1.1, ((0 : ℝ), p.1.2)), d - p.1.1))

/-- States at the date `d` that belong, up to reflection in the plane, to a launch in `A`. -/
noncomputable def trace (d : ℝ) (A : Set Start) : Set (ℝ × ℝ) := S.stateAt d '' A ∪ -(S.stateAt d '' A)

variable {S}

lemma isOpen_image_stateAt (d : ℝ) {A : Set Start} (hA : IsOpen A) :
    IsOpen (S.stateAt d '' A) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨p, hp, rfl⟩
  have h1 := S.mem_nhds_state (hA.mem_nhds hp)
  have h2 : S.state d (S.stateAt d p) (p.1.1 - d) = (0, p.1.2) := by
    have := S.state_neg p.1.1 (0, p.1.2) (d - p.1.1)
    rwa [add_sub_cancel, neg_sub] at this
  have h3 := (S.continuous_state_left d (p.1.1 - d)).continuousAt (x := S.stateAt d p)
  have h4 := h3.eventually_mem (h2.symm ▸ h1)
  filter_upwards [h4] with x hx
  obtain ⟨q, hq, hqx⟩ := hx
  refine ⟨q, hq, ?_⟩
  have h5 := S.state_neg d x (p.1.1 - d)
  rw [add_sub_cancel, neg_sub, ← hqx] at h5
  have h6 := S.state_add q.1.1 (0, q.1.2) (p.1.1 - q.1.1) (d - p.1.1)
  rw [add_sub_cancel, h5, add_comm, sub_add_sub_cancel] at h6
  exact h6

lemma isOpen_trace (d : ℝ) {A : Set Start} (hA : IsOpen A) : IsOpen (S.trace d A) :=
  (isOpen_image_stateAt d hA).union (isOpen_image_stateAt d hA).neg

lemma trace_closure_subset (d : ℝ) (A : Set Start) :
    S.trace d (closure A) ⊆ closure (S.trace d A) := by
  have h := image_closure_subset_closure_image (S.continuous_stateAt d) (s := A)
  rintro x (hx | hx)
  · exact closure_mono subset_union_left (h hx)
  · have h1 : -x ∈ closure (S.stateAt d '' A) := h hx
    have h2 : x ∈ closure (-(S.stateAt d '' A)) := by
      rw [← neg_closure]; exact h1
    exact closure_mono subset_union_right h2

/-- The heights of a launch and of its state at the date `d` agree up to a sign. -/
lemma abs_state_of_trace {d : ℝ} {p : Start} {x : ℝ × ℝ} (h : x ∈ S.trace d {p}) (t : ℝ) :
    |S.Z p (d - p.1.1 + t)| = |(S.state d x t).1| := by
  have h1 : S.Z p (d - p.1.1 + t) = (S.state d (S.stateAt d p) t).1 := by
    rw [Z_eq_state, S.state_add, add_sub_cancel]; rfl
  rw [trace, image_singleton] at h
  rcases h with h | h
  · rw [mem_singleton_iff] at h
    rw [h1, h]
  · have h2 : -x = S.stateAt d p := h
    rw [h1, ← h2, S.state_neg_state, Prod.fst_neg, abs_neg]

lemma mem_Oscillatory_of_trace {d : ℝ} {p : Start} {x : ℝ × ℝ} (h : x ∈ S.trace d {p}) :
    x ∈ Oscillatory S.c d ↔ p ∈ S.oscillatory := by
  have habs := abs_state_of_trace h
  rw [mem_Oscillatory_iff, mem_oscillatory_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun R T => ?_, fun T => ?_⟩
    · obtain ⟨t, ht, hR⟩ := h1 R (T - (d - p.1.1))
      exact ⟨d - p.1.1 + t, by linarith, by rw [habs]; exact hR⟩
    · obtain ⟨t, ht, hz⟩ := h2 (T - (d - p.1.1))
      exact ⟨d - p.1.1 + t, by linarith, abs_eq_zero.mp (by rw [habs, hz, abs_zero])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun R T => ?_, fun T => ?_⟩
    · obtain ⟨t, ht, hR⟩ := h1 R (T + (d - p.1.1))
      refine ⟨t - (d - p.1.1), by linarith, ?_⟩
      rw [← habs, add_sub_cancel]; exact hR
    · obtain ⟨t, ht, hz⟩ := h2 (T + (d - p.1.1))
      refine ⟨t - (d - p.1.1), by linarith, abs_eq_zero.mp ?_⟩
      rw [← habs, add_sub_cancel, hz, abs_zero]

lemma mem_Escaping_of_trace {d : ℝ} {p : Start} {x : ℝ × ℝ} (h : x ∈ S.trace d {p})
    (hp : p ∈ S.escaping) : x ∈ Escaping S.c d := by
  rw [mem_Escaping_iff]
  exact ((mem_escaping_iff.mp hp).comp
    (tendsto_atTop_add_const_left _ (d - p.1.1) tendsto_id)).congr (abs_state_of_trace h)

/-- An oscillatory motion is launched from the plane sooner or later. -/
lemma exists_start_of_Oscillatory {d : ℝ} {x : ℝ × ℝ} (hx : x ∈ Oscillatory S.c d) :
    ∃ p : Start, x ∈ S.trace d {p} := by
  obtain ⟨h1, h2⟩ := mem_Oscillatory_iff.mp hx
  obtain ⟨s, -, hs⟩ := h2 0
  have hv : (S.state d x s).2 ≠ 0 := fun hv => by
    obtain ⟨t, -, ht⟩ := h1 0 0
    have := (motion_unique (S.motion_state d x) (S.motion_const_zero d) (r := s) hs hv t).1
    rw [this, abs_zero] at ht
    exact lt_irrefl _ ht
  have h3 : ∀ y : ℝ × ℝ, (S.state d y s).1 = 0 → ∀ hy : 0 < (S.state d y s).2,
      S.stateAt d ⟨(d + s, (S.state d y s).2), hy⟩ = y := fun y hy0 hy => by
    have h4 : ((0 : ℝ), (S.state d y s).2) = S.state d y s := Prod.ext hy0.symm rfl
    show S.state (d + s) (0, (S.state d y s).2) (d - (d + s)) = y
    rw [h4, show d - (d + s) = -s by ring, S.state_neg]
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have h5 : 0 < (S.state d (-x) s).2 := by
      rw [S.state_neg_state]; exact neg_pos.mpr hneg
    refine ⟨⟨(d + s, (S.state d (-x) s).2), h5⟩, Or.inr ?_⟩
    rw [image_singleton]
    exact (h3 (-x) (by rw [S.state_neg_state]; simp [hs]) h5).symm
  · refine ⟨⟨(d + s, (S.state d x s).2), hpos⟩, Or.inl ?_⟩
    rw [image_singleton]
    exact (h3 x hs hpos).symm

lemma trace_mono {d : ℝ} {A B : Set Start} (h : A ⊆ B) : S.trace d A ⊆ S.trace d B :=
  union_subset_union (image_mono h) (neg_subset_neg.mpr (image_mono h))

lemma exists_of_trace {d : ℝ} {A : Set Start} {x : ℝ × ℝ} (h : x ∈ S.trace d A) :
    ∃ p ∈ A, x ∈ S.trace d {p} := by
  rcases h with ⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩
  · exact ⟨p, hp, Or.inl ⟨p, rfl, hpx⟩⟩
  · exact ⟨p, hp, Or.inr ⟨p, rfl, hpx⟩⟩

/-- **The constraint theorem in the plane of states.**  At every date the oscillatory motions form
a nonempty, nowhere dense set, contained in the closure of the escaping motions. -/
theorem Gates.constraint_plane (g : S.Gates) (H : S.Symmetric) (d : ℝ) :
    (Oscillatory S.c d).Nonempty ∧ Oscillatory S.c d ⊆ closure (Escaping S.c d) ∧
      interior (closure (Oscillatory S.c d)) = ∅ := by
  have hE : S.trace d S.escapingHyperbolic ⊆ Escaping S.c d := fun x hx => by
    obtain ⟨p, hp, hpx⟩ := exists_of_trace hx
    exact mem_Escaping_of_trace hpx (escapingHyperbolic_subset hp)
  have key : Oscillatory S.c d ⊆ closure (S.trace d S.escapingHyperbolic) := fun x hx => by
    obtain ⟨p, hp⟩ := exists_start_of_Oscillatory hx
    have h1 := g.oscillatory_subset_closure_hyperbolic H ((mem_Oscillatory_of_trace hp).mp hx)
    exact trace_closure_subset d _ (trace_mono (singleton_subset_iff.mpr h1) hp)
  refine ⟨?_, key.trans (closure_mono hE), ?_⟩
  · obtain ⟨p, hp⟩ := g.oscillatory_nonempty H
    exact ⟨S.stateAt d p, (mem_Oscillatory_of_trace (Or.inl ⟨p, rfl, rfl⟩)).mpr hp⟩
  · rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨y, hyO, hyA⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
    obtain ⟨r, hrO, hrE⟩ := mem_closure_iff.mp (key hyA) _ isOpen_interior hyO
    obtain ⟨t, htE, htA⟩ := mem_closure_iff.mp (interior_subset hrO) _
      (isOpen_trace d isOpen_escapingHyperbolic) hrE
    obtain ⟨p, hp, hpt⟩ := exists_of_trace htE
    exact Set.disjoint_left.mp disjoint_escaping_oscillatory (escapingHyperbolic_subset hp)
      ((mem_Oscillatory_of_trace hpt).mp htA)

end System

/-! ### The Sitnikov problem with Keplerian primaries -/

namespace Kepler

variable {e : ℝ} {E : ℝ → ℝ}

/-- **The constraint theorem for the Sitnikov problem, on launches.**  For every eccentricity
`0 < e < 1` there are launches that come back for ever with flights of unbounded duration.  Each
of them is a limit of launches that come back only finitely often, and they are nowhere dense. -/
theorem constraint (K : Kepler e E) :
    K.system.oscillatory.Nonempty ∧ K.system.oscillatory ⊆ closure K.system.escaping ∧
      interior (closure K.system.oscillatory) = ∅ := by
  obtain ⟨g, -, -⟩ := K.exists_gates
  exact ⟨g.oscillatory_nonempty K.symmetric, g.oscillatory_subset_closure K.symmetric,
    g.interior_closure_oscillatory K.symmetric⟩

/-- The limit can be taken over launches that escape with a speed bounded away from zero; these
form an open set. -/
theorem constraint_hyperbolic (K : Kepler e E) : IsOpen K.system.escapingHyperbolic ∧
    K.system.oscillatory ⊆ closure K.system.escapingHyperbolic := by
  obtain ⟨g, -, -⟩ := K.exists_gates
  exact ⟨System.isOpen_escapingHyperbolic, g.oscillatory_subset_closure_hyperbolic K.symmetric⟩

end Kepler

/-- **The constraint theorem for the Sitnikov problem.**  For every eccentricity `0 < e < 1` and
every date `d`, the initial states (height, speed) at the date `d` whose motion is oscillatory form
a nonempty, nowhere dense subset of the plane, contained in the closure of the set of initial
states whose motion escapes to infinity. -/
theorem constraint_theorem {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∃ E : ℝ → ℝ, Kepler e E ∧ ∀ d : ℝ, (Oscillatory (dist2 e E) d).Nonempty ∧
      Oscillatory (dist2 e E) d ⊆ closure (Escaping (dist2 e E) d) ∧
        interior (closure (Oscillatory (dist2 e E) d)) = ∅ := by
  obtain ⟨E, K⟩ := exists_kepler h0 h1
  obtain ⟨g, -, -⟩ := K.exists_gates
  exact ⟨E, K, fun d => g.constraint_plane K.symmetric d⟩

end ThreeBody.Sitnikov

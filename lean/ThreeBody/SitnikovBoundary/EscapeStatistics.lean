import ThreeBody.SitnikovBoundary.Category
import ThreeBody.SitnikovBoundary.Exits

/-!
# Long epochs in original physical time

Compact-time continuity promotes density of eventual regimes to residual
recurrence in arbitrarily long prescribed windows. The two outer regimes
also require small absolute velocity. The inner regime lies in one fixed
compact box independent of the window schedule and the launch.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

variable {V : Set (ℝ × ℝ)} {A : Set ℕ} (g : S.Gates) (H : S.Symmetric)

/-- Original elapsed time, signed height and signed velocity. -/
def trajectory (S : System) (p : Start) (t : ℝ) : ℝ × ℝ := (S.Z p t, S.W p t)

lemma continuous_trajectory (S : System) :
    Continuous fun q : Start × ℝ => trajectory S q.1 q.2 :=
  S.launch.contZ.prodMk S.launch.contW

def eventuallyIn (S : System) (V : Set (ℝ × ℝ)) : Set Start :=
  {p | ∀ᶠ t in atTop, trajectory S p t ∈ V}

def timeWindow (S : System) (V : Set (ℝ × ℝ)) (a b : ℝ) : Set Start :=
  {p | ∀ t ∈ Icc a b, trajectory S p t ∈ V}

/-- Infinitely many windows with start in the sparse schedule A. -/
def visits (S : System) (p : Start) (V : Set (ℝ × ℝ)) (A : Set ℕ) (F : ℕ → ℝ) : Prop :=
  ∃ᶠ n in atTop, n ∈ A ∧ p ∈ timeWindow S V (n : ℝ) (F n)

/-- Infinitely many prescribed windows for an arbitrary signal. -/
def signalVisits (u : ℝ → ℝ × ℝ) (V : Set (ℝ × ℝ)) (A : Set ℕ) (F : ℕ → ℝ) : Prop :=
  ∃ᶠ n in atTop, n ∈ A ∧ ∀ t ∈ Icc (n : ℝ) (F n), u t ∈ V

section Signals

variable {Y : Type*} [TopologicalSpace Y] {X : Set Y} {z : Y → ℝ → ℝ × ℝ}

def denseRegime (z : Y → ℝ → ℝ × ℝ) (X : Set Y) (V : Set (ℝ × ℝ)) : Prop :=
  X ⊆ closure (X ∩ {p | ∀ᶠ t in atTop, z p t ∈ V})

lemma isOpen_signal_window (hz : Continuous (fun q : Y × ℝ => z q.1 q.2)) (hv : IsOpen V) (a b : ℝ) :
    IsOpen {p | ∀ t ∈ Icc a b, z p t ∈ V} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have hsub : {p} ×ˢ Icc a b ⊆ (fun q : Y × ℝ => z q.1 q.2) ⁻¹' V := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change x = p at hx
    subst x
    exact hp t ht
  obtain ⟨U, W, hu, _, hpU, hW, h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (hv.preimage hz) hsub
  exact mem_of_superset (hu.mem_nhds (hpU (mem_singleton p)))
    fun q hq t ht => h (show (q,t) ∈ U ×ˢ W from ⟨hq, hW ht⟩)

/-- A dense set of points eventually staying in an open region suffices.
No coding or hyperbolicity assumption enters this step. -/
theorem residual_signal_visits (hz : Continuous (fun q : Y × ℝ => z q.1 q.2)) (hv : IsOpen V)
    (hd : denseRegime z X V)
    (hA : A.Infinite) (F : ℕ → ℝ) :
    ∀ᶠ p : X in residual X, signalVisits (z p.1) V A F := by
  simp only [signalVisits, frequently_atTop]
  refine eventually_countable_forall.mpr fun r => residual_of_dense_open ?_ ?_
  · refine isOpen_iff_mem_nhds.mpr ?_
    rintro p ⟨n, hn, ha, hp⟩
    filter_upwards [(continuous_subtypeVal (p := fun p => p ∈ X)).continuousAt.eventually
      ((isOpen_signal_window hz hv _ _).mem_nhds hp)] with q hq using ⟨n, hn, ha, hq⟩
  · intro p
    apply _root_.mem_closure_iff.mpr
    intro W hw hp
    obtain ⟨U, hu, rfl⟩ := isOpen_induced_iff.mp hw
    obtain ⟨q, hq, hc, he⟩ := _root_.mem_closure_iff.mp (hd p.2) _ hu hp
    obtain ⟨T, ht⟩ := eventually_atTop.mp he
    obtain ⟨m, hm⟩ := exists_nat_gt T
    obtain ⟨n, hn, hnr⟩ := hA.exists_gt (max r m)
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast ((le_max_right _ _).trans hnr.le : m ≤ n)
    exact ⟨⟨q, hc⟩, hq, n, (le_max_left _ _).trans hnr.le, hn,
      fun t h => ht t (hm.le.trans (hmn.trans h.1))⟩

end Signals

theorem residual_visits (hv : IsOpen V)
    (hd : closure S.oscillatory ⊆ closure (closure S.oscillatory ∩ eventuallyIn S V))
    (hA : A.Infinite) (F : ℕ → ℝ) :
    ∀ᶠ p : Edge S in residual (Edge S), visits S p.1 V A F :=
  residual_signal_visits (z := trajectory S) (X := closure S.oscillatory)
    (continuous_trajectory S) hv hd hA F

include g H in
lemma dense_of_parabolicAt (hA : A.Infinite)
    (h : ∀ n ∈ A, parabolicAt S n ⊆ eventuallyIn S V) :
    closure S.oscillatory ⊆ closure (closure S.oscillatory ∩ eventuallyIn S V) := by
  intro p hp
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (all_late_counts g H hp hu)
  obtain ⟨n, hn, hl⟩ := hA.exists_gt N
  obtain ⟨q, hq, he⟩ := (hN n hl.le).1
  exact ⟨q, hq, parabolicAt_subset_closure_oscillatory g H he, h n hn he⟩

def upperEnd (R ε : ℝ) : Set (ℝ × ℝ) := Ioi R ×ˢ Ioo (-ε) ε
def lowerEnd (R ε : ℝ) : Set (ℝ × ℝ) := Iio (-R) ×ˢ Ioo (-ε) ε
def core (R : ℝ) : Set (ℝ × ℝ) := Ioo (-R) R ×ˢ Ioo (-R) R

include g H in
lemma upper_dense (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    closure S.oscillatory ⊆ closure (closure S.oscillatory ∩ eventuallyIn S (upperEnd R ε)) := by
  refine dense_of_parabolicAt g H even_infinite fun n hn q hq => ?_
  have hz : Tendsto (S.Z q) atTop atTop := mem_up_of_even hq.1 hn
  have hw : Tendsto (S.W q) atTop (𝓝 0) := zeroSpeed_of_parabolicAt hq
  exact (hz.eventually (eventually_gt_atTop R)).and
    (hw.eventually (Ioo_mem_nhds (neg_neg_of_pos hε) hε))

include g H in
lemma lower_dense (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    closure S.oscillatory ⊆ closure (closure S.oscillatory ∩ eventuallyIn S (lowerEnd R ε)) := by
  refine dense_of_parabolicAt g H odd_infinite fun n hn q hq => ?_
  have hz : Tendsto (S.Z q) atTop atBot := mem_down_of_odd hq.1 hn
  have hw : Tendsto (S.W q) atTop (𝓝 0) := zeroSpeed_of_parabolicAt hq
  exact (hz.eventually (eventually_lt_atBot (-R))).and
    (hw.eventually (Ioo_mem_nhds (neg_neg_of_pos hε) hε))

def speedCap (S : System) (C : ℝ) := 1 / √S.m + 1 + 1 / S.m * C
def boxRadius (S : System) (C : ℝ) := max (speedCap S C) (speedCap S C * C) + 1

lemma core_of_flight_bound (hr : ∀ n, Returns S.Z (S.land^[n] p)) {C : ℝ}
    (ht : ∀ᶠ n in atTop, returnTime S.Z (S.land^[n] p) ≤ C) :
    p ∈ eventuallyIn S (core (boxRadius S C)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  change ∀ᶠ t in atTop, trajectory S p t ∈ core (boxRadius S C)
  filter_upwards [eventually_ge_atTop ((S.land^[N] p).1.1 - p.1.1)] with t htime
  obtain ⟨n, hn, ht, ht'⟩ := exists_flight hr N htime
  rw [iterate_date (hr n)] at ht'
  let s := t - ((S.land^[n] p).1.1 - p.1.1)
  have hs : 0 ≤ s := sub_nonneg.mpr ht
  have hsC : |s| ≤ C := by
    rw [abs_of_nonneg hs]
    exact le_trans (by unfold s; linarith) (hN n hn)
  have hc : 0 ≤ C := hs.trans (le_trans (le_abs_self _) hsC)
  have hw : |S.W (S.land^[n] p) 0| + 1 / S.m * |s| ≤ speedCap S C := by
    rw [W_zero, abs_of_pos (S.land^[n] p).2]
    exact add_le_add (speed_le_of_returns (hr n))
      (mul_le_mul_of_nonneg_left hsC (by have := S.m_pos; positivity))
  have hz := (S.motion (S.land^[n] p)).abs_height_sub_le s
  rw [Z_zero, sub_zero] at hz
  have hzt : |S.Z p t| ≤ speedCap S C * C := by
    have e := abs_Z_after_iterate (n := n) (fun i _ => hr i) s
    rw [show (S.land^[n] p).1.1 - p.1.1 + s = t by unfold s; ring] at e
    rw [e]
    exact hz.trans (mul_le_mul hw hsC (abs_nonneg _) (by
      unfold speedCap
      have := S.m_pos
      positivity))
  have hwt : |S.W p t| ≤ speedCap S C := by
    rw [abs_W_after (show p ∈ through S n from fun i _ => hr i)]
    exact ((S.motion (S.land^[n] p)).abs_speed_le (r := s) le_rfl).trans hw
  exact ⟨abs_lt.mp (hzt.trans_lt (by unfold boxRadius; linarith [le_max_right (speedCap S C) (speedCap S C * C)])),
    abs_lt.mp (hwt.trans_lt (by unfold boxRadius; linarith [le_max_left (speedCap S C) (speedCap S C * C)]))⟩

include g H in
theorem exists_dense_core :
    ∃ R > 0, closure S.oscillatory ⊆ closure (closure S.oscillatory ∩ eventuallyIn S (core R)) := by
  obtain ⟨d, hd, hd'⟩ := exists_allowed g 0
  let C := 2 * π * d + (g.β - g.α)
  have hC : 0 < C := by unfold C; linarith [g.lt]
  have hR : 0 < boxRadius S C := by
    unfold boxRadius speedCap
    have := S.m_pos
    positivity
  refine ⟨boxRadius S C, hR, fun p hp => ?_⟩
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨n, hn⟩ := (accessible_all_late g H hp hu).exists
  obtain ⟨k, hk⟩ := (hn 0).exists
  obtain ⟨q, hq, hc, hr, _, h⟩ := infinite_realization g H hk (fun _ => d) (fun _ => hd)
  refine ⟨q, hq, hc, core_of_flight_bound hr (C := C) ?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (h i).2.2.2.le

lemma signalVisits_mono {u : ℝ → ℝ × ℝ} {W : Set (ℝ × ℝ)} {F : ℕ → ℝ}
    (h : signalVisits u V A F) (hv : V ⊆ W) : signalVisits u W A F :=
  h.mono fun _ hn => ⟨hn.1, fun _ ht => hv (hn.2 _ ht)⟩

/-- All three regimes, in the original elapsed-time parameter. -/
def signalRegimes (u : ℝ → ℝ × ℝ) (C : ℝ) (A : Set ℕ) (F : ℕ → ℝ) : Prop :=
  signalVisits u (core C) A F ∧
  ∀ R ε : ℝ, 0 < ε → signalVisits u (upperEnd R ε) A F ∧ signalVisits u (lowerEnd R ε) A F

def regimes (S : System) (p : Start) (C : ℝ) (A : Set ℕ) (F : ℕ → ℝ) : Prop :=
  signalRegimes (trajectory S p) C A F

theorem residual_signal_ends {Y : Type*} [TopologicalSpace Y] {X : Set Y} {z : Y → ℝ → ℝ × ℝ}
    (hz : Continuous (fun q : Y × ℝ => z q.1 q.2))
    (hu : ∀ R δ : ℝ, 0 < δ → denseRegime z X (upperEnd R δ))
    (hl : ∀ R δ : ℝ, 0 < δ → denseRegime z X (lowerEnd R δ))
    (hA : A.Infinite) (F : ℕ → ℝ) :
    ∀ᶠ p : X in residual X, ∀ R ε : ℝ, 0 < ε →
      signalVisits (z p.1) (upperEnd R ε) A F ∧ signalVisits (z p.1) (lowerEnd R ε) A F := by
  let δ : ℕ → ℝ := fun i => ((i : ℝ)+1)⁻¹
  have hd (i : ℕ) : 0 < δ i := by unfold δ; positivity
  have hi : ∀ᶠ p : X in residual X, ∀ i : ℕ,
      signalVisits (z p.1) (upperEnd i (δ i)) A F ∧ signalVisits (z p.1) (lowerEnd i (δ i)) A F := by
    refine eventually_countable_forall.mpr fun i => ?_
    exact (residual_signal_visits hz (isOpen_Ioi.prod isOpen_Ioo) (hu i _ (hd i)) hA F).and
      (residual_signal_visits hz (isOpen_Iio.prod isOpen_Ioo) (hl i _ (hd i)) hA F)
  filter_upwards [hi] with p hp
  intro R ε hε
  obtain ⟨i, h⟩ := exists_nat_gt (max R ε⁻¹)
  have hr : R < i := (le_max_left _ _).trans_lt h
  have he : δ i < ε := (inv_lt_comm₀ (by positivity) hε).mpr
    (by linarith [(le_max_right _ _).trans_lt h])
  constructor
  · refine signalVisits_mono (hp i).1 fun x hx => ?_
    exact ⟨hr.trans hx.1, (neg_lt_neg he).trans hx.2.1, hx.2.2.trans he⟩
  · refine signalVisits_mono (hp i).2 fun x hx => ?_
    exact ⟨hx.1.trans (neg_lt_neg hr), (neg_lt_neg he).trans hx.2.1, hx.2.2.trans he⟩

include g H in
theorem residual_ends (hA : A.Infinite) (F : ℕ → ℝ) :
    ∀ᶠ p : Edge S in residual (Edge S), ∀ R ε : ℝ, 0 < ε →
      visits S p.1 (upperEnd R ε) A F ∧ visits S p.1 (lowerEnd R ε) A F :=
  residual_signal_ends (z := trajectory S) (X := closure S.oscillatory) (continuous_trajectory S)
    (fun R _ => upper_dense g H R) (fun R _ => lower_dense g H R) hA F

include g H in
/-- Fix *any* countably many sparse schedules and window endpoints.
The bound C is independent of every schedule, endpoint and launch.
Each of the three conclusions uses its own infinite subsequence. -/
theorem residual_regimes :
    ∃ C > 0, ∀ {ι : Type} [Countable ι] {A : ι → Set ℕ}, (∀ j, (A j).Infinite) →
      ∀ F : ι → ℕ → ℝ, ∀ᶠ p : Edge S in residual (Edge S),
        p.1 ∈ S.oscillatory ∧ ∀ j, regimes S p.1 C (A j) (F j) := by
  obtain ⟨C, hC, hc⟩ := exists_dense_core g H
  refine ⟨C, hC, ?_⟩
  intro ι _ A hA F
  refine (residual_oscillatory g H).and (eventually_countable_forall.mpr fun j => ?_)
  exact (residual_visits (isOpen_Ioo.prod isOpen_Ioo) hc (hA j) (F j)).and
    (residual_ends g H (hA j) (F j))

end ThreeBody.Sitnikov.EscapeStrata

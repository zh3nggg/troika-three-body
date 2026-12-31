import ThreeBody.SitnikovBoundary.Coding

/-!
# Baire category on the common boundary

The entry count is sampled from an arbitrary given infinite set. The
length of the word, all its symbols and the threshold for the entry
flight may depend on the sampled count.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

variable (g : S.Gates) (H : S.Symmetric)

/-- The boundary with its own relative topology. -/
abbrev Edge (S : System) := ↥(closure S.oscillatory)

theorem baire_edge (S : System) : BaireSpace (Edge S) := by
  let : TopologicalSpace.IsCompletelyMetrizableSpace Start :=
    (isOpen_lt continuous_const continuous_snd :
      IsOpen {p : ℝ × ℝ | 0 < p.2}).isCompletelyMetrizableSpace
  let : TopologicalSpace.IsCompletelyMetrizableSpace (Edge S) :=
    isClosed_closure.isCompletelyMetrizableSpace
  infer_instance

lemma isOpen_symbol (d : ℤ) : IsOpen (symbol g d) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  filter_upwards [S.launch.isOpen_returns.mem_nhds hp.1,
    (S.launch.continuousAt_returnTime hp.1).eventually (isOpen_Ioo.mem_nhds hp.2)]
    with q hq hq' using ⟨hq, hq'⟩

lemma word_succ_iff {d : ℕ → ℤ} :
    p ∈ word g d (n+1) ↔ p ∈ symbol g (d 0) ∧ S.land p ∈ word g (fun i => d (i+1)) n := by
  constructor
  · intro h
    exact ⟨h 0 n.zero_lt_succ, fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h, h'⟩ i hi
    cases i with
    | zero => exact h
    | succ i => exact h' i (Nat.lt_of_succ_lt_succ hi)

lemma isOpen_word (d : ℕ → ℤ) (ℓ : ℕ) : IsOpen (word g d ℓ) := by
  induction ℓ generalizing d with
  | zero =>
    exact isOpen_iff_mem_nhds.mpr fun _ _ =>
      Eventually.of_forall fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)
  | succ ℓ ih =>
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    obtain ⟨hs, hw⟩ := (word_succ_iff g).mp hp
    filter_upwards [(isOpen_symbol g _).mem_nhds hs,
      (continuousAt_land hs.1).eventually ((ih _).mem_nhds hw)] with q hq hq'
      using (word_succ_iff g).mpr ⟨hq, hq'⟩

/-- A successful long flight at index n followed by a prescribed finite word. -/
def block (g : S.Gates) (n : ℕ) (T : ℝ) (d : ℕ → ℤ) (ℓ : ℕ) : Set Start :=
  {p | p ∈ through S (n+1) ∧ T < returnTime S.Z (S.land^[n] p) ∧
    S.land^[n+1] p ∈ word g d ℓ}

lemma isOpen_block (n : ℕ) (T : ℝ) (d : ℕ → ℤ) (ℓ : ℕ) :
    IsOpen (block g n T d ℓ) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨hn, hr⟩ := through_succ_iff.mp hp.1
  have hc : ContinuousAt (fun q => returnTime S.Z (S.land^[n] q)) p :=
    (S.launch.continuousAt_returnTime hr).comp (continuousAt_iterate_land hn)
  filter_upwards [(isOpen_through _ _).mem_nhds hp.1,
    hc.eventually (lt_mem_nhds hp.2.1), (continuousAt_iterate_land hp.1).eventually
      ((isOpen_word g d ℓ).mem_nhds hp.2.2)]
    with q hq hq' hq'' using ⟨hq, hq', hq''⟩

include H in
lemma dense_block {A : Set ℕ} (hA : A.Infinite) (T : ℕ → ℝ) (d : ℕ → ℕ → ℤ)
    (hd : ∀ n i, allowed g (d n i)) (L : ℕ → ℕ) (r : ℕ) :
    Dense {p : Edge S | ∃ n ≥ r, n ∈ A ∧ p.1 ∈ block g n (T n) (d n) (L n)} := by
  intro p
  apply _root_.mem_closure_iff.mpr
  intro U hu hp
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (accessible_all_late g H p.2 (hv.mem_nhds hp))
  obtain ⟨n, hn, hnr⟩ := hA.exists_gt (max N r)
  obtain ⟨k, hk⟩ := (hN n ((le_max_left _ _).trans hnr.le) (T n)).exists
  obtain ⟨q, hq, hc, hr, ht, hs⟩ := infinite_realization g H hk (d n) (hd n)
  refine ⟨⟨q, hc⟩, hq, n, (le_max_right _ _).trans hnr.le, hn, fun i _ => hr i, ht, ?_⟩
  intro j _
  change S.land^[j] (S.land^[n+1] q) ∈ _
  rw [← Function.iterate_add_apply, add_comm]
  exact (hs j).2

include H in
theorem residual_blocks {A : Set ℕ} (hA : A.Infinite) (T : ℕ → ℝ) (d : ℕ → ℕ → ℤ)
    (hd : ∀ n i, allowed g (d n i)) (L : ℕ → ℕ) :
    ∀ᶠ p : Edge S in residual (Edge S),
      ∃ᶠ n in atTop, n ∈ A ∧ p.1 ∈ block g n (T n) (d n) (L n) := by
  simp only [frequently_atTop]
  refine eventually_countable_forall.mpr fun r =>
    residual_of_dense_open ?_ (dense_block g H hA T d hd L r)
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨n, hn, ha, hp⟩
  filter_upwards [(continuous_subtypeVal (p := fun p => p ∈ closure S.oscillatory)).continuousAt.eventually
    ((isOpen_block g _ _ _ _).mem_nhds hp)] with q hq using ⟨n, hn, ha, hq⟩

include g H in
theorem residual_oscillatory :
    ∀ᶠ p : Edge S in residual (Edge S), p.1 ∈ S.oscillatory := by
  obtain ⟨d, hd, _⟩ := exists_allowed g 0
  filter_upwards [residual_blocks g H Set.infinite_univ (fun n => (n : ℝ))
    (fun _ _ => d) (fun _ _ => hd) (fun _ => 0)] with p hp
  refine ⟨fun i => ?_, fun T => ?_⟩
  · obtain ⟨n, hn, _, h⟩ := frequently_atTop.mp hp i
    exact h.1 i (Nat.lt_succ_of_le hn)
  · obtain ⟨m, hm⟩ := exists_nat_gt T
    refine frequently_atTop.mpr fun k => ?_
    obtain ⟨n, hn, _, h⟩ := frequently_atTop.mp hp (max k m)
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast ((le_max_right _ _).trans hn : m ≤ n)
    exact ⟨n, (le_max_left _ _).trans hn, hm.le.trans (hmn.trans h.2.1.le)⟩

include H in
/-- Countably many schedules are realized simultaneously, each infinitely
often, on a relatively residual subset of the boundary. -/
theorem residual_schedules {ι : Type*} [Countable ι]
    {A : ι → Set ℕ} (hA : ∀ j, (A j).Infinite)
    (T : ι → ℕ → ℝ) (d : ι → ℕ → ℕ → ℤ) (hd : ∀ j n i, allowed g (d j n i))
    (L : ι → ℕ → ℕ) :
    ∀ᶠ p : Edge S in residual (Edge S), p.1 ∈ S.oscillatory ∧
      ∀ j, ∃ᶠ n in atTop, n ∈ A j ∧ p.1 ∈ block g n (T j n) (d j n) (L j n) :=
  (residual_oscillatory g H).and (eventually_countable_forall.mpr fun j =>
    residual_blocks g H (hA j) (T j) (d j) (hd j) (L j))

include H in
theorem dense_schedules {ι : Type*} [Countable ι]
    {A : ι → Set ℕ} (hA : ∀ j, (A j).Infinite)
    (T : ι → ℕ → ℝ) (d : ι → ℕ → ℕ → ℤ) (hd : ∀ j n i, allowed g (d j n i))
    (L : ι → ℕ → ℕ) :
    Dense {p : Edge S | p.1 ∈ S.oscillatory ∧
      ∀ j, ∃ᶠ n in atTop, n ∈ A j ∧ p.1 ∈ block g n (T j n) (d j n) (L j n)} := by
  let := baire_edge S
  exact dense_of_mem_residual (residual_schedules g H hA T d hd L)

end ThreeBody.Sitnikov.EscapeStrata

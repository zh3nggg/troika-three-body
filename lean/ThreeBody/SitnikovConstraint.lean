import ThreeBody.SitnikovConstraintDeep

/-!
# The constraint theorem for the Sitnikov problem

A launch is *oscillatory* if it comes back for ever, after flights whose durations are unbounded.
Every oscillatory launch is a limit of launches that come back only finitely often.

The proof: otherwise a connected open set `K` of launches never escapes.  Landing at the phase
`α` is followed by a short flight, and landing at the phase `β` after a long flight is followed by
an escape.  So whenever one launch of `K` makes a very long flight, all of `K` makes a long flight
at the same time, and at some date all of `K` is in the air.  The states in long flights fill
little area, while by Liouville's theorem the area of `K` does not change.
-/

open Set Filter Topology Real MeasureTheory

namespace ThreeBody.Sitnikov

namespace System

variable (S : System)

/-- Launches whose orbit stops coming back after finitely many returns. -/
def escaping : Set Start := {p | ∃ n, ¬ Returns S.Z (S.land^[n] p)}

/-- Launches that come back for ever, after flights of unbounded duration. -/
def oscillatory : Set Start :=
  {p | (∀ n, Returns S.Z (S.land^[n] p)) ∧
    ∀ T, ∃ᶠ n in atTop, T ≤ returnTime S.Z (S.land^[n] p)}

variable {S}

lemma iterate_date {p : Start} {n : ℕ} (h : Returns S.Z (S.land^[n] p)) :
    (S.land^[n + 1] p).1.1 = (S.land^[n] p).1.1 + returnTime S.Z (S.land^[n] p) := by
  rw [Function.iterate_succ_apply', land_date h]

lemma continuousAt_iterate_land {p : Start} {n : ℕ} (h : ∀ i < n, Returns S.Z (S.land^[i] p)) :
    ContinuousAt (S.land^[n]) p := by
  induction n with
  | zero => exact continuousAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (continuousAt_land (h n n.lt_succ_self)).comp (ih fun i hi => h i (hi.trans n.lt_succ_self))

/-- The motion after the `n`-th crossing is the `n`-th launch, up to a sign. -/
lemma state_iterate {p : Start} {n : ℕ} (h : ∀ i < n, Returns S.Z (S.land^[i] p)) (s : ℝ) :
    S.state p.1.1 (0, p.1.2) ((S.land^[n] p).1.1 - p.1.1 + s)
      = ((-1) ^ n * S.Z (S.land^[n] p) s, (-1) ^ n * S.W (S.land^[n] p) s) := by
  induction n generalizing s with
  | zero => simp [state_start]
  | succ n ih =>
    have hn := h n n.lt_succ_self
    have h2 : (S.land^[n + 1] p).1.1 - p.1.1 + s
        = (S.land^[n] p).1.1 - p.1.1 + (returnTime S.Z (S.land^[n] p) + s) := by
      rw [iterate_date hn]; ring
    obtain ⟨h3, h4⟩ := Z_after hn s
    rw [h2, ih (fun i hi => h i (hi.trans n.lt_succ_self)), h3, h4,
      Function.iterate_succ_apply', pow_succ]
    refine Prod.ext ?_ ?_ <;> ring

lemma speed_le_of_returns {p : Start} (h : Returns S.Z p) : p.1.2 ≤ 1 / √S.m + 1 := by
  by_contra hcon
  push Not at hcon
  refine not_returns_of_fast ?_ h
  have h1 : 0 < 1 / √S.m := by have := S.m_pos; positivity
  nlinarith

/-- The evolution does not depend on the year. -/
lemma Symmetric.state_year (H : S.Symmetric) (k : ℤ) (x : ℝ × ℝ) (s : ℝ) :
    S.state (2 * π * k) x s = S.state 0 x s := by
  have hM := S.motion_state (2 * π * k) x
  have h1 : Motion S.c 0 (fun s => (S.state (2 * π * k) x s).1)
      (fun s => (S.state (2 * π * k) x s).2) := by
    refine ⟨hM.dz, fun s => (hM.dv s).congr_deriv ?_⟩
    have : S.c (2 * π * k + s) = S.c (0 + s) := by
      rw [zero_add, add_comm, H.periodic_int]
    rw [this]
  have := state_eq_of_motion h1 s
  simpa using this.symm

variable (S)

/-- A bound for the states during the first two years of a flight that comes back. -/
noncomputable def size : ℝ := (1 / √S.m + 1 + 1 / S.m * (4 * π)) * (4 * π + 1)

variable {S}

/-- During the first two years of a long flight the state is in the set `deep`. -/
lemma mem_deep (H : S.Symmetric) {p : Start} (h : ∀ n, Returns S.Z (S.land^[n] p)) (n : ℕ)
    {N : ℤ} {T : ℝ} (hT : 0 ≤ T) (h0 : (S.land^[n] p).1.1 < 2 * π * N)
    (h1 : 2 * π * N < (S.land^[n] p).1.1 + 4 * π)
    (h2 : T + 4 * π < returnTime S.Z (S.land^[n] p)) :
    S.state p.1.1 (0, p.1.2) (2 * π * N - p.1.1) ∈ S.deep S.size T := by
  have hm := S.m_pos
  have hπ := pi_pos
  obtain ⟨-, hz, hpos, -⟩ := S.launch.spec (h n)
  have hst := state_iterate (n := n) fun i _ => h i
  have hspeed := speed_le_of_returns (h n)
  set y := S.land^[n] p with hy
  set s₁ := 2 * π * N - y.1.1 with hs₁
  have hs0 : 0 < s₁ := by linarith
  have hs4 : s₁ < 4 * π := by linarith
  have hsign : |(-1 : ℝ) ^ n| = 1 := by simp
  -- the future of the state
  have hfut : ∀ s, (S.state 0 (S.state p.1.1 (0, p.1.2) (2 * π * N - p.1.1)) s).1
      = (-1) ^ n * S.Z y (s₁ + s) := fun s => by
    have h3 := S.state_add p.1.1 (0, p.1.2) (2 * π * N - p.1.1) s
    rw [add_sub_cancel] at h3
    rw [← H.state_year N, ← h3,
      show 2 * π * N - p.1.1 + s = y.1.1 - p.1.1 + (s₁ + s) by rw [hs₁]; ring, hst]
  refine ⟨?_, fun s hs => ?_, returnTime S.Z y - s₁, by linarith, ?_⟩
  · have hM := S.motion y
    have h3 : |S.W y 0| ≤ 1 / √S.m + 1 := by
      rw [W_zero, abs_of_pos y.2]; exact hspeed
    have h4 : |s₁| ≤ 4 * π := by rw [abs_of_pos hs0]; exact hs4.le
    have h5 : |S.W y 0| + 1 / S.m * |s₁| ≤ 1 / √S.m + 1 + 1 / S.m * (4 * π) :=
      add_le_add h3 (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h6 : 0 ≤ 1 / √S.m + 1 + 1 / S.m * (4 * π) := by positivity
    have h7 : |S.W y s₁| ≤ S.size := by
      refine ((hM.abs_speed_le le_rfl).trans h5).trans ?_
      unfold size; nlinarith
    have h8 : |S.Z y s₁| ≤ S.size := by
      have h9 := hM.abs_height_sub_le s₁
      rw [Z_zero, sub_zero] at h9
      refine h9.trans ((mul_le_mul h5 h4 (abs_nonneg _) h6).trans ?_)
      unfold size; nlinarith
    rw [show 2 * π * N - p.1.1 = y.1.1 - p.1.1 + s₁ by rw [hs₁]; ring, hst, Metric.mem_closedBall,
      dist_zero_right]
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_mul, hsign, one_mul]; exact h8
    · rw [Real.norm_eq_abs, abs_mul, hsign, one_mul]; exact h7
  · rw [hfut]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (hpos _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).ne'
  · rw [hfut, add_sub_cancel, hz, mul_zero]

/-- If a connected set of launches never escapes and one of them makes a very long flight, then at
some date all of them are in long flights. -/
lemma Gates.exists_date (g : S.Gates) (H : S.Symmetric) {K : Set Start} (hK : IsPreconnected K)
    (hret : ∀ p ∈ K, ∀ n, Returns S.Z (S.land^[n] p)) {p₀ : Start} (hp₀ : p₀ ∈ K) {T : ℝ}
    (hT : 0 ≤ T) {n : ℕ} (h1 : g.threshold + 4 * π < returnTime S.Z (S.land^[n + 1] p₀))
    (h2 : T + 8 * π < returnTime S.Z (S.land^[n + 1] p₀)) :
    ∃ D : ℝ, ∀ p ∈ K, S.state p.1.1 (0, p.1.2) (D - p.1.1) ∈ S.deep S.size T := by
  have hπ := pi_pos
  have hcont (i : ℕ) : ContinuousOn (fun p => (S.land^[i] p).1.1) K := fun p hp =>
    ((by fun_prop : Continuous fun q : Start => q.1.1).continuousAt.comp
      (continuousAt_iterate_land fun j _ => hret p hp j)).continuousWithinAt
  have hflight (p : Start) (hp : p ∈ K) (i : ℕ) :
      (S.land^[i + 1] p).1.1 - (S.land^[i] p).1.1 = returnTime S.Z (S.land^[i] p) := by
    rw [iterate_date (hret p hp i)]; ring
  have key := strip_of_connected (hK.image _ ((hcont (n + 1)).prodMk (hcont (n + 2))))
    (α := g.α) (β := g.β) (θ := g.threshold) (x₀ := ((S.land^[n + 1] p₀).1.1,
      (S.land^[n + 2] p₀).1.1)) ?_ ?_ (mem_image_of_mem _ hp₀) ?_
  · -- all flights start in the year `k`
    obtain ⟨k, hk⟩ := key
    set N : ℤ := ⌊(g.α + 2 * π * (k + 2)) / (2 * π)⌋ with hN
    have hN1 : 2 * π * N ≤ g.α + 2 * π * (k + 2) := by
      have := Int.floor_le ((g.α + 2 * π * (k + 2)) / (2 * π))
      rw [le_div_iff₀ (by positivity)] at this; rw [hN]; linarith
    have hN2 : g.α + 2 * π * (k + 1) < 2 * π * N := by
      have := Int.lt_floor_add_one ((g.α + 2 * π * (k + 2)) / (2 * π))
      rw [div_lt_iff₀ (by positivity)] at this; rw [hN]; linarith
    refine ⟨2 * π * N, fun p hp => ?_⟩
    obtain ⟨⟨h3, h4⟩, h5⟩ := hk _ (mem_image_of_mem _ hp)
    simp only at h3 h4 h5
    rw [hflight p hp, hflight p₀ hp₀] at h5
    exact mem_deep H (hret p hp) (n + 1) hT (by linarith) (by linarith) (by linarith)
  · -- landing at the phase `α` is followed by a short flight
    rintro _ ⟨p, hp, rfl⟩ hθ i heq
    simp only at hθ heq
    rw [hflight p hp] at hθ
    rw [Function.iterate_succ_apply'] at hθ heq
    exact absurd (g.land_returns H (hret p hp n) i heq).2 (not_le.mpr hθ)
  · -- landing at the phase `β` after a long flight is followed by an escape
    rintro _ ⟨p, hp, rfl⟩ hθ i heq
    simp only at hθ heq
    rw [hflight p hp] at hθ
    rw [Function.iterate_succ_apply'] at heq
    refine g.land_escapes H (hret p hp (n + 1)) i heq hθ ?_
    have := hret p hp (n + 2)
    rwa [Function.iterate_succ_apply'] at this
  · simp only
    rw [hflight p₀ hp₀]; exact h1

/-- **The constraint theorem.**  Every oscillatory launch is a limit of launches that come back
only finitely often. -/
theorem Gates.oscillatory_subset_closure (g : S.Gates) (H : S.Symmetric) :
    S.oscillatory ⊆ closure S.escaping := by
  rintro p₀ ⟨-, hosc⟩
  by_contra hcon
  -- a connected neighbourhood of `p₀` that never escapes
  have : LocallyConnectedSpace Start :=
    (isOpen_lt continuous_const continuous_snd :
      IsOpen {p : ℝ × ℝ | 0 < p.2}).locallyConnectedSpace
  have hint : p₀ ∈ interior S.escapingᶜ := by rw [interior_compl]; exact hcon
  set K := connectedComponentIn (interior S.escapingᶜ) p₀ with hK
  have hKo : IsOpen K := isOpen_interior.connectedComponentIn
  have hKc : IsPreconnected K := isPreconnected_connectedComponentIn
  have hpK : p₀ ∈ K := mem_connectedComponentIn hint
  have hret : ∀ p ∈ K, ∀ n, Returns S.Z (S.land^[n] p) := fun p hp n => by
    have h1 := interior_subset (connectedComponentIn_subset _ _ hp)
    by_contra hc; exact h1 ⟨n, hc⟩
  -- a disc of states of these launches at the date of `p₀`
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (S.mem_nhds_state (hKo.mem_nhds hpK))
  set C := Metric.closedBall ((0, p₀.1.2) : ℝ × ℝ) r with hC
  have hvol : 0 < volume C := Metric.measure_closedBall_pos _ _ hr
  have key : ∀ k : ℕ, volume C ≤ volume (S.deep S.size k) := by
    intro k
    obtain ⟨n, hn, hnT⟩ := frequently_atTop'.mp
      (hosc (max (g.threshold + 4 * π) (k + 8 * π) + 1)) 0
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h1 := le_max_left (g.threshold + 4 * π) (k + 8 * π)
    have h2 := le_max_right (g.threshold + 4 * π) (k + 8 * π)
    obtain ⟨D, hD⟩ := g.exists_date H hKc hret hpK (T := k) k.cast_nonneg (n := n)
      (by linarith) (by linarith)
    refine (S.volume_le_image_state p₀.1.1 (D - p₀.1.1) (isCompact_closedBall _ _)).trans
      (measure_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, hpx⟩ := hball hx
    have h3 := S.state_add p.1.1 (0, p.1.2) (p₀.1.1 - p.1.1) (D - p₀.1.1)
    rw [hpx, add_sub_cancel, add_comm, sub_add_sub_cancel] at h3
    show S.state p₀.1.1 x (D - p₀.1.1) ∈ _
    rw [← h3]; exact hD p hp
  exact absurd (ge_of_tendsto' (S.tendsto_volume_deep S.size) key) (not_le.mpr hvol)

end System

end ThreeBody.Sitnikov

import ThreeBody.SitnikovConstraintOpen

/-!
# Oscillatory and escaping launches in terms of the motion

* `mem_oscillatory_iff`: a launch is oscillatory iff its height is unbounded and it meets the plane
  at arbitrarily late times.
* `mem_escaping_iff`: a launch is escaping iff its distance from the plane tends to infinity.
* `Gates.oscillatory_nonempty`: there are oscillatory launches.
-/

open Set Filter Topology Real MeasureTheory

namespace ThreeBody.Sitnikov

namespace System

variable {S : System}

/-- A flight is no higher than the straight line with the speed of launch. -/
lemma height_le_line {p : Start} {s : ℝ} (hs : 0 ≤ s) (hpos : ∀ r ∈ Ioo 0 s, 0 < S.Z p r) :
    S.Z p s ≤ p.1.2 * s := by
  have hM := S.motion p
  have := mono_of_deriv (f := fun r => p.1.2 * r - S.Z p r) (f' := fun r => p.1.2 * 1 - S.W p r) hs
    (fun _ _ => (((by fun_prop : Continuous fun r : ℝ => p.1.2 * r)).sub
      hM.continuous_z).continuousAt.continuousWithinAt)
    (fun r _ => ((hasDerivAt_id r).const_mul p.1.2).sub (hM.dz r)) fun r hr => ?_
  · simp only [mul_zero, Z_zero, sub_zero] at this; linarith
  · have := hM.slowing hr.1.le fun x hx => (hpos x ⟨hx.1, hx.2.trans hr.2⟩).le
    rw [W_zero] at this; linarith

/-- **Flights are not arbitrarily short.** -/
lemma lt_sq_returnTime {p : Start} (h : Returns S.Z p) :
    2 * (S.m * √S.m) < returnTime S.Z p ^ 2 := by
  obtain ⟨hτ, -, hpos, hw⟩ := S.launch.spec h
  have hM := S.motion p
  have hm := S.m_pos
  have hp := p.2
  set τ := returnTime S.Z p
  set D := S.m * √S.m with hD
  have hD0 : 0 < D := by positivity
  have key := mono_of_deriv (f := fun s => S.W p s + p.1.2 / (2 * D) * s ^ 2)
    (f' := fun s => -pull (S.c (p.1.1 + s)) (S.Z p s) + p.1.2 / (2 * D) * (2 * s)) hτ.le
    (fun _ _ => (hM.continuous_v.add (by fun_prop)).continuousAt.continuousWithinAt)
    (fun s _ => (hM.dv' s).add ((by simpa using hasDerivAt_pow 2 s :
      HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s).const_mul _)) fun s hs => ?_
  · simp only [W_zero] at key
    have h1 : p.1.2 < p.1.2 / (2 * D) * τ ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h1
    exact lt_of_mul_lt_mul_left h1 hp.le
  · have h1 := hpos s hs
    have h2 := height_le_line hs.1.le fun r hr => hpos r ⟨hr.1, hr.2.trans hs.2⟩
    have hc := S.pos (p.1.1 + s)
    have h3 : D ≤ (S.Z p s ^ 2 + S.c (p.1.1 + s)) * √(S.Z p s ^ 2 + S.c (p.1.1 + s)) := by
      have h4 : S.m ≤ S.Z p s ^ 2 + S.c (p.1.1 + s) := by
        have := S.lower (p.1.1 + s); nlinarith [sq_nonneg (S.Z p s)]
      exact mul_le_mul h4 (sqrt_le_sqrt h4) (sqrt_nonneg _) (by positivity)
    have h5 : pull (S.c (p.1.1 + s)) (S.Z p s) ≤ p.1.2 * s / D :=
      div_le_div₀ (by have := hs.1; positivity) h2 hD0 h3
    have h6 : p.1.2 / (2 * D) * (2 * s) = p.1.2 * s / D := by field_simp
    rw [h6]; linarith

/-- The dates of the crossings tend to infinity. -/
lemma tendsto_iterate_date {p : Start} (h : ∀ n, Returns S.Z (S.land^[n] p)) :
    Tendsto (fun n => (S.land^[n] p).1.1 - p.1.1) atTop atTop := by
  have hm := S.m_pos
  set θ := √(2 * (S.m * √S.m)) with hθ
  have hθ0 : 0 < θ := by positivity
  have h1 (n : ℕ) : (n : ℝ) * θ ≤ (S.land^[n] p).1.1 - p.1.1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : θ ≤ returnTime S.Z (S.land^[n] p) :=
        sqrt_le_iff.mpr ⟨(S.launch.spec (h n)).1.le, (lt_sq_returnTime (h n)).le⟩
      rw [iterate_date (h n)]; push_cast; linarith
  exact tendsto_atTop_mono h1 (tendsto_natCast_atTop_atTop.atTop_mul_const hθ0)

/-- The height after the `n`-th crossing. -/
lemma Z_after_iterate {p : Start} {n : ℕ} (h : ∀ i < n, Returns S.Z (S.land^[i] p)) (s : ℝ) :
    S.Z p ((S.land^[n] p).1.1 - p.1.1 + s) = (-1) ^ n * S.Z (S.land^[n] p) s :=
  congrArg Prod.fst (state_iterate h s)

lemma abs_Z_after_iterate {p : Start} {n : ℕ} (h : ∀ i < n, Returns S.Z (S.land^[i] p)) (s : ℝ) :
    |S.Z p ((S.land^[n] p).1.1 - p.1.1 + s)| = |S.Z (S.land^[n] p) s| := by
  rw [Z_after_iterate h, abs_mul]; simp

/-- Every late time belongs to a late flight. -/
lemma exists_flight {p : Start} (h : ∀ n, Returns S.Z (S.land^[n] p)) (N : ℕ) {t : ℝ}
    (ht : (S.land^[N] p).1.1 - p.1.1 ≤ t) : ∃ n ≥ N, (S.land^[n] p).1.1 - p.1.1 ≤ t ∧
      t < (S.land^[n + 1] p).1.1 - p.1.1 := by
  classical
  have hex : ∃ n, N ≤ n ∧ t < (S.land^[n + 1] p).1.1 - p.1.1 := by
    obtain ⟨n, h1, h2⟩ := ((eventually_ge_atTop N).and (((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_iterate_date h)).eventually (eventually_gt_atTop t))).exists
    exact ⟨n, h1, h2⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, ?_, h2⟩
  rcases h1.eq_or_lt with h3 | h3
  · rw [← h3]; exact ht
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h3)
    have h4 := Nat.find_min hex (m := j) (by omega)
    push Not at h4
    rw [hj]
    exact h4 (by omega)

/-- **A launch is oscillatory iff its height is unbounded and it meets the plane at arbitrarily
late times.** -/
theorem mem_oscillatory_iff {p : Start} : p ∈ S.oscillatory ↔
    (∀ R T, ∃ t, T ≤ t ∧ R < |S.Z p t|) ∧ ∀ T, ∃ t, T ≤ t ∧ S.Z p t = 0 := by
  constructor
  · rintro ⟨h, hosc⟩
    refine ⟨fun R T => ?_, fun T => ?_⟩
    · obtain ⟨n, hn1, hn2⟩ := ((hosc (π * √((R ^ 2 + S.M) * √(R ^ 2 + S.M)) + 1)).and_eventually
        ((tendsto_iterate_date h).eventually (eventually_ge_atTop T))).exists
      have h1 : ∃ s ∈ Ioo 0 (returnTime S.Z (S.land^[n] p)), R < S.Z (S.land^[n] p) s := by
        by_contra hcon
        push Not at hcon
        have := returnTime_le_of_bounded (h n) hcon
        linarith
      obtain ⟨s, hs, hR⟩ := h1
      refine ⟨(S.land^[n] p).1.1 - p.1.1 + s, by linarith [hs.1], ?_⟩
      rw [abs_Z_after_iterate fun i _ => h i]
      exact hR.trans_le (le_abs_self _)
    · obtain ⟨n, hn⟩ := ((tendsto_iterate_date h).eventually (eventually_ge_atTop T)).exists
      refine ⟨_, hn, ?_⟩
      have := Z_after_iterate (n := n) (fun i _ => h i) 0
      simpa using this
  · rintro ⟨hunb, hzero⟩
    have h : ∀ n, Returns S.Z (S.land^[n] p) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨n, hn⟩ := hcon
      obtain ⟨k, hk, hnk⟩ := exists_last hn
      rw [hnk] at hn
      obtain ⟨t, ht, hz⟩ := hzero ((S.land^[k] p).1.1 - p.1.1 + 1)
      have h1 := abs_Z_after_iterate hk (t - ((S.land^[k] p).1.1 - p.1.1))
      rw [add_sub_cancel, hz, abs_zero] at h1
      have h2 := pos_of_not_returns hn (s := t - ((S.land^[k] p).1.1 - p.1.1)) (by linarith)
      exact absurd (abs_eq_zero.mp h1.symm) h2.ne'
    refine ⟨h, fun T => ?_⟩
    by_contra hcon
    rw [not_frequently, eventually_atTop] at hcon
    obtain ⟨N, hN⟩ := hcon
    obtain ⟨t, ht, hR⟩ := hunb ((1 / √S.m + 1) * T) ((S.land^[N] p).1.1 - p.1.1)
    obtain ⟨n, hnN, h1, h2⟩ := exists_flight h N ht
    rw [iterate_date (h n)] at h2
    have h3 := abs_Z_after_iterate (n := n) (fun i _ => h i) (t - ((S.land^[n] p).1.1 - p.1.1))
    rw [add_sub_cancel] at h3
    obtain ⟨hτ, -, hpos, -⟩ := S.launch.spec (h n)
    have h4 := not_le.mp (hN n hnN)
    set s := t - ((S.land^[n] p).1.1 - p.1.1) with hs
    have hs0 : 0 ≤ s := by linarith
    have hsτ : s < returnTime S.Z (S.land^[n] p) := by linarith
    have h5 : S.Z (S.land^[n] p) s ≤ (S.land^[n] p).1.2 * s :=
      height_le_line hs0 fun r hr => hpos r ⟨hr.1, hr.2.trans hsτ⟩
    have h6 : 0 ≤ S.Z (S.land^[n] p) s := by
      rcases hs0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact (hpos s ⟨h0, hsτ⟩).le
    have h7 := speed_le_of_returns (h n)
    have h8 := (S.land^[n] p).2
    have h9 : (S.land^[n] p).1.2 * s ≤ (1 / √S.m + 1) * T :=
      mul_le_mul h7 (hsτ.le.trans h4.le) hs0 (h8.le.trans h7)
    rw [h3, abs_of_nonneg h6] at hR
    linarith

/-- **A launch is escaping iff its distance from the plane tends to infinity.** -/
theorem mem_escaping_iff {p : Start} :
    p ∈ S.escaping ↔ Tendsto (fun t => |S.Z p t|) atTop atTop := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk, hnk⟩ := exists_last hn
    rw [hnk] at hn
    have h1 : Tendsto (fun t => |S.Z (S.land^[k] p) (t - ((S.land^[k] p).1.1 - p.1.1))|)
        atTop atTop :=
      tendsto_abs_atTop_atTop.comp ((tendsto_height_of_not_returns hn).comp
        (tendsto_atTop_add_const_right _ _ tendsto_id))
    refine h1.congr fun t => ?_
    rw [← abs_Z_after_iterate hk, add_sub_cancel]
  · intro h
    by_contra hcon
    have hret : ∀ n, Returns S.Z (S.land^[n] p) := fun n => by
      by_contra hn; exact hcon ⟨n, hn⟩
    obtain ⟨n, hn⟩ := ((h.comp (tendsto_iterate_date hret)).eventually
      (eventually_gt_atTop 0)).exists
    have h1 := abs_Z_after_iterate (n := n) (fun i _ => hret i) 0
    simp only [add_zero, Z_zero, abs_zero] at h1
    simp only [Function.comp_apply] at hn
    linarith

/-- **There are oscillatory launches.** -/
theorem Gates.oscillatory_nonempty (g : S.Gates) (H : S.Symmetric) : S.oscillatory.Nonempty := by
  have hπ := pi_pos
  obtain ⟨K, hK⟩ := g.prescribed_returns H
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℤ, ∀ n, k (n + 1) = k n + (K + n + 1) :=
    ⟨fun n => Nat.rec 0 (fun n x => x + (K + n + 1)) n, fun _ => rfl⟩
  obtain ⟨p, hp⟩ := hK k fun n => by rw [hk]; omega
  refine ⟨p, fun n => (hp n).1, fun T => ?_⟩
  refine Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop ⌈T + (g.β - g.α)⌉₊] with n hn
  have h1 : T + (g.β - g.α) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 := iterate_date (hp n).1
  have h3 := (hp n).2.2
  have h4 := (hp (n + 1)).2.1
  rw [hk] at h4; push_cast at h4
  have h5 : (0 : ℝ) ≤ K := K.cast_nonneg
  have h6 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h7 : (1 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
  nlinarith

end System

end ThreeBody.Sitnikov

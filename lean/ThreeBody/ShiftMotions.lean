import ThreeBody.ShiftGates
import ThreeBody.SitnikovConstraintPlane
import ThreeBody.SitnikovTwoSided
import ThreeBody.SitnikovDimension

/-!
# All sixteen combinations of past and future final motions

If there are gates, then for any two of the four types hyperbolic, parabolic, bounded,
oscillatory there is a motion with the first type in the future and the second one in the past.
Only gates and the symmetry of `c` are used.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

/-- Chazy's types of final motion on the axis. -/
inductive Final
  | hyperbolic
  | parabolic
  | bounded
  | oscillatory

/-- The motion `z` with speed `v` has the given type as `t → ∞`. -/
def Final.Holds (z v : ℝ → ℝ) : Final → Prop
  | hyperbolic => Tendsto (fun t => |z t|) atTop atTop ∧ ∃ l > 0, Tendsto (fun t => |v t|) atTop (𝓝 l)
  | parabolic => Tendsto (fun t => |z t|) atTop atTop ∧ Tendsto (fun t => |v t|) atTop (𝓝 0)
  | bounded => ∃ R, ∀ᶠ t in atTop, |z t| ≤ R
  | oscillatory => (∀ R T, ∃ t, T ≤ t ∧ R < |z t|) ∧ ∀ T, ∃ t, T ≤ t ∧ z t = 0

lemma Final.Holds.shift {F : Final} {z v : ℝ → ℝ} (h : F.Holds z v) (a : ℝ) :
    F.Holds (fun t => z (t + a)) (fun t => v (t + a)) := by
  have hT : Tendsto (fun t : ℝ => t + a) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  cases F with
  | hyperbolic => exact ⟨h.1.comp hT, h.2.imp fun l hl => ⟨hl.1, hl.2.comp hT⟩⟩
  | parabolic => exact ⟨h.1.comp hT, h.2.comp hT⟩
  | bounded => exact h.imp fun R hR => hT.eventually hR
  | oscillatory =>
    refine ⟨fun R T => ?_, fun T => ?_⟩
    · obtain ⟨t, ht, h2⟩ := h.1 R (T + a)
      exact ⟨t - a, by linarith, by simpa using h2⟩
    · obtain ⟨t, ht, h2⟩ := h.2 (T + a)
      exact ⟨t - a, by linarith, by simpa using h2⟩

lemma Final.Holds.neg {F : Final} {z v : ℝ → ℝ} (h : F.Holds z v) :
    F.Holds (fun t => -z t) v := by
  cases F <;> simpa [Final.Holds] using h

namespace System

/-- Launches with a given type of future. -/
def future (S : System) : Final → Set Start
  | .hyperbolic => S.hyperbolic
  | .parabolic => {p | ¬ Returns S.Z p ∧ p ∉ S.hyperbolic}
  | .bounded => {p | (∀ n, Returns S.Z (S.land^[n] p)) ∧ ∃ C, ∀ n, returnTime S.Z (S.land^[n] p) ≤ C}
  | .oscillatory => S.oscillatory

variable {S : System}

lemma hyperbolic_of_speed_lt {p : Start} (h : S.speed p.1.1 < p.1.2) : p ∈ S.hyperbolic :=
  exists_escape_speed (p := S.orbit p.1.1) (q := p) (orbit_date _) h (not_returns_orbit _)

lemma eq_orbit_of_parabolic {p : Start} (h : p ∈ S.future .parabolic) : p = S.orbit p.1.1 := by
  refine Subtype.ext (Prod.ext (orbit_date (S := S) _).symm ?_)
  show p.1.2 = S.speed p.1.1
  refine le_antisymm (not_lt.mp fun h1 => h.2 (hyperbolic_of_speed_lt h1))
    (not_lt.mp fun h1 => h.1 (returns_of_lt_speed h1))

lemma orbit_parabolic (t : ℝ) : S.orbit t ∈ S.future .parabolic := by
  refine ⟨not_returns_orbit t, fun ⟨_, ε, hε, h⟩ => ?_⟩
  obtain ⟨s, h1, h2⟩ := ((((parabolic_orbit (S := S) t).v_lim).eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop 0)).exists
  exact absurd (h s h2) (not_le.mpr h1)

/-- The type of a launch is the type of its motion. -/
theorem holds_of_mem {F : Final} {p : Start} (h : p ∈ S.future F) : F.Holds (S.Z p) (S.W p) := by
  cases F with
  | hyperbolic =>
    obtain ⟨hp, ε, hε, hv⟩ := h
    refine ⟨tendsto_abs_atTop_atTop.comp (tendsto_height_of_not_returns hp), ?_⟩
    -- the speed decreases, so it has a limit
    have hanti : Antitone fun s => S.W p (max s 0) := fun a b hab =>
      (S.motion p).slowing (max_le_max_right 0 hab) fun x hx =>
        nonneg_of_not_returns hp ((le_max_right _ _).trans hx.1.le)
    have hbdd : BddBelow (range fun s => S.W p (max s 0)) :=
      ⟨ε, by rintro _ ⟨s, rfl⟩; exact hv _ (le_max_right _ _)⟩
    have h1 := tendsto_atTop_ciInf hanti hbdd
    have h2 : ε ≤ ⨅ s, S.W p (max s 0) := le_ciInf fun s => hv _ (le_max_right _ _)
    refine ⟨_, hε.trans_le h2, h1.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [max_eq_left hs, abs_of_pos (hε.trans_le (hv s hs))]
  | parabolic =>
    rw [eq_orbit_of_parabolic h]
    have hP := parabolic_orbit (S := S) p.1.1
    exact ⟨tendsto_abs_atTop_atTop.comp hP.z_lim, by simpa using hP.v_lim.abs⟩
  | bounded =>
    obtain ⟨hret, C, hC⟩ := h
    refine ⟨(1 / √S.m + 1) * C, ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨n, -, h1, h2⟩ := exists_flight hret 0 (t := t) (by simpa using ht)
    rw [iterate_date (hret n)] at h2
    set q := S.land^[n] p with hq
    set s := t - (q.1.1 - p.1.1) with hs
    have h3 := abs_Z_after_iterate (p := p) (n := n) (fun i _ => hret i) s
    rw [hs, add_sub_cancel, ← hs, ← hq] at h3
    have hs0 : 0 ≤ s := sub_nonneg.mpr h1
    have hsτ : s < returnTime S.Z q := by rw [hs]; linarith
    have hpos := (S.launch.spec (hret n)).2.2.1
    rw [← hq] at hpos
    have h4 := height_le_line (p := q) hs0 fun r hr => hpos r ⟨hr.1, hr.2.trans hsτ⟩
    have h5 : 0 ≤ S.Z q s := by
      rcases hs0.eq_or_lt with h6 | h6
      · rw [← h6, Z_zero]
      · exact (hpos s ⟨h6, hsτ⟩).le
    rw [h3, abs_of_nonneg h5]
    exact h4.trans (mul_le_mul (speed_le_of_returns (hret n)) (hsτ.le.trans (hC n)) hs0
      (by have := S.m_pos; positivity))
  | oscillatory => exact mem_oscillatory_iff.mp h

/-- The motion run backwards is the reversed launch. -/
lemma Symmetric.Z_rev (H : S.Symmetric) (p : Start) (s : ℝ) :
    S.Z p (-s) = -S.Z (rev p) s ∧ S.W p (-s) = S.W (rev p) s := by
  have hM := S.motion p
  have h : Motion S.c (-p.1.1) (fun s => -S.Z p (-s)) (fun s => S.W p (-s)) := by
    refine ⟨fun s => ?_, fun s => ?_⟩
    · exact ((hM.dz (-s)).comp s (hasDerivAt_neg s)).neg.congr_deriv (by ring)
    · refine ((hM.dv (-s)).comp s (hasDerivAt_neg s)).congr_deriv ?_
      have : S.c (-p.1.1 + s) = S.c (p.1.1 + -s) := by rw [← H.even]; congr 1; ring
      rw [this, neg_sq]; ring
  obtain ⟨h1, h2⟩ := eq_Z h (by simp) (p := rev p) rfl (by simp [rev]) s
  exact ⟨by linarith, h2⟩

/-- From launches to motions defined for all times. -/
theorem Symmetric.exists_motion (H : S.Symmetric) {F G : Final} {p : Start} (hF : p ∈ S.future F)
    (hG : rev p ∈ S.future G) : ∃ z v, Motion S.c 0 z v ∧ F.Holds z v ∧
      G.Holds (fun t => z (-t)) (fun t => v (-t)) := by
  refine ⟨_, _, motion_date p, (holds_of_mem hF).shift (-p.1.1), ?_⟩
  have h := ((holds_of_mem hG).shift p.1.1).neg
  have h1 : ∀ t, S.Z p (-t - p.1.1) = -S.Z (rev p) (t + p.1.1) := fun t => by
    rw [← (H.Z_rev p _).1]; congr 1; ring
  have h2 : ∀ t, S.W p (-t - p.1.1) = S.W (rev p) (t + p.1.1) := fun t => by
    rw [← (H.Z_rev p _).2]; congr 1; ring
  simpa only [h1, h2] using h

namespace Gates

variable (g : S.Gates)

lemma date_flight {k : ℕ → ℤ} {p : Start} (h : ∀ n, Returns S.Z (S.land^[n] p) ∧
    (S.land^[n] p).1.1 ∈ g.year (k n)) (n : ℕ) :
    |returnTime S.Z (S.land^[n] p) - 2 * π * (k (n + 1) - k n)| ≤ g.β - g.α := by
  have h1 := iterate_date (h n).1
  have h2 := (h n).2
  have h3 := (h (n + 1)).2
  rw [h1] at h3
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- Bounded gaps give a bounded future. -/
lemma mem_bounded {k : ℕ → ℤ} {p : Start} (h : ∀ n, Returns S.Z (S.land^[n] p) ∧
    (S.land^[n] p).1.1 ∈ g.year (k n)) {K : ℕ} (hk : ∀ n, k (n + 1) = k n + K) :
    p ∈ S.future .bounded := by
  refine ⟨fun n => (h n).1, 2 * π * K + (g.β - g.α), fun n => ?_⟩
  have h1 := (abs_le.mp (g.date_flight h n)).2
  rw [hk] at h1; push_cast at h1
  linarith

/-- Gaps that grow give an oscillatory future. -/
lemma mem_oscillatory {k : ℕ → ℤ} {p : Start} (h : ∀ n, Returns S.Z (S.land^[n] p) ∧
    (S.land^[n] p).1.1 ∈ g.year (k n)) {K : ℕ} (hk : ∀ n : ℕ, k (n + 1) = k n + (K + n)) :
    p ∈ S.future .oscillatory := by
  refine ⟨fun n => (h n).1, fun T => Eventually.frequently ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((T + (g.β - g.α)) / (2 * π))
  rw [div_le_iff₀ two_pi_pos] at hN
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 := (abs_le.mp (g.date_flight h n)).1
  rw [hk] at h1; push_cast at h1
  have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (0 : ℝ) ≤ K := K.cast_nonneg
  have := two_pi_pos
  nlinarith

/-- The two types of future that sequences of years can produce, with a sequence for each. -/
lemma exists_sequence (K : ℕ) {F : Final} (hF : F = .bounded ∨ F = .oscillatory) :
    ∃ a : ℕ → ℤ, a 0 = 0 ∧ (∀ n, a n + K ≤ a (n + 1)) ∧ ∀ (j : ℤ) (p : Start),
      (∀ n, Returns S.Z (S.land^[n] p) ∧ (S.land^[n] p).1.1 ∈ g.year (a n + j)) →
        p ∈ S.future F := by
  rcases hF with rfl | rfl
  · exact ⟨fun n => n * K, by simp, fun n => by push_cast; linarith, fun j p h =>
      g.mem_bounded (K := K) h fun n => by push_cast; ring⟩
  · obtain ⟨a, h0, ha⟩ : ∃ a : ℕ → ℤ, a 0 = 0 ∧ ∀ n : ℕ, a (n + 1) = a n + (K + n) :=
      ⟨fun n => Nat.rec 0 (fun n x => x + (K + n)) n, rfl, fun _ => rfl⟩
    exact ⟨a, h0, fun n => by rw [ha]; omega, fun j p h =>
      g.mem_oscillatory (K := K) h fun n => by rw [ha]; ring⟩

/-- A two-sided orbit seen backwards. -/
lemma backwards (H : S.Symmetric) {x : ℤ → Start} {k : ℤ → ℤ} (h : ∀ n, Returns S.Z (x n) ∧
    S.land (x n) = x (n + 1) ∧ (x n).1.1 ∈ g.year (k n)) (n : ℕ) :
    S.land^[n] (rev (x 0)) = rev (x (-n)) ∧ Returns S.Z (rev (x (-n))) ∧
      (rev (x (-n))).1.1 ∈ g.year (-k (-n) + -g.j) := by
  have h1 : ∀ m : ℤ, Returns S.Z (rev (x m)) ∧ S.land (rev (x m)) = rev (x (m - 1)) := fun m => by
    have h2 := H.land_rev_land (h (m - 1)).1
    rwa [(h (m - 1)).2.1, sub_add_cancel] at h2
  refine ⟨?_, (h1 _).1, ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, (h1 _).2]
      congr 2; push_cast; ring
  · have h2 := (h (-n)).2.2
    have h3 := g.opposite
    show -(x (-n)).1.1 ∈ _
    refine ⟨?_, ?_⟩
    · have := h2.2; push_cast; linarith
    · have := h2.1; push_cast; linarith

/-- Gluing a past and a future sequence. -/
lemma exists_glued {K : ℕ} {a b : ℕ → ℤ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : ∀ n, a n + K ≤ a (n + 1)) (hb : ∀ n, b n + K ≤ b (n + 1)) :
    ∃ k : ℤ → ℤ, (∀ n, k n + K ≤ k (n + 1)) ∧ (∀ n : ℕ, k n = a n) ∧ ∀ n : ℕ, k (-n) = -b n := by
  refine ⟨fun n => match n with
    | Int.ofNat i => a i
    | Int.negSucc i => -b (i + 1), fun n => ?_, fun n => rfl, fun n => ?_⟩
  · match n with
    | Int.ofNat i => exact ha i
    | Int.negSucc 0 =>
      show -b 1 + (K : ℤ) ≤ a 0
      have := hb 0
      rw [zero_add] at this
      omega
    | Int.negSucc (i + 1) =>
      show -b (i + 1 + 1) + (K : ℤ) ≤ -b (i + 1)
      have := hb (i + 1); omega
  · match n with
    | 0 => show a 0 = -b 0; omega
    | n + 1 => rfl

include g in
/-- **Bounded and oscillatory**, in any combination. -/
theorem exists_recurrent (H : S.Symmetric) {F G : Final} (hF : F = .bounded ∨ F = .oscillatory)
    (hG : G = .bounded ∨ G = .oscillatory) : ∃ p, p ∈ S.future F ∧ rev p ∈ S.future G := by
  obtain ⟨K, hK⟩ := g.prescribed_two_sided H
  obtain ⟨a, ha0, ha, haF⟩ := g.exists_sequence K hF
  obtain ⟨b, hb0, hb, hbG⟩ := g.exists_sequence K hG
  obtain ⟨k, hk, hka, hkb⟩ := exists_glued ha0 hb0 ha hb
  obtain ⟨x, hx⟩ := hK k hk
  have h1 : ∀ n : ℕ, S.land^[n] (x 0) = x n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, (hx n).2.1]; push_cast; rfl
  refine ⟨x 0, haF 0 _ fun n => ?_, hbG (-g.j) _ fun n => ?_⟩
  · rw [h1, add_zero, ← hka]; exact ⟨(hx n).1, (hx n).2.2⟩
  · obtain ⟨h2, h3, h4⟩ := g.backwards H hx n
    rw [h2]
    rw [hkb, neg_neg] at h4
    exact ⟨h3, h4⟩

include g in
/-- **Parabolic future, bounded or oscillatory past.**  Let the first flight get longer and
longer and pass to the limit. -/
theorem exists_parabolic_recurrent (H : S.Symmetric) {G : Final}
    (hG : G = .bounded ∨ G = .oscillatory) :
    ∃ p, p ∈ S.future .parabolic ∧ rev p ∈ S.future G := by
  have hπ := two_pi_pos
  obtain ⟨K₁, hK₁⟩ := g.prescribed_two_sided H
  obtain ⟨w, hw, C, hslow⟩ := exists_slow H
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt ((C + (g.β - g.α)) / (2 * π))
  rw [div_lt_iff₀ hπ] at hK₂
  set K := max K₁ K₂ with hKdef
  have hKK₁ : (K₁ : ℤ) ≤ K := by exact_mod_cast le_max_left _ _
  have hKK₂ : (K₂ : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
  obtain ⟨b, hb0, hb, hbG⟩ := g.exists_sequence K hG
  -- orbits whose first flight lasts about `K + i` years
  have h1 (i : ℕ) : ∃ p : Start, Returns S.Z p ∧ 2 * π * i - (g.β - g.α) ≤ returnTime S.Z p ∧
      ∀ n, Returns S.Z (S.land^[n] (rev p)) ∧
        (S.land^[n] (rev p)).1.1 ∈ g.year (b n + -g.j) := by
    obtain ⟨k, hk, hka, hkb⟩ := exists_glued (K := K) (a := fun n => if n = 0 then 0 else i + n * K)
      (b := b) (by simp) hb0 (fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp only [hn.ne', ite_false, Nat.succ_ne_zero]; push_cast; linarith) hb
    obtain ⟨x, hx⟩ := hK₁ k fun n => by have := hk n; omega
    refine ⟨x 0, (hx 0).1, ?_, fun n => ?_⟩
    · have h2 := land_date (hx 0).1
      rw [(hx 0).2.1] at h2
      have h3 := (hx 0).2.2
      have h4 := (hx (0 + 1)).2.2
      have h5 : k 0 = 0 := by simpa using hka 0
      have h6 : k (0 + 1) = i + K := by simpa using hka 1
      rw [h5] at h3; rw [h6, h2] at h4
      have h7 := h3.2; have h8 := h4.1
      push_cast at h7 h8
      have h9 : (0 : ℝ) ≤ 2 * π * K := by positivity
      linarith
    · obtain ⟨h2, h3, h4⟩ := g.backwards H hx n
      rw [h2]
      rw [hkb, neg_neg] at h4
      exact ⟨h3, h4⟩
  choose p hp1 hp2 hp3 using h1
  -- a convergent subsequence
  have hbox : ∀ i, rev (p i) ∈ {q : Start | q.1 ∈ g.year (b 0 + -g.j) ×ˢ Icc w (1 / √S.m + 1)} := by
    intro i
    have h2 := hp3 i 0
    simp only [Function.iterate_zero, id_eq] at h2
    refine ⟨h2.2, ?_, speed_le_of_returns h2.1⟩
    by_contra hcon
    have h3 := (hslow (rev (p i)) (not_le.mp hcon).le).2
    have h4 := (abs_le.mp (g.date_flight (k := fun n => b n + -g.j) (hp3 i) 0)).1
    simp only [Function.iterate_zero, id_eq] at h4
    have h5 : (b 0 : ℝ) + K ≤ b (0 + 1) := by exact_mod_cast hb 0
    push_cast at h4
    nlinarith
  obtain ⟨u, -, ψ, hψ, hu⟩ := (isCompact_box hw).tendsto_subseq hbox
  have hG' : u ∈ S.future G := hbG (-g.j) u fun n =>
    (orbit_of_tendsto hu (I := fun n => g.year (b n + -g.j)) (fun n => isCompact_Icc)
      (Eventually.of_forall fun i n => hp3 (ψ i) n) n).2
  have hlim : Tendsto (fun i => p (ψ i)) atTop (𝓝 (rev u)) := by
    have := (continuous_rev.tendsto u).comp hu
    simpa [Function.comp_def] using this
  refine ⟨rev u, ⟨fun hret => ?_, fun hhyp => ?_⟩, by rwa [rev_rev]⟩
  · -- the return times tend to infinity
    have h2 := (S.launch.continuousAt_returnTime hret).tendsto.comp hlim
    have h3 : Tendsto (fun i : ℕ => 2 * π * (i : ℝ) - (g.β - g.α)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hπ)
    have h4 : Tendsto (fun i => returnTime S.Z (p (ψ i))) atTop atTop :=
      tendsto_atTop_mono (fun i => hp2 (ψ i)) (h3.comp hψ.tendsto_atTop)
    exact not_tendsto_nhds_of_tendsto_atTop h4 _ h2
  · -- a limit of launches that come back is not hyperbolic
    obtain ⟨h2, ε, hε, h3⟩ := hhyp
    obtain ⟨i, hi⟩ := (hlim.eventually (eventually_not_returns h2 hε h3)).exists
    exact hi (hp1 _)

lemma speed_neg_alpha (H : S.Symmetric) : S.speed (-g.α) = S.speed g.β := by
  rw [← H.speed_shift g.j (-g.α), ← g.opposite]

lemma speed_beta_le : S.speed g.β ≤ g.w := not_lt.mp fun h =>
  g.escapes (returns_of_lt_speed (q := start g.β g.w g.w_pos) h)

lemma lt_speed_alpha : g.w < S.speed g.α := not_le.mp fun h =>
  not_returns_of_speed_le (q := start g.α g.w g.w_pos) h g.comes_back

include g in
/-- **Bounded or oscillatory future, hyperbolic past.** -/
theorem exists_recurrent_hyperbolic (H : S.Symmetric) {F : Final}
    (hF : F = .bounded ∨ F = .oscillatory) :
    ∃ p, p ∈ S.future F ∧ rev p ∈ S.future .hyperbolic := by
  have hπ := pi_pos
  have hw := g.w_pos
  have hlt := g.lt_speed_alpha
  obtain ⟨K, hK⟩ := exists_nat_gt ((g.threshold + (g.β - g.α)) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hK
  obtain ⟨k, hk0, hk, hkF⟩ := g.exists_sequence K hF
  -- launches at the phase `α`
  let γ : ℝ → Start := fun u => start g.α (max u g.w) (lt_max_of_lt_right hw)
  have h0 : g.IsArc (k 0) γ g.w (S.speed g.α) := by
    rw [hk0]
    refine ⟨hlt, (Continuous.subtype_mk (by fun_prop) _).continuousOn, fun s hs =>
      returns_of_lt_speed (max_lt hs.2 hlt), ?_, fun s _ => ?_, ?_⟩
    · exact not_returns_of_speed_le (le_max_left _ _)
    · have := g.lt
      constructor <;> simp [γ, start]; linarith
    · have h1 : γ g.w = start g.α g.w hw := Subtype.ext (Prod.ext rfl (max_self _))
      rw [h1]; exact le_rfl
  obtain ⟨s, hs, hs'⟩ := nested_arcs S.land
    (fun n => {q | Returns S.Z q ∧ q.1.1 ∈ Icc (g.α + 2 * π * k n) (g.β + 2 * π * k n)})
    (fun n γ a b => g.IsArc (k n) γ a b) (fun n γ a b h => by
      have h1 : (k n : ℝ) + K ≤ k (n + 1) := by exact_mod_cast hk n
      obtain ⟨a', b', h2, h3, h4, h5, h6⟩ := h.step g H (k' := k (n + 1)) (by nlinarith)
      exact ⟨a', b', h2, h3, h4, fun s hs =>
        ⟨h5 s hs, h.year s ⟨h2.le.trans hs.1, hs.2.trans h4.le⟩⟩, h6⟩) h0
  refine ⟨γ s, hkF 0 _ fun n => by rw [add_zero]; exact hs' n, hyperbolic_of_speed_lt ?_⟩
  show S.speed (-g.α) < max s g.w
  rw [g.speed_neg_alpha H]
  exact g.speed_beta_le.trans_lt (lt_max_of_lt_left hs.1)

include g in
/-- **All sixteen combinations**, for launches. -/
theorem exists_launch (H : S.Symmetric) (F G : Final) :
    ∃ p, p ∈ S.future F ∧ rev p ∈ S.future G := by
  have swap : ∀ {F G : Final}, (∃ p, p ∈ S.future F ∧ rev p ∈ S.future G) →
      ∃ p, p ∈ S.future G ∧ rev p ∈ S.future F := fun ⟨p, h1, h2⟩ =>
    ⟨rev p, h2, by rwa [rev_rev]⟩
  have hPH : ∃ p, p ∈ S.future .parabolic ∧ rev p ∈ S.future .hyperbolic := by
    refine ⟨S.orbit g.α, orbit_parabolic _, hyperbolic_of_speed_lt ?_⟩
    show S.speed (-(S.orbit g.α).1.1) < S.speed g.α
    rw [orbit_date, g.speed_neg_alpha H]
    exact g.speed_beta_le.trans_lt g.lt_speed_alpha
  have hHH : ∃ p, p ∈ S.future .hyperbolic ∧ rev p ∈ S.future .hyperbolic := by
    have h1 := speed_pos (S := S) 0
    refine ⟨start 0 (S.speed 0 + 1) (by linarith), hyperbolic_of_speed_lt ?_,
      hyperbolic_of_speed_lt ?_⟩
    · show S.speed 0 < S.speed 0 + 1; linarith
    · show S.speed (-0) < S.speed 0 + 1; rw [neg_zero]; linarith
  have hPP : ∃ p, p ∈ S.future .parabolic ∧ rev p ∈ S.future .parabolic := by
    have h1 : rev (S.orbit 0) = S.orbit 0 :=
      Subtype.ext (Prod.ext (by simp [rev, orbit_date]) rfl)
    exact ⟨S.orbit 0, orbit_parabolic _, by rw [h1]; exact orbit_parabolic _⟩
  cases F <;> cases G
  · exact hHH
  · exact swap hPH
  · exact swap (g.exists_recurrent_hyperbolic H (Or.inl rfl))
  · exact swap (g.exists_recurrent_hyperbolic H (Or.inr rfl))
  · exact hPH
  · exact hPP
  · exact g.exists_parabolic_recurrent H (Or.inl rfl)
  · exact g.exists_parabolic_recurrent H (Or.inr rfl)
  · exact g.exists_recurrent_hyperbolic H (Or.inl rfl)
  · exact swap (g.exists_parabolic_recurrent H (Or.inl rfl))
  · exact g.exists_recurrent H (Or.inl rfl) (Or.inl rfl)
  · exact g.exists_recurrent H (Or.inl rfl) (Or.inr rfl)
  · exact g.exists_recurrent_hyperbolic H (Or.inr rfl)
  · exact swap (g.exists_parabolic_recurrent H (Or.inr rfl))
  · exact g.exists_recurrent H (Or.inr rfl) (Or.inl rfl)
  · exact g.exists_recurrent H (Or.inr rfl) (Or.inr rfl)

include g in
/-- **All sixteen combinations of past and future final motions occur.** -/
theorem exists_final_motions (H : S.Symmetric) (F G : Final) : ∃ z v, Motion S.c 0 z v ∧
    F.Holds z v ∧ G.Holds (fun t => z (-t)) (fun t => v (-t)) := by
  obtain ⟨p, hF, hG⟩ := g.exists_launch H F G
  exact H.exists_motion hF hG

end Gates

end System

end ThreeBody.Sitnikov

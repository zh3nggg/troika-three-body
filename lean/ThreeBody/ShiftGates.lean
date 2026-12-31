import ThreeBody.ShiftStep
import ThreeBody.SitnikovGates

/-!
# Parabolic launch speeds are not even: a proof without numerical integration

Let `c` be even and `2π`-periodic, `c s ≤ c (π - s)` for `0 ≤ s ≤ π/2`, with strict inequality
somewhere (for instance `c` nondecreasing on `[0, π]` and not constant), and `c ≤ 7`.
Then `V(φ) < V(-φ)` for some `0 < φ < π`, where `V` is the parabolic launch speed.

Proof.  Let `A(t)` be the action of the parabolic orbit launched at `t`.  If `V(φ) ≥ V(-φ)` for all
`φ`, then `A(t) + A(-t)` does not decrease from `0` to `π`, because `A' = V²/2 - 1/√c`.
But the orbit launched at `0`, moved to the date `π`, has a smaller action: a contradiction.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

namespace System

variable (S : System)

/-- The primaries are nearer at `s` than at `π - s`, for `0 ≤ s ≤ π/2`. -/
structure Tilted : Prop where
  le : ∀ s ∈ Icc 0 (π / 2), S.c s ≤ S.c (π - s)
  lt : ∃ s ∈ Icc 0 (π / 2), S.c s < S.c (π - s)

variable {S}

/-- Monotone and not constant implies tilted. -/
theorem Symmetric.tilted (H : S.Symmetric) (hmono : MonotoneOn S.c (Icc 0 π))
    (hne : ∃ s t, S.c s ≠ S.c t) : S.Tilted := by
  have hπ := pi_pos
  have hle : ∀ s ∈ Icc 0 (π / 2), S.c s ≤ S.c (π - s) := fun s hs =>
    hmono ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith [hs.2])
  refine ⟨hle, ⟨0, ⟨le_rfl, by linarith⟩, ?_⟩⟩
  rw [sub_zero]
  refine lt_of_le_of_ne (by simpa using hle 0 ⟨le_rfl, by linarith⟩) fun h => ?_
  -- otherwise `c` is constant
  have h1 : ∀ s ∈ Icc 0 π, S.c s = S.c 0 := fun s hs => le_antisymm
    ((hmono hs ⟨hπ.le, le_rfl⟩ hs.2).trans h.ge) (hmono ⟨le_rfl, hπ.le⟩ hs hs.1)
  have h2 : ∀ s, S.c s = S.c 0 := fun s => by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s + 2 * π * k ∈ Icc (-π) π := by
      refine ⟨-⌊(s + π) / (2 * π)⌋, ?_⟩
      have h3 := Int.floor_le ((s + π) / (2 * π))
      have h4 := Int.lt_floor_add_one ((s + π) / (2 * π))
      rw [le_div_iff₀ (by positivity)] at h3
      rw [div_lt_iff₀ (by positivity)] at h4
      push_cast
      constructor <;> linarith
    rw [← H.periodic_int k s]
    rcases le_total 0 (s + 2 * π * k) with h3 | h3
    · exact h1 _ ⟨h3, hk.2⟩
    · rw [← H.even]; exact h1 _ ⟨by linarith, by linarith [hk.1]⟩
  obtain ⟨s, t, hst⟩ := hne
  exact hst ((h2 s).trans (h2 t).symm)

variable (S)

/-- The parabolic launch at the date `t`. -/
noncomputable def orbit (t : ℝ) : Start := (exists_critical (S := S) t).choose

/-- The parabolic launch speed at the date `t`. -/
noncomputable def speed (t : ℝ) : ℝ := (S.orbit t).1.2

variable {S}

lemma orbit_date (t : ℝ) : (S.orbit t).1.1 = t := (exists_critical (S := S) t).choose_spec.1

lemma not_returns_orbit (t : ℝ) : ¬ Returns S.Z (S.orbit t) :=
  (exists_critical (S := S) t).choose_spec.2.1

lemma returns_of_lt_speed {q : Start} (h : q.1.2 < S.speed q.1.1) : Returns S.Z q :=
  (exists_critical (S := S) q.1.1).choose_spec.2.2.1 q rfl h

lemma parabolic_orbit (t : ℝ) :
    Parabolic (fun s => S.c (t + s)) (S.Z (S.orbit t)) (S.W (S.orbit t)) :=
  (exists_critical (S := S) t).choose_spec.2.2.2

lemma not_returns_of_speed_le {q : Start} (h : S.speed q.1.1 ≤ q.1.2) : ¬ Returns S.Z q :=
  fun hq => not_returns_orbit (S := S) q.1.1
    (returns_of_slower (p := S.orbit q.1.1) (q := q) (orbit_date _) h hq).1

lemma speed_pos (t : ℝ) : 0 < S.speed t := (S.orbit t).2

lemma Symmetric.speed_shift (H : S.Symmetric) (k : ℤ) (t : ℝ) :
    S.speed (t + 2 * π * k) = S.speed t := by
  refine le_antisymm ?_ ?_ <;> by_contra hcon <;> push Not at hcon
  · exact not_returns_of_speed_le (S := S) (q := start t (S.speed t) (speed_pos t)) le_rfl
      ((H.returns_shift (p := start t (S.speed t) (speed_pos t))
        (q := start (t + 2 * π * k) (S.speed t) (speed_pos t)) k rfl rfl).1.mp
          (returns_of_lt_speed hcon))
  · exact not_returns_of_speed_le (S := S)
      (q := start (t + 2 * π * k) (S.speed (t + 2 * π * k)) (speed_pos _)) le_rfl
      ((H.returns_shift (p := start t (S.speed (t + 2 * π * k)) (speed_pos _))
        (q := start (t + 2 * π * k) (S.speed (t + 2 * π * k)) (speed_pos _)) k rfl rfl).1.mpr
          (returns_of_lt_speed hcon))

variable (S)

/-- The action, up to the time `T` after the launch, of the parabolic orbit launched at `t`. -/
noncomputable def act (t T : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, (S.W (S.orbit t) s ^ 2 / 2 + pot (S.c (t + s)) (S.Z (S.orbit t) s))

variable {S}

lemma Symmetric.act_pi (H : S.Symmetric) (T : ℝ) : S.act (-π) T = S.act π T := by
  have h1 : S.speed π = S.speed (-π) := by
    have := H.speed_shift 1 (-π)
    rw [← this]; congr 1; push_cast; ring
  have hZ : S.Z (S.orbit π) = S.Z (S.orbit (-π)) :=
    H.Z_shift (p := S.orbit (-π)) (q := S.orbit π) 1 (by
      rw [orbit_date, orbit_date]; push_cast; ring) h1
  have hW : S.W (S.orbit π) = S.W (S.orbit (-π)) := funext fun s => by
    have h2 := (S.motion (S.orbit π)).dz s
    rw [hZ] at h2
    exact h2.unique ((S.motion (S.orbit (-π))).dz s)
  unfold act
  rw [hZ, hW]
  have h3 : ∀ s, S.c (-π + s) = S.c (π + s) := fun s => by
    rw [← H.periodic (-π + s)]; congr 1; ring
  simp only [h3]

/-- **Minimality.**  The orbit launched at `t`, moved to the date `t'`, has at least the action of
the parabolic orbit launched at `t'`, up to a term that vanishes at infinity. -/
lemma act_le (t t' : ℝ) : ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ T, 0 ≤ T →
    S.act t' T ≤ S.act t T + ((∫ s in (0 : ℝ)..T, pot (S.c (t' + s)) (S.Z (S.orbit t) s))
      - ∫ s in (0 : ℝ)..T, pot (S.c (t + s)) (S.Z (S.orbit t) s)) + r T := by
  have h := parabolic_orbit (S := S) t
  have h' := parabolic_orbit (S := S) t'
  have hM := S.M_pos
  have hMr : ∀ x, S.c x ≤ √S.M ^ 2 := fun x => by rw [sq_sqrt hM.le]; exact S.upper x
  have hcc := S.continuous_c
  refine ⟨fun T => -(S.W (S.orbit t') T / (2 * S.Z (S.orbit t') T)
    * (S.Z (S.orbit t) T ^ 2 - S.Z (S.orbit t') T ^ 2)), ?_, fun T hT => ?_⟩
  · have := (h'.tendsto_boundary (fun s => S.pos _) h S.m_pos (sqrt_pos.mpr hM)
      (fun s => S.lower _) (fun s => hMr _) (fun s => S.lower _) fun s => hMr _).neg
    simpa using this
  · have h1 := h'.calibration (fun s => S.pos _) (by fun_prop) (S.Z_zero (S.orbit t))
      (S.motion (S.orbit t)).dz h.cont_v hT
    have i1 : IntervalIntegrable (fun s => S.W (S.orbit t) s ^ 2 / 2) MeasureTheory.volume 0 T :=
      ((h.cont_v.pow 2).div_const 2).intervalIntegrable _ _
    have i2 : ∀ x, IntervalIntegrable (fun s => pot (S.c (x + s)) (S.Z (S.orbit t) s))
        MeasureTheory.volume 0 T := fun x =>
      (continuous_pot (fun s => S.pos _) (by fun_prop) h.cont_z).intervalIntegrable _ _
    have e1 := intervalIntegral.integral_add i1 (i2 t')
    have e2 := intervalIntegral.integral_add i1 (i2 t)
    unfold act
    linarith

/-- `f ≤ g + K` in the limit. -/
def Below (f g : ℝ → ℝ) (K : ℝ) : Prop := ∀ ε > 0, ∀ᶠ T in atTop, f T ≤ g T + K + ε

lemma Below.trans {f g h : ℝ → ℝ} {K K' : ℝ} (h1 : Below f g K) (h2 : Below g h K') :
    Below f h (K + K') := fun ε hε => by
  filter_upwards [h1 (ε / 2) (by linarith), h2 (ε / 2) (by linarith)] with T h3 h4
  linarith

/-- The sum of the actions at the dates `t` and `-t`. -/
noncomputable def both (S : System) (t T : ℝ) : ℝ := S.act t T + S.act (-t) T

/-- One step towards the date `0`. -/
lemma Symmetric.both_step (H : S.Symmetric) {t h : ℝ} (hV : S.speed (-t) ≤ S.speed t)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Below (S.both (t - h)) (S.both t) (2 * S.shiftConst * h ^ 2) := by
  have hP := parabolic_orbit (S := S) t
  have hP' := parabolic_orbit (S := S) (-t)
  obtain ⟨r, hr, hr'⟩ := act_le (S := S) t (t - h)
  obtain ⟨q, hq, hq'⟩ := act_le (S := S) (-t) (-t + h)
  have hlim : Tendsto (fun T => S.W (S.orbit t) (T - h) ^ 2 + pot S.m (S.Z (S.orbit (-t)) T)
      + r T + q T) atTop (𝓝 0) := by
    have e1 : Tendsto (fun T => S.W (S.orbit t) (T - h) ^ 2) atTop (𝓝 0) := by
      have := (hP.v_lim.comp (tendsto_atTop_add_const_right _ (-h) tendsto_id)).pow 2
      simpa [sub_eq_add_neg, Function.comp_def] using this
    have e2 : Tendsto (fun T => pot S.m (S.Z (S.orbit (-t)) T)) atTop (𝓝 0) := by
      simp only [pot, one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp hP'.z_lim)))
    simpa using ((e1.add e2).add hr).add hq
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop h] with T h2 hT
  have hT0 : 0 ≤ T := h0.trans hT
  have h3 := hr' T hT0
  have h4 := hq' T hT0
  have h5 := shift_earlier hP h0 h1 hT
  have h6 := shift_later hP' h0 h1 hT0
  have h7 : S.W (S.orbit (-t)) 0 ^ 2 ≤ S.W (S.orbit t) 0 ^ 2 := by
    rw [W_zero, W_zero]; exact pow_le_pow_left₀ (speed_pos (S := S) (-t)).le hV 2
  have h8 := mul_le_mul_of_nonneg_left h7 h0
  rw [H.even t] at h6
  have h9 : -(t - h) = -t + h := by ring
  unfold both
  rw [h9]
  linarith

/-- If `V(φ) ≥ V(-φ)` for all `φ`, then the action at `0` is at most the action at `π`. -/
lemma Symmetric.act_zero_below (H : S.Symmetric)
    (hV : ∀ φ ∈ Ioo 0 π, S.speed (-φ) ≤ S.speed φ) {δ : ℝ} (hδ : 0 < δ) :
    Below (S.act 0) (S.act π) δ := by
  have hπ := pi_pos
  have hC : 0 ≤ S.shiftConst := by
    have hm := S.m_pos
    have hL := S.L_nonneg
    unfold shiftConst; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (max 4 (S.shiftConst * π ^ 2 / δ))
  have hN4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNδ : S.shiftConst * π ^ 2 ≤ N * δ := by
    have := (le_max_right _ _).trans hN
    rwa [div_le_iff₀ hδ] at this
  set h := π / N with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by rw [hh, div_le_one hN0]; linarith [pi_le_four]
  have hNh : N * h = π := by rw [hh]; field_simp
  have hVπ : S.speed (-π) = S.speed π := by
    have := H.speed_shift 1 (-π)
    rw [← this]; congr 1; push_cast; ring
  have key : ∀ k : ℕ, k ≤ N → Below (S.both (π - k * h)) (S.both π)
      (k * (2 * S.shiftConst * h ^ 2)) := by
    intro k
    induction k with
    | zero =>
      intro _ ε hε
      filter_upwards with T
      simp; linarith
    | succ k ih =>
      intro hk
      have hk' : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
      have h1 : 0 < π - k * h := by nlinarith
      have h2 : S.speed (-(π - k * h)) ≤ S.speed (π - k * h) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simpa using hVπ.le
        · have : (0 : ℝ) < k := by exact_mod_cast hk0
          exact hV _ ⟨h1, by nlinarith⟩
      have h3 := (H.both_step h2 hh0.le hh1).trans (ih (by omega))
      have h4 : π - ((k + 1 : ℕ) : ℝ) * h = π - k * h - h := by push_cast; ring
      have h5 : ((k + 1 : ℕ) : ℝ) * (2 * S.shiftConst * h ^ 2)
          = 2 * S.shiftConst * h ^ 2 + k * (2 * S.shiftConst * h ^ 2) := by push_cast; ring
      rw [h4, h5]; exact h3
  have h1 := key N le_rfl
  rw [hNh, sub_self] at h1
  intro ε hε
  filter_upwards [h1 ε hε] with T hT
  unfold both at hT
  rw [neg_zero, H.act_pi] at hT
  have h2 : N * (2 * S.shiftConst * h ^ 2) ≤ 2 * δ := by
    have h3 : N * (2 * S.shiftConst * h ^ 2) * N = 2 * S.shiftConst * (N * h) ^ 2 := by ring
    rw [hNh] at h3
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hN0
    linarith
  linarith

/-- Folding a period into a quarter. -/
lemma integral_fold {g : ℝ → ℝ} (hg : Continuous g) : ∫ s in (0 : ℝ)..(2 * π), g s
    = ∫ s in (0 : ℝ)..(π / 2), (g s + g (π - s) + g (π + s) + g (2 * π - s)) := by
  have hi : ∀ a b, IntervalIntegrable g MeasureTheory.volume a b := fun a b =>
    hg.intervalIntegrable a b
  have e2 : ∫ s in (0 : ℝ)..(π / 2), g (π - s) = ∫ s in (π / 2)..π, g s := by
    rw [intervalIntegral.integral_comp_sub_left g π]; congr 1 <;> ring
  have e3 : ∫ s in (0 : ℝ)..(π / 2), g (π + s) = ∫ s in π..(π + π / 2), g s := by
    rw [intervalIntegral.integral_comp_add_left g π]; congr 1; ring
  have e4 : ∫ s in (0 : ℝ)..(π / 2), g (2 * π - s) = ∫ s in (π + π / 2)..(2 * π), g s := by
    rw [intervalIntegral.integral_comp_sub_left g (2 * π)]; congr 1 <;> ring
  have i1 := hi 0 (π / 2)
  have i2 : IntervalIntegrable (fun s => g (π - s)) MeasureTheory.volume 0 (π / 2) :=
    (hg.comp (by fun_prop)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun s => g (π + s)) MeasureTheory.volume 0 (π / 2) :=
    (hg.comp (by fun_prop)).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun s => g (2 * π - s)) MeasureTheory.volume 0 (π / 2) :=
    (hg.comp (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, e2, e3, e4,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

/-- **The shift lowers the action.**  The orbit launched at the date `0` (primaries near), moved
to the date `π` (primaries far), loses a fixed amount of action. -/
lemma Symmetric.gain (H : S.Symmetric) (hS : S.Tilted) {z v : ℝ → ℝ}
    (hP : Parabolic (fun s => S.c (0 + s)) z v) (hr2 : S.M ≤ 4 * z (π / 2) ^ 2)
    (hr3 : 0.912025 * S.M ≤ z π ^ 2) :
    ∃ η > 0, ∀ n : ℕ, 1 ≤ n → η ≤ ∫ s in (0 : ℝ)..(2 * π * n),
      (pot (S.c (0 + s)) (z s) - pot (S.c (π + s)) (z s)) := by
  have hπ := pi_pos
  have hcc := S.continuous_c
  have hzc := hP.cont_z
  set w : ℝ → ℝ := fun s => pot (S.c (0 + s)) (z s) - pot (S.c (π + s)) (z s) with hw
  have hwc : Continuous w := (continuous_pot (fun s => S.pos _) (by fun_prop) hzc).sub
    (continuous_pot (fun s => S.pos _) (by fun_prop) hzc)
  set φ : ℕ → ℝ → ℝ := fun n s => w (2 * π * n + s) + w (2 * π * n + (π - s))
    + w (2 * π * n + (π + s)) + w (2 * π * n + (2 * π - s)) with hφ
  have hφc : ∀ n, Continuous (φ n) := fun n => by
    have h1 : ∀ f : ℝ → ℝ, Continuous f → Continuous fun s => w (2 * π * n + f s) := fun f hf =>
      hwc.comp (by fun_prop)
    exact (((h1 _ (by fun_prop)).add (h1 _ (by fun_prop))).add (h1 _ (by fun_prop))).add
      (h1 _ (by fun_prop))
  -- the values of `c` at the four dates
  have hper : ∀ (n : ℕ) x, S.c (2 * π * n + x) = S.c x := fun n x => by
    have := H.periodic_int n x
    rw [← this]; congr 1; push_cast; ring
  have hφeq : ∀ n s, φ n s =
      (pot (S.c s) (z (2 * π * n + s)) + pot (S.c s) (z (2 * π * n + (2 * π - s)))
        - pot (S.c s) (z (2 * π * n + (π - s))) - pot (S.c s) (z (2 * π * n + (π + s))))
      - (pot (S.c (π - s)) (z (2 * π * n + s)) + pot (S.c (π - s)) (z (2 * π * n + (2 * π - s)))
        - pot (S.c (π - s)) (z (2 * π * n + (π - s)))
        - pot (S.c (π - s)) (z (2 * π * n + (π + s)))) := fun n s => by
    have c1 : S.c (2 * π - s) = S.c s := by
      rw [← H.even s, ← H.periodic (-s)]; congr 1; ring
    have c2 : S.c (π + s) = S.c (π - s) := by
      rw [← H.even (π + s), ← H.periodic (-(π + s))]; congr 1; ring
    have c3 : S.c (π + (π - s)) = S.c s := by rw [← c1]; congr 1; ring
    have c4 : S.c (π + (π + s)) = S.c s := by rw [← H.periodic s]; congr 1; ring
    have c5 : S.c (π + (2 * π - s)) = S.c (π - s) := by
      rw [← H.periodic (π - s)]; congr 1; ring
    have c6 : ∀ x, π + (2 * π * n + x) = 2 * π * n + (π + x) := fun x => by ring
    simp only [hφ, hw, zero_add, c6, hper, c1, c2, c3, c4, c5]
    ring
  have hpos : ∀ n s, s ∈ Icc 0 (π / 2) → S.c s < S.c (π - s) → 0 < φ n s := fun n s hs hlt => by
    have hs2 : s < π / 2 := lt_of_le_of_ne hs.2 fun he => by
      rw [he, show π - π / 2 = π / 2 by ring] at hlt; exact lt_irrefl _ hlt
    have hn : (0 : ℝ) ≤ 2 * π * n := by positivity
    have hs0 := hs.1
    rw [hφeq]
    refine sub_pos.mpr (four_points_pot (S.pos s) hlt (hP.z_nonneg (by linarith))
      (hP.strictMono_z (by linarith) (by linarith))
      ?_ (hP.strictMono_z (by linarith) (by linarith)).le ?_ ?_ ?_)
    · rcases hs0.eq_or_lt with rfl | h0
      · simp
      · exact (hP.strictMono_z (by linarith) (by linarith)).le
    · have := hP.concave (fun s => S.pos _) (r := 2 * π * n + s) (s := 2 * π * n + (π + s))
        (l := π - 2 * s) (by linarith) (by linarith) (by linarith)
      rw [show 2 * π * n + (π + s) + (π - 2 * s) = 2 * π * n + (2 * π - s) by ring,
        show 2 * π * n + s + (π - 2 * s) = 2 * π * n + (π - s) by ring] at this
      exact this
    · have h1 : z (π / 2) ≤ z (2 * π * n + (π - s)) :=
        (hP.strictMono_z (by linarith) (by linarith)).le
      have h2 := pow_le_pow_left₀ (hP.z_nonneg (by linarith)) h1 2
      have := S.upper (π - s)
      linarith
    · have h1 : z π ≤ z (2 * π * n + (π + s)) := by
        rcases (by linarith : π ≤ 2 * π * n + (π + s)).eq_or_lt with h2 | h2
        · rw [← h2]
        · exact (hP.strictMono_z hπ.le h2).le
      have h2 := pow_le_pow_left₀ (hP.z_nonneg hπ.le) h1 2
      have := S.upper (π - s)
      linarith
  have hnonneg : ∀ n s, s ∈ Icc 0 (π / 2) → 0 ≤ φ n s := fun n s hs => by
    rcases (hS.le s hs).eq_or_lt with h | h
    · rw [hφeq, h]; simp
    · exact (hpos n s hs h).le
  -- one period
  have hyear : ∀ n : ℕ, ∫ s in (2 * π * n)..(2 * π * n + 2 * π), w s
      = ∫ s in (0 : ℝ)..(π / 2), φ n s := fun n => by
    have h1 := integral_fold (g := fun s => w (2 * π * n + s)) (hwc.comp (by fun_prop))
    rw [← h1, intervalIntegral.integral_comp_add_left w (2 * π * n), add_zero]
  refine ⟨∫ s in (0 : ℝ)..(π / 2), φ 0 s, ?_, fun n hn => ?_⟩
  · obtain ⟨s, hs, hlt⟩ := hS.lt
    exact intervalIntegral.integral_pos (by linarith) (hφc 0).continuousOn
      (fun x hx => hnonneg 0 x ⟨hx.1.le, hx.2⟩) ⟨s, hs, hpos 0 s hs hlt⟩
  · induction n, hn using Nat.le_induction with
    | base =>
      have := hyear 0
      simp only [Nat.cast_zero, mul_zero, zero_add] at this
      simp only [Nat.cast_one, mul_one]
      exact this.ge
    | succ n hn ih =>
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hwc.intervalIntegrable 0 (2 * π * n)) (hwc.intervalIntegrable (2 * π * n)
          (2 * π * n + 2 * π))
      have h2 : 2 * π * ((n + 1 : ℕ) : ℝ) = 2 * π * n + 2 * π := by push_cast; ring
      rw [h2, ← h1, hyear n]
      have h3 : 0 ≤ ∫ s in (0 : ℝ)..(π / 2), φ n s :=
        intervalIntegral.integral_nonneg (by linarith) fun s hs => hnonneg n s hs
      linarith

/-- **The parabolic launch speed is not even.**  The two conditions say that the parabolic orbit
launched at the date `0` is higher than `√M/2` after a quarter of a period and higher than
`0.955 √M` after half a period. -/
theorem Symmetric.speed_lt_of_reach (H : S.Symmetric) (hS : S.Tilted)
    (hr2 : S.M ≤ 4 * S.Z (S.orbit 0) (π / 2) ^ 2)
    (hr3 : 0.912025 * S.M ≤ S.Z (S.orbit 0) π ^ 2) :
    ∃ φ ∈ Ioo 0 π, S.speed φ < S.speed (-φ) := by
  by_contra hcon
  push Not at hcon
  have hπ := pi_pos
  have hP := parabolic_orbit (S := S) 0
  obtain ⟨η, hη, hgain⟩ := H.gain hS hP hr2 hr3
  obtain ⟨r, hr, hr'⟩ := act_le (S := S) 0 π
  have h1 := H.act_zero_below hcon (δ := η / 4) (by linarith) (η / 4) (by linarith)
  have hT : Tendsto (fun n : ℕ => 2 * π * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨n, ⟨h2, h3⟩, hn⟩ := (((hT.eventually h1).and
    (hT.eventually (hr.eventually (gt_mem_nhds (show 0 < η / 4 by linarith))))).and
      (eventually_ge_atTop 1)).exists
  have h4 := hr' (2 * π * n) (by positivity)
  have h5 := hgain n hn
  have hcc := S.continuous_c
  rw [intervalIntegral.integral_sub
    ((continuous_pot (fun s => S.pos _) (by fun_prop) hP.cont_z).intervalIntegrable _ _)
    ((continuous_pot (fun s => S.pos _) (by fun_prop) hP.cont_z).intervalIntegrable _ _)] at h5
  linarith

/-- The reach conditions hold if `c ≤ 7` (time unit: period `2π`; unit strength). -/
lemma reach_of_le (hM : S.M ≤ 7) (t : ℝ) : S.M ≤ 4 * S.Z (S.orbit t) (π / 2) ^ 2 ∧
    0.912025 * S.M ≤ S.Z (S.orbit t) π ^ 2 := by
  have hM0 := S.M_pos
  have hR : 0 < √S.M := sqrt_pos.mpr hM0
  have h1 : √S.M ≤ 2.6458 := by
    rw [sqrt_le_left (by norm_num)]; norm_num; linarith
  have h2 : √√S.M ≤ 1.6266 := by
    rw [sqrt_le_left (by norm_num)]; norm_num at h1 ⊢; linarith
  have h3 : √S.M * √√S.M ≤ 4.32 := by
    refine (mul_le_mul h1 h2 (sqrt_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨h4, h5⟩ := (parabolic_orbit (S := S) t).reach (fun s => S.pos _) hR
    (fun s => by rw [sq_sqrt hM0.le]; exact S.upper _) h3
  have h6 := pow_le_pow_left₀ (by positivity) h4 2
  have h7 := pow_le_pow_left₀ (by positivity) h5 2
  rw [div_pow, sq_sqrt hM0.le] at h6
  rw [mul_pow, sq_sqrt hM0.le] at h7
  constructor
  · linarith
  · norm_num at h7 ⊢; linarith

/-- **Main theorem.** -/
theorem Symmetric.speed_lt (H : S.Symmetric) (hS : S.Tilted) (hM : S.M ≤ 7) :
    ∃ φ ∈ Ioo 0 π, S.speed φ < S.speed (-φ) :=
  H.speed_lt_of_reach hS (reach_of_le hM 0).1 (reach_of_le hM 0).2

/-- Different launch speeds at opposite phases give gates. -/
theorem gates_of_speed_lt {φ : ℝ} (hφ : φ ∈ Ioo 0 π)
    (h : S.speed φ < S.speed (-φ)) : ∃ g : S.Gates, g.α = -φ ∧ g.β = φ := by
  have h1 := speed_pos (S := S) φ
  have h2 := speed_pos (S := S) (-φ)
  exact ⟨⟨-φ, φ, (S.speed φ + S.speed (-φ)) / 2, by linarith, by linarith [hφ.1], 0, by simp,
    returns_of_lt_speed (by show (S.speed φ + S.speed (-φ)) / 2 < S.speed (-φ); linarith),
    not_returns_of_speed_le (by show S.speed φ ≤ (S.speed φ + S.speed (-φ)) / 2; linarith)⟩,
    rfl, rfl⟩

/-- **Gates exist for every tilted distance function with `c ≤ 7`.** -/
theorem Symmetric.nonempty_gates (H : S.Symmetric) (hS : S.Tilted) (hM : S.M ≤ 7) :
    Nonempty S.Gates := by
  obtain ⟨φ, hφ, h⟩ := H.speed_lt hS hM
  exact ⟨(gates_of_speed_lt hφ h).choose⟩

/-- Special case: `c` nondecreasing on `[0, π]` and not constant. -/
theorem Symmetric.nonempty_gates_of_monotone (H : S.Symmetric)
    (hmono : MonotoneOn S.c (Icc 0 π)) (hne : ∃ s t, S.c s ≠ S.c t) (hM : S.M ≤ 7) :
    Nonempty S.Gates := H.nonempty_gates (H.tilted hmono hne) hM

end System

end ThreeBody.Sitnikov

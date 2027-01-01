import ThreeBody.ShiftMotions
import Mathlib.Analysis.SumIntegralComparisons

/-!
# The mean square of the critical launch speed

Let `V(t)` be the speed with which a particle must leave the plane of the primaries at the date `t`
to become parabolic.  Over one period, the mean of `V²` is the mean of `2/√c`.  For the Sitnikov
problem it is `4`, whatever the eccentricity.

Proof.  If `A(t)` is the action of the parabolic orbit launched at `t`, then `A' = V²/2 - 1/√c`,
and `A` is periodic.  Here `A` exists only as a comparison at large times, and the derivative is
replaced by one-sided estimates with an error `O(h²)`.  They also show that `V²/2 - 1/√c - 2Ct`
is nonincreasing, which makes it integrable without any information on the continuity of `V`.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

namespace System

variable {S : System}

/-- The derivative of the action of the parabolic orbit with respect to the date of launch. -/
noncomputable def actRate (S : System) (t : ℝ) : ℝ := S.speed t ^ 2 / 2 - 1 / √(S.c t)

lemma Below.nonneg {f : ℝ → ℝ} {K : ℝ} (h : Below f f K) : 0 ≤ K := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨T, hT⟩ := (h ε hε).exists
  linarith

lemma Below.refl (f : ℝ → ℝ) : Below f f 0 := fun ε hε => by
  filter_upwards with T; linarith

lemma act_later (t : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Below (S.act (t + h)) (S.act t) (h * S.actRate t + S.shiftConst * h ^ 2) := by
  have hP := parabolic_orbit (S := S) t
  obtain ⟨r, hr, hr'⟩ := act_le (S := S) t (t + h)
  have e2 : Tendsto (fun T => pot S.m (S.Z (S.orbit t) T)) atTop (𝓝 0) := by
    simp only [pot, one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp hP.z_lim)))
  have hlim := e2.add hr
  rw [add_zero] at hlim
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 0] with T h2 hT
  have h3 := hr' T hT
  have h4 := shift_later hP h0 h1 hT
  rw [W_zero] at h4
  unfold actRate speed
  linarith

lemma act_earlier (t : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Below (S.act t) (S.act (t + h)) (-(h * S.actRate (t + h)) + S.shiftConst * h ^ 2) := by
  have hP := parabolic_orbit (S := S) (t + h)
  obtain ⟨r, hr, hr'⟩ := act_le (S := S) (t + h) (t + h - h)
  have e1 : Tendsto (fun T => S.W (S.orbit (t + h)) (T - h) ^ 2) atTop (𝓝 0) := by
    have := (hP.v_lim.comp (tendsto_atTop_add_const_right _ (-h) tendsto_id)).pow 2
    simpa [sub_eq_add_neg, Function.comp_def] using this
  have hlim := e1.add hr
  rw [add_zero] at hlim
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop h] with T h2 hT
  have h3 := hr' T (h0.trans hT)
  have h4 := shift_earlier hP h0 h1 hT
  rw [W_zero] at h4
  rw [add_sub_cancel_right] at h3 h4
  unfold actRate speed
  linarith

lemma actRate_step (t : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    S.actRate (t + h) ≤ S.actRate t + 2 * S.shiftConst * h := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  have h2 := ((act_later (S := S) t h0.le h1).trans (act_earlier t h0.le h1)).nonneg
  have h3 : 0 ≤ h * (S.actRate t + 2 * S.shiftConst * h - S.actRate (t + h)) := by linarith
  have := nonneg_of_mul_nonneg_right h3 h0
  linarith

lemma actRate_steps (t : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) :
    S.actRate (t + n * h) ≤ S.actRate t + 2 * S.shiftConst * (n * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := actRate_step (S := S) (t + n * h) h0 h1
    have h3 : t + ((n + 1 : ℕ) : ℝ) * h = t + n * h + h := by push_cast; ring
    rw [h3]; push_cast; linarith

lemma antitone_actRate : Antitone fun t => S.actRate t - 2 * S.shiftConst * t := by
  intro s t hst
  obtain ⟨n, hn⟩ := exists_nat_gt (t - s)
  have hn0 : (0 : ℝ) < n := (sub_nonneg.mpr hst).trans_lt hn
  have h := actRate_steps (S := S) s (h := (t - s) / n) (div_nonneg (sub_nonneg.mpr hst) hn0.le)
    ((div_le_one hn0).mpr hn.le) n
  rw [mul_div_cancel₀ _ hn0.ne', add_sub_cancel] at h
  show S.actRate t - 2 * S.shiftConst * t ≤ S.actRate s - 2 * S.shiftConst * s
  linarith

lemma integrable_actRate (a b : ℝ) : IntervalIntegrable S.actRate MeasureTheory.volume a b := by
  have h := (antitone_actRate (S := S)).intervalIntegrable (μ := MeasureTheory.volume) (a := a) (b := b)
  have h2 : Continuous fun t : ℝ => 2 * S.shiftConst * t := by fun_prop
  simpa using h.add (h2.intervalIntegrable a b)

lemma chain_later (a : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) :
    Below (S.act (a + n * h)) (S.act a)
      (h * ∑ i ∈ Finset.range n, S.actRate (a + i * h) + n * (S.shiftConst * h ^ 2)) := by
  induction n with
  | zero => simpa using Below.refl (S.act a)
  | succ n ih =>
    have h2 := (act_later (S := S) (a + n * h) h0 h1).trans ih
    have h3 : a + ((n + 1 : ℕ) : ℝ) * h = a + n * h + h := by push_cast; ring
    rw [h3, Finset.sum_range_succ]
    convert h2 using 1
    push_cast; ring

lemma chain_earlier (a : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) :
    Below (S.act a) (S.act (a + n * h))
      (-(h * ∑ i ∈ Finset.range n, S.actRate (a + (i + 1 : ℕ) * h)) + n * (S.shiftConst * h ^ 2)) := by
  induction n with
  | zero => simpa using Below.refl (S.act a)
  | succ n ih =>
    have h2 := ih.trans (act_earlier (S := S) (a + n * h) h0 h1)
    have h3 : a + ((n + 1 : ℕ) : ℝ) * h = a + n * h + h := by push_cast; ring
    rw [Finset.sum_range_succ, h3]
    convert h2 using 1
    push_cast; ring

lemma Symmetric.act_shift (H : S.Symmetric) (t : ℝ) : S.act (t + 2 * π) = S.act t := by
  have h1 : S.speed (t + 2 * π) = S.speed t := by simpa using H.speed_shift 1 t
  have hZ : S.Z (S.orbit (t + 2 * π)) = S.Z (S.orbit t) :=
    H.Z_shift (p := S.orbit t) (q := S.orbit (t + 2 * π)) 1 (by
      rw [orbit_date, orbit_date]; push_cast; ring) h1
  have hW : S.W (S.orbit (t + 2 * π)) = S.W (S.orbit t) := funext fun s => by
    have h2 := (S.motion (S.orbit (t + 2 * π))).dz s
    rw [hZ] at h2
    exact h2.unique ((S.motion (S.orbit t)).dz s)
  have h3 : ∀ s, S.c (t + 2 * π + s) = S.c (t + s) := fun s => by
    rw [← H.periodic (t + s)]; congr 1; ring
  funext T
  unfold act
  rw [hZ, hW]
  simp only [h3]

lemma Symmetric.actRate_shift (H : S.Symmetric) (t : ℝ) : S.actRate (t + 2 * π) = S.actRate t := by
  have h1 : S.speed (t + 2 * π) = S.speed t := by simpa using H.speed_shift 1 t
  unfold actRate; rw [h1, H.periodic]

lemma sum_linear (a h : ℝ) (n : ℕ) :
    h * ∑ i ∈ Finset.range n, (a + i * h) = ((a + n * h) ^ 2 - a ^ 2) / 2 - n * h ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- The action returns to its value after a period, so its derivative has mean zero. -/
theorem Symmetric.integral_actRate (H : S.Symmetric) (a : ℝ) :
    ∫ t in a..(a + 2 * π), S.actRate t = 0 := by
  set C := S.shiftConst
  set F : ℝ → ℝ := fun t => S.actRate t - 2 * C * t with hF
  have hanti : Antitone F := antitone_actRate
  have key : ∀ n : ℕ, 7 ≤ n →
      |∫ t in a..(a + 2 * π), S.actRate t| ≤ 8 * π ^ 2 * |C| * (1 / (n : ℝ)) := by
    intro n hn
    have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    set h : ℝ := 2 * π / n with hh
    have h0 : 0 < h := by positivity
    have h1 : h ≤ 1 := by rw [hh, div_le_one hn0]; linarith [pi_lt_d2]
    have hnh : (n : ℝ) * h = 2 * π := by rw [hh]; field_simp
    have s1 := chain_later (S := S) a h0.le h1 n
    have s2 := chain_earlier (S := S) a h0.le h1 n
    rw [hnh, H.act_shift] at s1 s2
    have s1 := s1.nonneg
    have s2 := s2.nonneg
    have s3 : ∑ i ∈ Finset.range n, S.actRate (a + (i + 1 : ℕ) * h)
        = ∑ i ∈ Finset.range n, S.actRate (a + i * h) := by
      have e1 := Finset.sum_range_succ (fun i : ℕ => S.actRate (a + i * h)) n
      have e2 := Finset.sum_range_succ' (fun i : ℕ => S.actRate (a + i * h)) n
      rw [hnh, H.actRate_shift] at e1
      simp only [Nat.cast_zero, zero_mul, add_zero] at e2
      linarith
    rw [s3] at s2
    have hanti' : Antitone fun x : ℝ => F (a + x * h) := fun x y hxy =>
      hanti (by have := mul_le_mul_of_nonneg_right hxy h0.le; linarith)
    have i1 := (hanti'.antitoneOn (Icc (0 : ℝ) (0 + n))).integral_le_sum
    have i2 := (hanti'.antitoneOn (Icc (0 : ℝ) (0 + n))).sum_le_integral
    have i3 : h * ∫ x in (0 : ℝ)..(0 + n), F (a + x * h) = ∫ t in a..(a + 2 * π), F t := by
      have := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 0 + n) F h a
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_comm h (n : ℝ), hnh] at this
      rw [← this]; simp only [zero_add, mul_comm h]
    have i4 : ∫ t in a..(a + 2 * π), F t
        = (∫ t in a..(a + 2 * π), S.actRate t) - C * ((a + 2 * π) ^ 2 - a ^ 2) := by
      have hc : Continuous fun t : ℝ => 2 * C * t := by fun_prop
      rw [hF, intervalIntegral.integral_sub (integrable_actRate _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_id]
      ring
    have l1 := sum_linear a h n
    rw [hnh] at l1
    have l2 : ∑ i ∈ Finset.range n, F (a + (0 + (i : ℝ)) * h)
        = ∑ i ∈ Finset.range n, S.actRate (a + i * h)
          - 2 * C * ∑ i ∈ Finset.range n, (a + (i : ℝ) * h) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hF, zero_add]
    have l3 : ∑ i ∈ Finset.range n, F (a + (0 + ((i + 1 : ℕ) : ℝ)) * h)
        = ∑ i ∈ Finset.range n, S.actRate (a + i * h)
          - 2 * C * (∑ i ∈ Finset.range n, (a + (i : ℝ) * h) + n * h) := by
      have e1 : ∑ i ∈ Finset.range n, (a + ((i + 1 : ℕ) : ℝ) * h)
          = ∑ i ∈ Finset.range n, (a + (i : ℝ) * h) + n * h := by
        rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [← e1, ← s3, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hF, zero_add]
    have u1 := mul_le_mul_of_nonneg_left i1 h0.le
    have u2 := mul_le_mul_of_nonneg_left i2 h0.le
    rw [i3, i4, l2, mul_sub h] at u1
    rw [i3, i4, l3, mul_sub h] at u2
    have hn2 : (n : ℝ) * h ^ 2 = 2 * π * h := by rw [pow_two, ← mul_assoc, hnh]
    have v1 : h * (2 * C * ∑ i ∈ Finset.range n, (a + (i : ℝ) * h))
        = C * ((a + 2 * π) ^ 2 - a ^ 2) - C * (2 * π * h) := by
      rw [mul_left_comm, l1, hn2]; ring
    have v2 : h * (2 * C * (∑ i ∈ Finset.range n, (a + (i : ℝ) * h) + n * h))
        = C * ((a + 2 * π) ^ 2 - a ^ 2) + C * (2 * π * h) := by
      have : h * (2 * C * (∑ i ∈ Finset.range n, (a + (i : ℝ) * h) + n * h))
          = h * (2 * C * ∑ i ∈ Finset.range n, (a + (i : ℝ) * h)) + 2 * C * (n * h ^ 2) := by ring
      rw [this, v1, hn2]; ring
    have v3 : (n : ℝ) * (S.shiftConst * h ^ 2) = C * (2 * π * h) := by
      rw [mul_left_comm, hn2]
    rw [v1] at u1
    rw [v2] at u2
    rw [v3] at s1 s2
    have w : 8 * π ^ 2 * |C| * (1 / (n : ℝ)) = 2 * (|C| * (2 * π * h)) := by rw [hh]; ring
    have w1 : C * (2 * π * h) ≤ |C| * (2 * π * h) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    rw [w, abs_le]
    constructor <;> linarith
  have hlim : Tendsto (fun n : ℕ => 8 * π ^ 2 * |C| * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_mul (8 * π ^ 2 * |C|)
  have := ge_of_tendsto hlim (eventually_atTop.mpr ⟨7, key⟩)
  exact abs_nonpos_iff.mp this

/-- **Mean-square law.** -/
theorem Symmetric.integral_speed_sq (H : S.Symmetric) (a : ℝ) :
    ∫ t in a..(a + 2 * π), S.speed t ^ 2 = 2 * ∫ t in a..(a + 2 * π), 1 / √(S.c t) := by
  have hc : Continuous fun t => 1 / √(S.c t) :=
    continuous_const.div S.continuous_c.sqrt fun t => (sqrt_pos.mpr (S.pos t)).ne'
  have h1 : (fun t => S.speed t ^ 2) = fun t => 2 * S.actRate t + 2 * (1 / √(S.c t)) := by
    funext t; unfold actRate; ring
  rw [h1, intervalIntegral.integral_add ((integrable_actRate _ _).const_mul 2)
    ((hc.intervalIntegrable _ _).const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, H.integral_actRate, mul_zero, zero_add]

/-- A parabolic orbit launched at `t` has the critical speed. -/
lemma speed_eq {t : ℝ} {z v : ℝ → ℝ} (h : Parabolic (fun s => S.c (t + s)) z v) :
    v 0 = S.speed t := by
  set p : Start := start t (v 0) (h.v_pos 0 le_rfl)
  have hm : Motion S.c t z v := ⟨h.dz, h.dv⟩
  have hp : ∀ s, z s = S.Z p s ∧ v s = S.W p s :=
    motion_unique hm (S.motion p) (r := 0) (by simp [h.z_zero]) (by simp [p, start])
  have h2 : p ∈ S.future .parabolic := by
    refine ⟨fun hr => ?_, fun ⟨_, ε, hε, hv⟩ => ?_⟩
    · obtain ⟨hτ, hz, -, -⟩ := S.launch.spec hr
      have := h.z_pos hτ
      rw [(hp _).1, hz] at this
      exact lt_irrefl _ this
    · obtain ⟨s, h1, h2⟩ := ((h.v_lim.eventually (gt_mem_nhds hε)).and
        (eventually_ge_atTop 0)).exists
      rw [(hp s).2] at h1
      exact absurd (hv s h2) (not_le.mpr h1)
  have h3 := congrArg (fun q : Start => q.1.2) (eq_orbit_of_parabolic h2)
  exact h3

end System

namespace Kepler

variable {e : ℝ} {E : ℝ → ℝ}

lemma integral_inv_dist (K : Kepler e E) (a : ℝ) :
    ∫ t in a..(a + 2 * π), 1 / √(dist2 e E t) = 4 * π := by
  have hpos := e_cos_lt_one K.pos K.lt_one
  have h1 : (fun t => 1 / √(dist2 e E t)) = fun t => 2 * (1 - e * cos (E t))⁻¹ := by
    funext t
    have h2 := hpos (E t)
    unfold dist2
    rw [sqrt_sq (by positivity), one_div_div, div_eq_mul_inv]
  have hc : Continuous fun t => 2 * (1 - e * cos (E t))⁻¹ := by
    have h3 : Continuous fun t => 1 - e * cos (E t) :=
      continuous_const.sub (continuous_const.mul (continuous_cos.comp K.continuous))
    exact continuous_const.mul (h3.inv₀ fun t => (hpos (E t)).ne')
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (K.hasDerivAt t).const_mul 2) (hc.intervalIntegrable _ _), K.apply_add_two_pi]
  ring

/-- **The mean square of the critical launch speed of the Sitnikov problem is `4` at every
eccentricity.**  Units: gravitational constant, total mass and semi-major axis equal to `1`. -/
theorem mean_square (K : Kepler e E) {V : ℝ → ℝ}
    (hV : ∀ t, ∃ z v, Parabolic (fun s => dist2 e E (t + s)) z v ∧ v 0 = V t) (a : ℝ) :
    (∫ t in a..(a + 2 * π), V t ^ 2) / (2 * π) = 4 := by
  have h1 : V = K.system.speed := funext fun t => by
    obtain ⟨z, v, h, h0⟩ := hV t
    rw [← h0]; exact System.speed_eq (S := K.system) h
  have h2 := K.symmetric.integral_speed_sq a
  have h3 : ∫ t in a..(a + 2 * π), 1 / √(K.system.c t) = 4 * π := K.integral_inv_dist a
  rw [h1, h2, h3]
  have := pi_pos
  field_simp

/-- There is such a `V`. -/
theorem exists_critical_speed (K : Kepler e E) :
    ∃ V : ℝ → ℝ, ∀ t, ∃ z v, Parabolic (fun s => dist2 e E (t + s)) z v ∧ v 0 = V t :=
  ⟨K.system.speed, fun t => ⟨_, _, System.parabolic_orbit (S := K.system) t, System.W_zero _ _⟩⟩

end Kepler

end ThreeBody.Sitnikov

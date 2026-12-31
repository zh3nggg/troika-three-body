import ThreeBody.ShiftKernel

/-!
# How the action of the parabolic orbit depends on the date of launch

Moving the parabolic orbit launched at `t` to a nearby date `t ± h` changes the action by
`± h (V²/2 - 1/√c(t)) + O(h²)`, uniformly in `t`, where `V` is the parabolic launch speed.
No derivative of `c` is needed: the shift is moved from `c` to the orbit.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

lemma bell_pos {γ : ℝ} (hγ : 0 < γ) (z : ℝ) : 0 < bell γ z := by unfold bell; positivity

lemma bell_le {a m μ x : ℝ} (hm : 0 < m) (ha : m ≤ a) (hμ : 0 ≤ μ) (hx : μ ≤ x) :
    bell a x ≤ bell m μ := by
  have h1 : μ ^ 2 + m ≤ x ^ 2 + a := add_le_add (pow_le_pow_left₀ hμ hx 2) ha
  have h2 : 0 < μ ^ 2 + m := by positivity
  exact inv_anti₀ (by positivity) (mul_le_mul h1 (sqrt_le_sqrt h1) (sqrt_nonneg _) (h2.le.trans h1))

lemma hasDerivAt_pull {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (pull a) (bell a z - z * slope a z) z := by
  have h : pull a = fun z => z * bell a z := by funext z; simp [pull, bell, div_eq_mul_inv]
  rw [h]
  exact ((hasDerivAt_id' z).mul (hasDerivAt_bell ha z)).congr_deriv (by ring)

lemma pull_lip {a m μ x y : ℝ} (hm : 0 < m) (ha : m ≤ a) (hμ : 0 ≤ μ) (hx : μ ≤ x) (hxy : x ≤ y) :
    |pull a y - pull a x| ≤ 2 * bell m μ * (y - x) := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb : ∀ s ∈ Ici μ, ‖bell a s - s * slope a s‖ ≤ 2 * bell m μ := fun s hs => by
    have h1 := bell_le hm ha hμ hs
    have h2 := bell_pos ha0 s
    have hu : 0 < s ^ 2 + a := by positivity
    have h3 : s * slope a s = 3 * (s ^ 2 / (s ^ 2 + a)) * bell a s := by
      unfold slope bell; field_simp
    have h4 : 0 ≤ s ^ 2 / (s ^ 2 + a) := by positivity
    have h5 : s ^ 2 / (s ^ 2 + a) ≤ 1 := (div_le_one hu).mpr (by linarith)
    rw [Real.norm_eq_abs, h3, abs_le]
    constructor <;> nlinarith
  have := (convex_Ici μ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hasDerivAt_pull ha0 s).hasDerivWithinAt) hb hx (hx.trans hxy : y ∈ Ici μ)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using this

/-- Second-order Taylor bound for the potential above the height `μ`. -/
lemma pot_taylor {a m μ x y : ℝ} (hm : 0 < m) (ha : m ≤ a) (hμ : 0 ≤ μ) (hx : μ ≤ x)
    (hy : μ ≤ y) : pot a x ≤ pot a y - pull a y * (x - y) + bell m μ * (x - y) ^ 2 := by
  have ha0 : 0 < a := hm.trans_le ha
  set G : ℝ → ℝ := fun x => bell m μ * (x - y) ^ 2 - pull a y * (x - y) - pot a x with hG
  have hd : ∀ s, HasDerivAt G (2 * bell m μ * (s - y) - pull a y + pull a s) s := fun s => by
    have h1 : HasDerivAt (fun s => s - y) 1 s := (hasDerivAt_id' s).sub_const y
    refine ((((h1.pow 2).const_mul (bell m μ)).sub (h1.const_mul (pull a y))).sub
      (hasDerivAt_pot ha0 s)).congr_deriv ?_
    simp; ring
  have h0 : G y = -pot a y := by simp [hG]
  have key : G y ≤ G x := by
    rcases le_total y x with h | h
    · refine mono_of_deriv h (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => hd s) fun s hs => ?_
      have := (abs_le.mp (pull_lip hm ha hμ hy hs.1.le)).1
      linarith
    · have := mono_of_deriv (f := fun s => -G s) h
        (fun s _ => (hd s).neg.continuousAt.continuousWithinAt)
        (fun s _ => (hd s).neg) fun s hs => by
          have := (abs_le.mp (pull_lip hm ha hμ (hx.trans hs.1.le) hs.2.le)).1
          linarith
      linarith
  rw [h0] at key
  simp only [hG] at key
  linarith

lemma pot_near {a b m z : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |pot b z - 1 / √a| ≤ (|b - a| + z ^ 2) / (2 * (m * √m)) := by
  have hr : 0 < √m := sqrt_pos.mpr hm
  have key : ∀ A B : ℝ, m ≤ A → A ≤ B → 1 / √A - 1 / √B ≤ (B - A) / (2 * (m * √m)) := by
    intro A B hA hAB
    refine (recip_upper (hm.trans_le hA) hAB).trans ?_
    refine div_le_div_of_nonneg_left (sub_nonneg.mpr hAB) (by positivity) ?_
    have := mul_le_mul hA (sqrt_le_sqrt hA) hr.le (hm.le.trans hA)
    linarith
  have hB : m ≤ z ^ 2 + b := by nlinarith [sq_nonneg z]
  have h1 := le_abs_self (b - a)
  have h2 := neg_abs_le (b - a)
  have h3 : (0 : ℝ) < 2 * (m * √m) := by positivity
  unfold pot
  rcases le_total (z ^ 2 + b) a with h | h
  · have h4 := key _ _ hB h
    have h5 : 0 ≤ 1 / √(z ^ 2 + b) - 1 / √a := sub_nonneg.mpr
      (one_div_le_one_div_of_le (sqrt_pos.mpr (hm.trans_le hB)) (sqrt_le_sqrt h))
    rw [abs_of_nonneg h5]
    exact h4.trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg z]) h3.le)
  · have h4 := key _ _ ha h
    have h5 : 1 / √(z ^ 2 + b) - 1 / √a ≤ 0 := sub_nonpos.mpr
      (one_div_le_one_div_of_le (sqrt_pos.mpr (hm.trans_le ha)) (sqrt_le_sqrt h))
    rw [abs_of_nonpos h5]
    have h6 : z ^ 2 + b - a ≤ |b - a| + z ^ 2 := by linarith
    have h7 := div_le_div_of_nonneg_right h6 h3.le
    linarith

/-- An antiderivative of the bell along an orbit. -/
lemma hasDerivAt_arc {m : ℝ} (hm : 0 < m) {z v : ℝ → ℝ} {s : ℝ} (hz : HasDerivAt z (v s) s) :
    HasDerivAt (fun s => z s / (m * √(z s ^ 2 + m))) (bell m (z s) * v s) s := by
  have hu : 0 < z s ^ 2 + m := by positivity
  have hr : 0 < √(z s ^ 2 + m) := sqrt_pos.mpr hu
  have h1 : HasDerivAt (fun s => z s ^ 2 + m) (2 * z s * v s) s := by
    simpa using (hz.pow 2).add_const m
  refine (hz.div ((h1.sqrt hu.ne').const_mul m) (by positivity)).congr_deriv ?_
  have h2 : z s ^ 2 + m = √(z s ^ 2 + m) ^ 2 := (sq_sqrt hu.le).symm
  have h3 : z s ^ 2 = √(z s ^ 2 + m) ^ 2 - m := by linarith
  unfold bell
  rw [show (z s ^ 2 + m) * √(z s ^ 2 + m) = √(z s ^ 2 + m) ^ 3 by
    rw [pow_succ √(z s ^ 2 + m) 2, sq_sqrt hu.le]]
  set r := √(z s ^ 2 + m)
  field_simp
  linear_combination (-1 : ℝ) * v s * h3

lemma arc_le {m : ℝ} (hm : 0 < m) (z : ℝ) : z / (m * √(z ^ 2 + m)) ≤ 1 / m := by
  have hu : 0 < z ^ 2 + m := by positivity
  have hr : 0 < √(z ^ 2 + m) := sqrt_pos.mpr hu
  rw [div_le_div_iff₀ (by positivity) hm]
  have := (le_abs_self z).trans (abs_le_sqrt_add (z := z) hm)
  nlinarith

namespace Parabolic

variable {d z v : ℝ → ℝ} {m : ℝ}

lemma dv' (h : Parabolic d z v) (s : ℝ) : HasDerivAt v (-pull (d s) (z s)) s :=
  (h.dv s).congr_deriv (by simp [pull, neg_div])

lemma v_anti (h : Parabolic d z v) (hm : 0 < m) (hd : ∀ s, m ≤ d s) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) : v s ≤ v r := by
  have := mono_of_deriv (f := fun s => -v s) hrs
    (fun t _ => h.cont_v.neg.continuousAt.continuousWithinAt)
    (fun t _ => (h.dv' t).neg) fun t ht => by
      rw [neg_neg]; exact pull_nonneg (hm.trans_le (hd t)) (h.z_nonneg (hr.trans ht.1.le))
  linarith

lemma v_drop (h : Parabolic d z v) (hm : 0 < m) (hd : ∀ s, m ≤ d s) {s l : ℝ} (hl : 0 ≤ l) :
    v s ≤ v (s + l) + l / m := by
  have := mono_of_deriv (f := fun r => v r + 1 / m * r) (a := s) (b := s + l) (by linarith)
    (fun t _ => (h.cont_v.add (by fun_prop)).continuousAt.continuousWithinAt)
    (fun t _ => (h.dv' t).add ((hasDerivAt_id' t).const_mul (1 / m))) fun t _ => by
      have := (abs_le.mp (abs_pull_le (z := z t) hm (hd t))).2
      linarith
  have h2 : l / m = 1 / m * l := by ring
  rw [h2]; linarith

lemma rise_le (h : Parabolic d z v) (hm : 0 < m) (hd : ∀ s, m ≤ d s) {s l : ℝ} (hs : 0 ≤ s)
    (hl : 0 ≤ l) : z (s + l) - z s ≤ l * v s := by
  have := mono_of_deriv (f := fun r => v s * r - z r) (a := s) (b := s + l) (by linarith)
    (fun t _ => ((by fun_prop : Continuous fun r => v s * r).sub
      h.cont_z).continuousAt.continuousWithinAt)
    (fun t _ => ((hasDerivAt_id' t).const_mul (v s)).sub (h.dz t)) fun t ht => by
      linarith [h.v_anti hm hd hs ht.1.le]
  linarith

lemma le_rise (h : Parabolic d z v) (hm : 0 < m) (hd : ∀ s, m ≤ d s) {s l : ℝ} (hs : 0 ≤ s)
    (hl : 0 ≤ l) : l * v (s + l) ≤ z (s + l) - z s := by
  have := mono_of_deriv (f := fun r => z r - v (s + l) * r) (a := s) (b := s + l) (by linarith)
    (fun t _ => (h.cont_z.sub
      (by fun_prop : Continuous fun r => v (s + l) * r)).continuousAt.continuousWithinAt)
    (fun t _ => (h.dz t).sub ((hasDerivAt_id' t).const_mul (v (s + l)))) fun t ht => by
      linarith [h.v_anti hm hd (hs.trans ht.1.le) ht.2.le]
  linarith

lemma v_zero_le (h : Parabolic d z v) (hm : 0 < m) (hd : ∀ s, m ≤ d s) : v 0 ≤ 1 / √m + 1 := by
  have h1 := h.energy_nonpos hm le_rfl hd
  have h2 : 0 < 1 / √m := by positivity
  simp only [energy, h.z_zero] at h1
  norm_num at h1 h2 ⊢
  nlinarith [h.v_pos 0 le_rfl]

end Parabolic

namespace System

variable (S : System)

/-- The constant in the second-order term. -/
noncomputable def shiftConst : ℝ :=
  2 * (1 / √S.m + 1) / S.m + (S.L + (1 / √S.m + 1) ^ 2) / (2 * (S.m * √S.m))

lemma continuous_c : Continuous S.c := by
  have : LipschitzWith ⟨S.L, S.L_nonneg⟩ S.c := LipschitzWith.of_dist_le_mul fun x y => S.lip x y
  exact this.continuous

variable {S}

/-- The potential during the first moments after the launch. -/
lemma pot_start {t t' h : ℝ} {z v : ℝ → ℝ} (hP : Parabolic (fun s => S.c (t + s)) z v)
    (_h0 : 0 ≤ h) (h1 : h ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 h) (ht : |t' - t| ≤ h) :
    |pot (S.c t') (z s) - 1 / √(S.c t)|
      ≤ (S.L + (1 / √S.m + 1) ^ 2) / (2 * (S.m * √S.m)) * h := by
  have hm := S.m_pos
  have hr : 0 < √S.m := sqrt_pos.mpr hm
  have hd : ∀ s, S.m ≤ (fun s => S.c (t + s)) s := fun s => S.lower _
  refine (pot_near hm (S.lower t) (S.lower t')).trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h2 := (S.lip t' t).trans (mul_le_mul_of_nonneg_left ht S.L_nonneg)
  have h3 := hP.rise_le hm hd (s := 0) (l := s) le_rfl hs.1
  rw [zero_add, hP.z_zero, sub_zero] at h3
  have h4 := hP.v_zero_le hm hd
  have h5 := hP.v_pos 0 le_rfl
  have h6 : z s ≤ h * (1 / √S.m + 1) := h3.trans (mul_le_mul hs.2 h4 h5.le (hs.1.trans hs.2))
  have h7 := pow_le_pow_left₀ (hP.z_nonneg hs.1) h6 2
  have h8 : h ^ 2 ≤ h := by nlinarith [hs.1.trans hs.2]
  rw [mul_pow] at h7
  have h9 := mul_le_mul_of_nonneg_right h8 (sq_nonneg (1 / √S.m + 1))
  linarith

section Shift

variable {t h T : ℝ} {z v : ℝ → ℝ}

/-- Moving the parabolic orbit to a later date. -/
theorem shift_later (hP : Parabolic (fun s => S.c (t + s)) z v) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, pot (S.c (t + h + s)) (z s)) - ∫ s in (0 : ℝ)..T, pot (S.c (t + s)) (z s)
      ≤ h * (v 0 ^ 2 / 2 - 1 / √(S.c t)) + S.shiftConst * h ^ 2 + pot S.m (z T) := by
  have hm := S.m_pos
  have hr : 0 < √S.m := sqrt_pos.mpr hm
  have hd : ∀ s, S.m ≤ (fun s => S.c (t + s)) s := fun s => S.lower _
  have hcc := S.continuous_c
  have hzc := hP.cont_z
  set u : ℝ → ℝ := fun s => pot (S.c (t + s)) (z s) with hu
  have huc : Continuous u := continuous_pot (fun s => S.pos _) (by fun_prop) hzc
  have hwc : Continuous fun s => pot (S.c (t + h + s)) (z s) :=
    continuous_pot (fun s => S.pos _) (by fun_prop) hzc
  have hush : Continuous fun s => u (s + h) := huc.comp (by fun_prop)
  have e1 : ∫ s in (0 : ℝ)..T, u (s + h)
      = (∫ s in (0 : ℝ)..T, u s) + (∫ s in T..(T + h), u s) - ∫ s in (0 : ℝ)..h, u s := by
    have i1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (huc.intervalIntegrable 0 T) (huc.intervalIntegrable T (T + h))
    have i2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (huc.intervalIntegrable 0 h) (huc.intervalIntegrable h (T + h))
    rw [intervalIntegral.integral_comp_add_right u h, zero_add]
    linarith
  -- the end
  have e2 : ∫ s in T..(T + h), u s ≤ pot S.m (z T) := by
    have h2 : ∀ s ∈ Icc T (T + h), u s ≤ pot S.m (z T) := fun s hs => by
      have h3 : z T ≤ z s := by
        have := hP.le_rise hm hd (s := T) (l := s - T) hT (sub_nonneg.mpr hs.1)
        rw [add_sub_cancel] at this
        have := mul_nonneg (sub_nonneg.mpr hs.1) (hP.v_pos s (hT.trans hs.1)).le
        linarith
      have h4 : 0 < z T ^ 2 + S.m := by positivity
      exact one_div_le_one_div_of_le (sqrt_pos.mpr h4)
        (sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (hP.z_nonneg hT) h3 2) (S.lower _)))
    have h3 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : T ≤ T + h)
      (huc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) h2
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h3
    have h4 : 0 < pot S.m (z T) := by unfold pot; positivity
    nlinarith
  -- the beginning
  have e3 : h * (1 / √(S.c t)) - (S.L + (1 / √S.m + 1) ^ 2) / (2 * (S.m * √S.m)) * h ^ 2
      ≤ ∫ s in (0 : ℝ)..h, u s := by
    have h2 : ∀ s ∈ Icc 0 h, 1 / √(S.c t)
        - (S.L + (1 / √S.m + 1) ^ 2) / (2 * (S.m * √S.m)) * h ≤ u s := fun s hs => by
      have := (abs_le.mp (pot_start hP h0 h1 hs (t' := t + s) (by
        rw [add_sub_cancel_left, abs_of_nonneg hs.1]; exact hs.2))).1
      linarith
    have h3 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h0 (continuous_const.intervalIntegrable _ _)
      (huc.intervalIntegrable _ _) h2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h3
    linarith
  -- the middle
  have hv0 := hP.v_pos 0 le_rfl
  have e4 : ∫ s in (0 : ℝ)..T, (pot (S.c (t + h + s)) (z s) - u (s + h))
      ≤ h * (v 0 ^ 2 / 2) + 2 * v 0 / S.m * h ^ 2 := by
    have hK : ∀ s, HasDerivAt (fun s => -(h / 2) * v (s + h) ^ 2 - h ^ 2 / S.m * v (s + h)
        + h ^ 2 * v 0 * (z s / (S.m * √(z s ^ 2 + S.m))))
        ((h * v (s + h) + h ^ 2 / S.m) * pull (S.c (t + (s + h))) (z (s + h))
          + h ^ 2 * v 0 * (bell S.m (z s) * v s)) s := fun s => by
      have h2 := (hP.dv' (s + h)).comp_add_const s h
      refine ((((h2.pow 2).const_mul (-(h / 2))).sub (h2.const_mul (h ^ 2 / S.m))).add
        ((hasDerivAt_arc hm (hP.dz s)).const_mul (h ^ 2 * v 0))).congr_deriv ?_
      simp; ring
    refine (le_of_deriv_le hT (hwc.sub hush) hK fun s hs => ?_).trans ?_
    · have hz := hP.z_nonneg hs.1.le
      have h2 := hP.rise_le hm hd (s := s) (l := h) hs.1.le h0
      have h3 := hP.le_rise hm hd (s := s) (l := h) hs.1.le h0
      have h4 := hP.v_drop hm hd (s := s) (l := h) h0
      have h5 := hP.v_pos (s + h) (by linarith [hs.1])
      have h6 := hP.v_pos s hs.1.le
      have h7 := hP.v_anti hm hd (r := 0) le_rfl hs.1.le
      have h8 : 0 ≤ z (s + h) - z s := le_trans (by positivity) h3
      have h9 := pot_taylor (a := S.c (t + (s + h))) (x := z s) (y := z (s + h)) hm (S.lower _) hz
        le_rfl (by linarith)
      have h10 : t + h + s = t + (s + h) := by ring
      have hp := pull_nonneg (S.pos (t + (s + h))) (h8.trans (by linarith : _ ≤ z (s + h)))
      have hb := bell_pos hm (z s)
      have h11 : z (s + h) - z s ≤ h * v (s + h) + h ^ 2 / S.m := by
        have := mul_le_mul_of_nonneg_left h4 h0
        have h12 : h * (v (s + h) + h / S.m) = h * v (s + h) + h ^ 2 / S.m := by ring
        linarith
      have h12 := mul_le_mul_of_nonneg_left h11 hp
      have h13 : (z s - z (s + h)) ^ 2 ≤ h ^ 2 * v 0 * v s := by
        have h14 := pow_le_pow_left₀ h8 h2 2
        have h15 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 h6.le) (sq_nonneg h)
        nlinarith
      have h14 := mul_le_mul_of_nonneg_left h13 hb.le
      simp only [Pi.sub_apply, hu, h10]
      nlinarith
    · have h2 := arc_le hm (z T)
      have h3 := hP.v_pos (T + h) (by linarith)
      have h4 := hP.v_pos h h0
      have h5 := hP.v_anti hm hd (r := 0) le_rfl h0
      have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ h ^ 2 * v 0)
      have h7 : 0 ≤ h ^ 2 / S.m := by positivity
      have h8 := mul_le_mul_of_nonneg_left h5 h7
      have h9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4.le h5 2) (by positivity : 0 ≤ h / 2)
      have h10 : 0 ≤ h / 2 * v (T + h) ^ 2 := by positivity
      have h11 : 0 ≤ h ^ 2 / S.m * v (T + h) := by positivity
      have h12 : 2 * v 0 / S.m * h ^ 2 = h ^ 2 / S.m * v 0 + h ^ 2 * v 0 * (1 / S.m) := by ring
      simp only [zero_add, hP.z_zero, zero_div, mul_zero, add_zero]
      rw [h12]
      linarith
  rw [intervalIntegral.integral_sub (hwc.intervalIntegrable _ _) (hush.intervalIntegrable _ _),
    e1] at e4
  have h2 := hP.v_zero_le hm hd
  have h3 : 2 * v 0 / S.m ≤ 2 * (1 / √S.m + 1) / S.m :=
    div_le_div_of_nonneg_right (by linarith) hm.le
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg h)
  unfold shiftConst
  linarith

/-- Moving the parabolic orbit to an earlier date. -/
theorem shift_earlier (hP : Parabolic (fun s => S.c (t + s)) z v) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hT : h ≤ T) :
    (∫ s in (0 : ℝ)..T, pot (S.c (t - h + s)) (z s)) - ∫ s in (0 : ℝ)..T, pot (S.c (t + s)) (z s)
      ≤ -(h * (v 0 ^ 2 / 2 - 1 / √(S.c t))) + S.shiftConst * h ^ 2 + v (T - h) ^ 2 := by
  have hm := S.m_pos
  have hr : 0 < √S.m := sqrt_pos.mpr hm
  have hd : ∀ s, S.m ≤ (fun s => S.c (t + s)) s := fun s => S.lower _
  have hcc := S.continuous_c
  have hzc := hP.cont_z
  have hT0 : 0 ≤ T - h := sub_nonneg.mpr hT
  set u : ℝ → ℝ := fun s => pot (S.c (t + s)) (z s) with hu
  set w : ℝ → ℝ := fun s => pot (S.c (t - h + s)) (z s) with hw
  have huc : Continuous u := continuous_pot (fun s => S.pos _) (by fun_prop) hzc
  have hwc : Continuous w := continuous_pot (fun s => S.pos _) (by fun_prop) hzc
  have hwsh : Continuous fun s => w (s + h) := hwc.comp (by fun_prop)
  have e1 : ∫ s in (0 : ℝ)..(T - h), w (s + h)
      = (∫ s in (0 : ℝ)..T, w s) - ∫ s in (0 : ℝ)..h, w s := by
    have i2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hwc.intervalIntegrable 0 h) (hwc.intervalIntegrable h T)
    rw [intervalIntegral.integral_comp_add_right w h, zero_add, sub_add_cancel]
    linarith
  have e2 : ∫ s in (0 : ℝ)..(T - h), u s ≤ ∫ s in (0 : ℝ)..T, u s := by
    have i2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (huc.intervalIntegrable 0 (T - h)) (huc.intervalIntegrable (T - h) T)
    have : 0 ≤ ∫ s in (T - h)..T, u s :=
      intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (by linarith) fun s _ => by
        simp only [hu, pot]; positivity
    linarith
  have e3 : ∫ s in (0 : ℝ)..h, w s
      ≤ h * (1 / √(S.c t)) + (S.L + (1 / √S.m + 1) ^ 2) / (2 * (S.m * √S.m)) * h ^ 2 := by
    have h2 : ∀ s ∈ Icc 0 h, w s ≤ 1 / √(S.c t)
        + (S.L + (1 / √S.m + 1) ^ 2) / (2 * (S.m * √S.m)) * h := fun s hs => by
      have := (abs_le.mp (pot_start hP h0 h1 hs (t' := t - h + s) (by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]))).2
      linarith
    have h3 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h0 (hwc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) h2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h3
    linarith
  have hv0 := hP.v_pos 0 le_rfl
  have e4 : ∫ s in (0 : ℝ)..(T - h), (w (s + h) - u s)
      ≤ -(h * (v 0 ^ 2 / 2)) + 2 * v 0 / S.m * h ^ 2 + v (T - h) ^ 2 := by
    have hK : ∀ s, HasDerivAt (fun s => (h / 2) * v s ^ 2 - h ^ 2 / S.m * v s
        + h ^ 2 * v 0 * (z s / (S.m * √(z s ^ 2 + S.m))))
        ((h ^ 2 / S.m - h * v s) * pull (S.c (t + s)) (z s)
          + h ^ 2 * v 0 * (bell S.m (z s) * v s)) s := fun s => by
      have h2 := hP.dv' s
      refine ((((h2.pow 2).const_mul (h / 2)).sub (h2.const_mul (h ^ 2 / S.m))).add
        ((hasDerivAt_arc hm (hP.dz s)).const_mul (h ^ 2 * v 0))).congr_deriv ?_
      simp; ring
    refine (le_of_deriv_le hT0 (hwsh.sub huc) hK fun s hs => ?_).trans ?_
    · have hz := hP.z_nonneg hs.1.le
      have h2 := hP.rise_le hm hd (s := s) (l := h) hs.1.le h0
      have h3 := hP.le_rise hm hd (s := s) (l := h) hs.1.le h0
      have h4 := hP.v_drop hm hd (s := s) (l := h) h0
      have h5 := hP.v_pos (s + h) (by linarith [hs.1])
      have h6 := hP.v_pos s hs.1.le
      have h7 := hP.v_anti hm hd (r := 0) le_rfl hs.1.le
      have h8 : 0 ≤ z (s + h) - z s := le_trans (by positivity) h3
      have h9 := pot_taylor (a := S.c (t + s)) (x := z (s + h)) (y := z s) hm (S.lower _) hz
        (by linarith) le_rfl
      have h10 : t - h + (s + h) = t + s := by ring
      have hp := pull_nonneg (S.pos (t + s)) hz
      have hb := bell_pos hm (z s)
      have h11 : h * v s - h ^ 2 / S.m ≤ z (s + h) - z s := by
        have := mul_le_mul_of_nonneg_left h4 h0
        have h12 : h * (v (s + h) + h / S.m) = h * v (s + h) + h ^ 2 / S.m := by ring
        linarith
      have h12 := mul_le_mul_of_nonneg_left h11 hp
      have h13 : (z (s + h) - z s) ^ 2 ≤ h ^ 2 * v 0 * v s := by
        have h14 := pow_le_pow_left₀ h8 h2 2
        have h15 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 h6.le) (sq_nonneg h)
        nlinarith
      have h14 := mul_le_mul_of_nonneg_left h13 hb.le
      simp only [Pi.sub_apply, hu, hw, h10]
      nlinarith
    · have h2 := arc_le hm (z (T - h))
      have h3 := hP.v_pos (T - h) hT0
      have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ h ^ 2 * v 0)
      have h11 : 0 ≤ h ^ 2 / S.m * v (T - h) := by positivity
      have h12 : 2 * v 0 / S.m * h ^ 2 = h ^ 2 / S.m * v 0 + h ^ 2 * v 0 * (1 / S.m) := by ring
      have h13 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v (T - h)))
      simp only [hP.z_zero, zero_div, mul_zero, add_zero]
      rw [h12]
      nlinarith [sq_nonneg (v (T - h))]
  rw [intervalIntegral.integral_sub (hwsh.intervalIntegrable _ _) (huc.intervalIntegrable _ _),
    e1] at e4
  have h2 := hP.v_zero_le hm hd
  have h3 : 2 * v 0 / S.m ≤ 2 * (1 / √S.m + 1) / S.m :=
    div_le_div_of_nonneg_right (by linarith) hm.le
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg h)
  unfold shiftConst
  linarith

end Shift

end System

end ThreeBody.Sitnikov

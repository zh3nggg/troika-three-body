import ThreeBody.ShiftCalibration
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The four-point inequality

`k(z) = (z² + γ)^{-3/2}` is bell-shaped, not convex.  Nevertheless
`k x₁ + k x₄ > k x₂ + k x₃` for `0 ≤ x₁ < x₂ ≤ x₃ ≤ x₄` with `x₄ - x₃ ≤ x₂ - x₁`, as soon as
`x₂ ≥ √γ/2` and `x₃ ≥ 0.955 √γ`.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

/-- The bell `(z² + γ)^{-3/2}`. -/
noncomputable def bell (γ z : ℝ) : ℝ := ((z ^ 2 + γ) * √(z ^ 2 + γ))⁻¹

/-- Minus the derivative of the bell. -/
noncomputable def slope (γ z : ℝ) : ℝ := 3 * z / ((z ^ 2 + γ) ^ 2 * √(z ^ 2 + γ))

variable {γ : ℝ}

lemma hasDerivAt_bell (hγ : 0 < γ) (z : ℝ) : HasDerivAt (bell γ) (-slope γ z) z := by
  have hu : 0 < z ^ 2 + γ := by positivity
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + γ) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const γ
  refine ((hasDerivAt_kernel hu).comp z h2).congr_deriv ?_
  unfold slope; field_simp

lemma slope_nonneg (hγ : 0 < γ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ slope γ z := by
  unfold slope; positivity

lemma slope_sq (hγ : 0 < γ) (z : ℝ) : slope γ z ^ 2 = 9 * (z ^ 2 / (z ^ 2 + γ) ^ 5) := by
  have hu : 0 < z ^ 2 + γ := by positivity
  rw [slope, div_pow, mul_pow, mul_pow, sq_sqrt hu.le]; ring

lemma hasDerivAt_ratio (hγ : 0 < γ) {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (fun q => q / (q + γ) ^ 5) ((γ - 4 * q) / (q + γ) ^ 6) q := by
  have hu : 0 < q + γ := by positivity
  have hne : (q + γ) ^ 5 ≠ 0 := by positivity
  refine ((hasDerivAt_id' q).div (((hasDerivAt_id' q).add_const γ).pow 5) hne).congr_deriv ?_
  simp; field_simp; ring

lemma ratio_mono (hγ : 0 < γ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 4 * q ≤ γ) :
    p / (p + γ) ^ 5 ≤ q / (q + γ) ^ 5 :=
  mono_of_deriv (f := fun q => q / (q + γ) ^ 5) hpq
    (fun x hx => (hasDerivAt_ratio hγ (hp.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_ratio hγ (hp.trans hx.1.le)) fun x hx =>
      div_nonneg (by linarith [hx.2]) (by have := hp.trans hx.1.le; positivity)

lemma ratio_anti (hγ : 0 < γ) {p q : ℝ} (hpq : p < q) (hp : γ ≤ 4 * p) :
    q / (q + γ) ^ 5 < p / (p + γ) ^ 5 := by
  have hp0 : 0 < p := by linarith
  have h := strictAntiOn_of_deriv_neg (f := fun q => q / (q + γ) ^ 5) (convex_Icc p q)
    (fun x hx => (hasDerivAt_ratio hγ (hp0.le.trans hx.1)).continuousAt.continuousWithinAt)
    fun x hx => by
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hp0.trans hx.1
      rw [(hasDerivAt_ratio hγ hx0.le).deriv]
      exact div_neg_of_neg_of_pos (by linarith [hx.1]) (by positivity)
  exact h ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq

lemma slope_le_iff (hγ : 0 < γ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    slope γ x ≤ slope γ y ↔ x ^ 2 / (x ^ 2 + γ) ^ 5 ≤ y ^ 2 / (y ^ 2 + γ) ^ 5 := by
  rw [← pow_le_pow_iff_left₀ (slope_nonneg hγ hx) (slope_nonneg hγ hy) two_ne_zero, slope_sq hγ,
    slope_sq hγ]
  constructor <;> intro h <;> linarith

lemma slope_mono (hγ : 0 < γ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 4 * y ^ 2 ≤ γ) :
    slope γ x ≤ slope γ y :=
  (slope_le_iff hγ hx (hx.trans hxy)).mpr
    (ratio_mono hγ (sq_nonneg _) (pow_le_pow_left₀ hx hxy 2) hy)

lemma slope_anti (hγ : 0 < γ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hx' : γ ≤ 4 * x ^ 2) :
    slope γ y < slope γ x := by
  have h := ratio_anti hγ (pow_lt_pow_left₀ hxy hx two_ne_zero) hx'
  by_contra hc
  exact absurd ((slope_le_iff hγ hx (hx.trans hxy.le)).mp (not_lt.mp hc)) (not_le.mpr h)

/-- The chord from `0` to `√γ/2` is steeper than the bell is at `0.955 √γ`. -/
lemma chord_zero {r : ℝ} (hr : 0 < r) :
    bell (r ^ 2) (r / 2) + slope (r ^ 2) (0.955 * r) * (r / 2) < bell (r ^ 2) 0 := by
  have h1 : √((r / 2) ^ 2 + r ^ 2) = √1.25 * r := by
    rw [show (r / 2) ^ 2 + r ^ 2 = 1.25 * r ^ 2 by ring, sqrt_mul (by norm_num), sqrt_sq hr.le]
  have h2 : √((0.955 * r) ^ 2 + r ^ 2) = √1.912025 * r := by
    rw [show (0.955 * r) ^ 2 + r ^ 2 = 1.912025 * r ^ 2 by ring, sqrt_mul (by norm_num),
      sqrt_sq hr.le]
  have h3 : √((0 : ℝ) ^ 2 + r ^ 2) = r := by simp [sqrt_sq hr.le]
  have h4 : (1.11803 : ℝ) ≤ √1.25 := le_sqrt_of_sq_le (by norm_num)
  have h5 : (1.38275 : ℝ) ≤ √1.912025 := le_sqrt_of_sq_le (by norm_num)
  have h6 : (0 : ℝ) < √1.25 := by positivity
  have h7 : (0 : ℝ) < √1.912025 := by positivity
  have e1 : bell (r ^ 2) (r / 2) = 1 / (1.25 * √1.25) * (1 / r ^ 3) := by
    unfold bell; rw [h1]; field_simp; ring
  have e2 : slope (r ^ 2) (0.955 * r) * (r / 2)
      = 1.4325 / (1.912025 ^ 2 * √1.912025) * (1 / r ^ 3) := by
    unfold slope; rw [h2, show (0.955 * r) ^ 2 + r ^ 2 = 1.912025 * r ^ 2 by ring]
    field_simp; ring
  have e3 : bell (r ^ 2) 0 = 1 * (1 / r ^ 3) := by
    unfold bell; rw [h3]; field_simp; ring
  rw [e1, e2, e3, ← add_mul]
  refine mul_lt_mul_of_pos_right ?_ (by positivity)
  have h8 : 1 / (1.25 * √1.25) ≤ 0.7156 := by
    rw [div_le_iff₀ (by positivity)]; norm_num at h4 ⊢; linarith
  have h9 : 1.4325 / (1.912025 ^ 2 * √1.912025) ≤ 0.2834 := by
    rw [div_le_iff₀ (by positivity)]; norm_num at h5 ⊢; linarith
  norm_num at h8 h9 ⊢; linarith

/-- **Chords are steep.**  If `√γ/2 ≤ x₂ ≤ x₃` and `x₃ ≥ 0.955 √γ`, then every chord of the bell
from `x₁ < x₂` to `x₂` is steeper than the bell is at `x₃`. -/
lemma chord_below (hγ : 0 < γ) {x₁ x₂ x₃ : ℝ} (h0 : 0 ≤ x₁) (h12 : x₁ < x₂) (h23 : x₂ ≤ x₃)
    (h2 : γ ≤ 4 * x₂ ^ 2) (h3 : 0.912025 * γ ≤ x₃ ^ 2) :
    slope γ x₃ * (x₂ - x₁) < bell γ x₁ - bell γ x₂ := by
  have hx₂ : 0 < x₂ := h0.trans_lt h12
  have hd : ∀ s, HasDerivAt (fun s => bell γ s + slope γ x₃ * s) (-slope γ s + slope γ x₃) s :=
    fun s => ((hasDerivAt_bell hγ s).add ((hasDerivAt_id' s).const_mul (slope γ x₃))).congr_deriv
      (by ring)
  have hbig : ∀ s, 0 ≤ s → γ ≤ 4 * s ^ 2 → s < x₃ → slope γ x₃ < slope γ s := fun s hs h4 h5 =>
    slope_anti hγ hs h5 h4
  rcases le_or_gt (slope γ x₁) (slope γ x₃) with h | h
  · -- to the left of `x₁` the slope is even smaller
    have hx' : ∀ s ∈ Ioo 0 x₁, slope γ s ≤ slope γ x₃ := fun s hs => by
      rcases le_total (4 * x₁ ^ 2) γ with h1 | h1
      · exact (slope_mono hγ hs.1.le hs.2.le h1).trans h
      · exact absurd h (not_le.mpr (hbig x₁ h0 h1 (h12.trans_le h23)))
    have k1 := mono_of_deriv h0 (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => hd s) fun s hs => by linarith [hx' s hs]
    -- from `√γ/2` to `x₂`
    set r := √γ with hr
    have hr0 : 0 < r := sqrt_pos.mpr hγ
    have hrγ : r ^ 2 = γ := sq_sqrt hγ.le
    have hr2 : r / 2 ≤ x₂ := by
      refine le_of_sq_le_sq ?_ hx₂.le
      rw [div_pow, hrγ]; linarith
    have hr3 : 0.955 * r ≤ x₃ := by
      refine le_of_sq_le_sq ?_ (hx₂.le.trans h23)
      rw [mul_pow, hrγ]; norm_num at h3 ⊢; linarith
    have k2 := mono_of_deriv (f := fun s => -(bell γ s + slope γ x₃ * s)) hr2
      (fun s _ => (hd s).neg.continuousAt.continuousWithinAt)
      (fun s _ => (hd s).neg) fun s hs => by
        have h5 : r ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hr0.le (by linarith [hs.1]) 2
        have := hbig s (by linarith [hs.1]) (by rw [hrγ] at h5; linarith) (hs.2.trans_le h23)
        linarith
    have k3 := chord_zero hr0
    rw [hrγ] at k3
    have k4 : slope γ x₃ ≤ slope γ (0.955 * r) := by
      rcases hr3.eq_or_lt with h5 | h5
      · rw [h5]
      · exact (slope_anti hγ (by positivity) h5 (by rw [mul_pow, hrγ]; norm_num; linarith)).le
    have k5 := mul_le_mul_of_nonneg_right k4 (by positivity : 0 ≤ r / 2)
    simp only [mul_zero, add_zero] at k1
    linarith
  · have hx' : ∀ s ∈ Ioo x₁ x₂, slope γ x₃ < slope γ s := fun s hs => by
      have hs0 := h0.trans hs.1.le
      rcases le_total (4 * s ^ 2) γ with h1 | h1
      · exact h.trans_le (slope_mono hγ h0 hs.1.le h1)
      · exact hbig s hs0 h1 (hs.2.trans_le h23)
    have k1 := strictAntiOn_of_deriv_neg (f := fun s => bell γ s + slope γ x₃ * s) (convex_Icc x₁ x₂)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hd s).deriv]; linarith [hx' s hs]
    have k2 := k1 ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12
    simp only at k2
    linarith

/-- Beyond `x₃` the bell is less steep than at `x₃`. -/
lemma chord_above (hγ : 0 < γ) {x₃ x₄ : ℝ} (h0 : 0 ≤ x₃) (h34 : x₃ ≤ x₄)
    (h : γ ≤ 4 * x₃ ^ 2) : bell γ x₃ - bell γ x₄ ≤ slope γ x₃ * (x₄ - x₃) := by
  have hd : ∀ s, HasDerivAt (fun s => bell γ s + slope γ x₃ * s) (-slope γ s + slope γ x₃) s :=
    fun s => ((hasDerivAt_bell hγ s).add ((hasDerivAt_id' s).const_mul (slope γ x₃))).congr_deriv
      (by ring)
  have h1 := mono_of_deriv h34 (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => hd s) fun s hs => by
      linarith [slope_anti hγ h0 hs.1 h]
  linarith

lemma four_points (hγ : 0 < γ) {x₁ x₂ x₃ x₄ : ℝ} (h0 : 0 ≤ x₁) (h12 : x₁ < x₂) (h23 : x₂ ≤ x₃)
    (h34 : x₃ ≤ x₄) (hsum : x₄ - x₃ ≤ x₂ - x₁) (h2 : γ ≤ 4 * x₂ ^ 2)
    (h3 : 0.912025 * γ ≤ x₃ ^ 2) : bell γ x₂ + bell γ x₃ < bell γ x₁ + bell γ x₄ := by
  have hx₃ := (h0.trans h12.le).trans h23
  have k1 := chord_below hγ h0 h12 h23 h2 h3
  have k2 := chord_above hγ hx₃ h34 (by norm_num at h3; linarith)
  have k3 := mul_le_mul_of_nonneg_left hsum (slope_nonneg hγ hx₃)
  linarith

lemma hasDerivAt_pot_dist {x : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun γ => pot γ x) (-(bell γ x) / 2) γ := by
  have hA : 0 < x ^ 2 + γ := by positivity
  have h2 : HasDerivAt (fun t : ℝ => x ^ 2 + t) 1 γ := (hasDerivAt_id γ).const_add _
  have h3 := (h2.sqrt hA.ne').inv (sqrt_pos.mpr hA).ne'
  have h5 : (fun γ => pot γ x) = fun t => (√(x ^ 2 + t))⁻¹ := by funext t; simp [pot]
  rw [h5]
  refine h3.congr_deriv ?_
  have h4 : √(x ^ 2 + γ) ≠ 0 := (sqrt_pos.mpr hA).ne'
  rw [sq_sqrt hA.le, bell]
  field_simp

/-- The four-point combination of the potential decreases with the distance of the primaries. -/
lemma four_points_pot {a b : ℝ} (ha : 0 < a) (hab : a < b) {x₁ x₂ x₃ x₄ : ℝ} (h0 : 0 ≤ x₁)
    (h12 : x₁ < x₂) (h23 : x₂ ≤ x₃) (h34 : x₃ ≤ x₄) (hsum : x₄ - x₃ ≤ x₂ - x₁)
    (h2 : b ≤ 4 * x₂ ^ 2) (h3 : 0.912025 * b ≤ x₃ ^ 2) :
    pot b x₁ + pot b x₄ - pot b x₂ - pot b x₃ < pot a x₁ + pot a x₄ - pot a x₂ - pot a x₃ := by
  have hd : ∀ γ, 0 < γ → HasDerivAt (fun γ => pot γ x₁ + pot γ x₄ - pot γ x₂ - pot γ x₃)
      (-(bell γ x₁) / 2 + -(bell γ x₄) / 2 - -(bell γ x₂) / 2 - -(bell γ x₃) / 2) γ := fun γ hγ =>
    (((hasDerivAt_pot_dist hγ).add (hasDerivAt_pot_dist hγ)).sub (hasDerivAt_pot_dist hγ)).sub
      (hasDerivAt_pot_dist hγ)
  have h1 := strictAntiOn_of_deriv_neg
    (f := fun γ => pot γ x₁ + pot γ x₄ - pot γ x₂ - pot γ x₃) (convex_Icc a b)
    (fun s hs => (hd s (ha.trans_le hs.1)).continuousAt.continuousWithinAt) fun s hs => by
      rw [interior_Icc] at hs
      have hs0 := ha.trans hs.1
      rw [(hd s hs0).deriv]
      linarith [four_points hs0 h0 h12 h23 h34 hsum (by linarith [hs.2])
        (by linarith [hs.2])]
  exact h1 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

namespace Parabolic

variable {d z v : ℝ → ℝ}

/-- **A clock.**  If the primaries stay within `R`, the parabolic orbit climbs at least as fast as
this inequality says. -/
lemma clock (h : Parabolic d z v) (hd : ∀ s, 0 < d s) {R : ℝ} (hR : 0 < R)
    (hdR : ∀ s, d s ≤ R ^ 2) {T : ℝ} (hs : 0 ≤ T) :
    12 * √2 * (R * √R) * T ≤ 12 * R ^ 2 * z T + z T ^ 3 := by
  have hrR : 0 < √R := sqrt_pos.mpr hR
  have key := mono_of_deriv (f := fun t => 12 * R ^ 2 * z t + z t ^ 3 - 12 * √2 * (R * √R) * t)
    (f' := fun t => (12 * R ^ 2 + 3 * z t ^ 2) * v t - 12 * √2 * (R * √R)) hs
    (fun t _ => by
      have hzc := h.cont_z
      exact (by fun_prop : Continuous fun t => 12 * R ^ 2 * z t + z t ^ 3
        - 12 * √2 * (R * √R) * t).continuousAt.continuousWithinAt)
    (fun t _ => by
      refine ((((h.dz t).const_mul (12 * R ^ 2)).add ((h.dz t).pow 3)).sub
        ((hasDerivAt_id t).const_mul (12 * √2 * (R * √R)))).congr_deriv ?_
      simp; ring) fun t ht => ?_
  · simp only [h.z_zero] at key
    norm_num at key; linarith
  · have hz := h.z_nonneg ht.1.le
    have hv := h.v_pos t ht.1.le
    have hu : 0 < z t ^ 2 + R ^ 2 := by positivity
    have hw : 0 < √(z t ^ 2 + R ^ 2) := sqrt_pos.mpr hu
    have h1 : 1 / √(z t ^ 2 + R ^ 2) ≤ v t ^ 2 / 2 := by
      have := h.energy_nonneg (a := R ^ 2) ht.1.le hd hdR
      unfold energy at this; linarith
    have h2 : √(z t ^ 2 + R ^ 2) * (2 * R) ≤ 2 * R ^ 2 + z t ^ 2 := by
      have h3 := sq_sqrt hu.le
      nlinarith [sq_nonneg (√(z t ^ 2 + R ^ 2) - R)]
    have h3 : 2 ≤ v t ^ 2 * √(z t ^ 2 + R ^ 2) := by
      rw [div_le_div_iff₀ hw two_pos] at h1; linarith
    refine sub_nonneg.mpr ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    have h4 : (12 * √2 * (R * √R)) ^ 2 = 288 * R ^ 3 := by
      rw [mul_pow, mul_pow, mul_pow, sq_sqrt hR.le, sq_sqrt (by norm_num)]; ring
    rw [h4, mul_pow]
    -- `288 R³ w ≤ 2 (12R²+3z²)² ≤ (12R²+3z²)² v² w`
    have h5 : 288 * R ^ 3 * √(z t ^ 2 + R ^ 2) ≤ 2 * (12 * R ^ 2 + 3 * z t ^ 2) ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 144 * R ^ 2)
      nlinarith [sq_nonneg (z t ^ 2), sq_nonneg (z t * R)]
    have h7 : 2 * (12 * R ^ 2 + 3 * z t ^ 2) ^ 2 ≤
        (12 * R ^ 2 + 3 * z t ^ 2) ^ 2 * v t ^ 2 * √(z t ^ 2 + R ^ 2) := by
      have := mul_le_mul_of_nonneg_left h3 (sq_nonneg (12 * R ^ 2 + 3 * z t ^ 2))
      linarith
    exact le_of_mul_le_mul_right (h5.trans h7) hw

/-- **Reach.**  If the primaries stay within `R` and `R^{3/2} ≤ 4.32`, a parabolic orbit is higher
than `R/2` after a quarter of a period and higher than `0.955 R` after half a period. -/
lemma reach (h : Parabolic d z v) (hd : ∀ s, 0 < d s) {R : ℝ} (hR : 0 < R)
    (hdR : ∀ s, d s ≤ R ^ 2) (hR' : R * √R ≤ 4.32) :
    R / 2 ≤ z (π / 2) ∧ 0.955 * R ≤ z π := by
  have hπ : (3.1415 : ℝ) < π := pi_gt_d4
  have hr2 := sqrt_two_gt
  have hrR : 0 < √R := sqrt_pos.mpr hR
  have h4 : 0 < R * √R := by positivity
  have h6 : (1.4142 : ℝ) * 3.1415 ≤ √2 * π :=
    mul_le_mul hr2.le hπ.le (by norm_num) (by positivity)
  have h3 : R ^ 3 = (R * √R) * (R * √R) := by
    calc R ^ 3 = R * R * √R ^ 2 := by rw [sq_sqrt hR.le]; ring
      _ = _ := by ring
  -- if `z T < x R`, the clock gives a contradiction
  have key : ∀ T x : ℝ, 0 ≤ T → 0 < x → (12 * x + x ^ 3) * 4.32 ≤ 12 * (√2 * T) → x * R ≤ z T := by
    intro T x hT hx hxT
    by_contra hcon
    push Not at hcon
    have hz := h.z_nonneg hT
    have h1 := pow_le_pow_left₀ hz hcon.le 3
    have h2 : 12 * R ^ 2 * z T < 12 * R ^ 2 * (x * R) :=
      mul_lt_mul_of_pos_left hcon (by positivity)
    have h5 := h.clock hd hR hdR hT
    have h7 : 12 * (√2 * T) * (R * √R) < (12 * x + x ^ 3) * (R * √R) * (R * √R) := by
      calc 12 * (√2 * T) * (R * √R) = 12 * √2 * (R * √R) * T := by ring
        _ < 12 * R ^ 2 * (x * R) + (x * R) ^ 3 := by linarith
        _ = (12 * x + x ^ 3) * R ^ 3 := by ring
        _ = _ := by rw [h3]; ring
    have h8 := lt_of_mul_lt_mul_right h7 h4.le
    have h9 := mul_le_mul_of_nonneg_left hR' (by positivity : 0 ≤ 12 * x + x ^ 3)
    linarith
  constructor
  · have := key (π / 2) (1 / 2) (by positivity) (by norm_num) (by
      norm_num at h6 ⊢; linarith)
    linarith
  · exact key π 0.955 pi_pos.le (by norm_num) (by norm_num at h6 ⊢; linarith)

/-- Above the plane a parabolic orbit is concave. -/
lemma concave (h : Parabolic d z v) (hd : ∀ s, 0 < d s) {r s l : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hl : 0 ≤ l) : z (s + l) - z s ≤ z (r + l) - z r := by
  have hv : ∀ x y, 0 ≤ x → x ≤ y → v y ≤ v x := fun x y hx hxy => by
    have := mono_of_deriv (f := fun s => -v s) hxy (fun t _ => h.cont_v.neg.continuousAt.continuousWithinAt)
      (fun t _ => (h.dv t).neg) fun t ht => by
        have := h.z_nonneg (hx.trans ht.1.le)
        have := hd t
        rw [neg_div, neg_neg]; positivity
    linarith
  have := mono_of_deriv (f := fun t => z (r + t) - z (s + t)) (f' := fun t => v (r + t) - v (s + t))
    hl (fun t _ => ((h.cont_z.comp (by fun_prop : Continuous fun t : ℝ => r + t)).sub
      (h.cont_z.comp (by fun_prop : Continuous fun t : ℝ => s + t))).continuousAt.continuousWithinAt)
    (fun t _ => ((h.dz _).comp_const_add r t).sub ((h.dz _).comp_const_add s t))
    fun t ht => sub_nonneg.mpr (hv _ _ (by linarith [ht.1]) (by linarith))
  simp only [add_zero] at this
  linarith

lemma strictMono_z (h : Parabolic d z v) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) : z r < z s := by
  have hm : StrictMonoOn z (Icc r s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r s)
      (fun t _ => (h.dz t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(h.dz t).deriv]
    rw [interior_Icc] at ht
    exact h.v_pos t (hr.trans ht.1.le)
  exact hm ⟨le_rfl, hrs.le⟩ ⟨hrs.le, le_rfl⟩ hrs

end Parabolic

end ThreeBody.Sitnikov

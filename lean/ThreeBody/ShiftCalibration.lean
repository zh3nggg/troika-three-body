import ThreeBody.SitnikovReturn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Parabolic orbits minimise the action

The potential `1/√(z² + a)` is a convex function of `z²`.  Hence the quadratic function
`v/(2z) · x²`, where `z` is a parabolic orbit with speed `v`, calibrates that orbit among all
paths launched from the plane at the same date.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

/-- The potential at height `z` when the squared distance of the primaries is `a`. -/
noncomputable def pot (a z : ℝ) : ℝ := 1 / √(z ^ 2 + a)

lemma hasDerivAt_pot {a : ℝ} (ha : 0 < a) (z : ℝ) : HasDerivAt (pot a) (-pull a z) z := by
  have hA : 0 < z ^ 2 + a := by positivity
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + a) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const a
  have h3 := (h2.sqrt hA.ne').inv (sqrt_pos.mpr hA).ne'
  have h5 : pot a = fun t => (√(t ^ 2 + a))⁻¹ := by funext t; simp [pot]
  rw [h5]
  refine h3.congr_deriv ?_
  have h4 : √(z ^ 2 + a) ≠ 0 := (sqrt_pos.mpr hA).ne'
  rw [sq_sqrt hA.le, pull]
  field_simp

lemma pot_convex {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    -(1 / ((y ^ 2 + a) * √(y ^ 2 + a))) * (x ^ 2 - y ^ 2) / 2 ≤ pot a x - pot a y := by
  have hx : 0 < x ^ 2 + a := by positivity
  have hy : 0 < y ^ 2 + a := by positivity
  have hr : 0 < √(y ^ 2 + a) := sqrt_pos.mpr hy
  have h0 : -(1 / ((y ^ 2 + a) * √(y ^ 2 + a))) * (x ^ 2 - y ^ 2) / 2
      = (y ^ 2 - x ^ 2) / (2 * ((y ^ 2 + a) * √(y ^ 2 + a))) := by field_simp; ring
  rw [h0]
  rcases le_total (x ^ 2) (y ^ 2) with h | h
  · have := recip_lower hx (show x ^ 2 + a ≤ y ^ 2 + a by linarith)
    rw [show y ^ 2 + a - (x ^ 2 + a) = y ^ 2 - x ^ 2 by ring] at this
    exact this
  · have := recip_upper hy (show y ^ 2 + a ≤ x ^ 2 + a by linarith)
    rw [show x ^ 2 + a - (y ^ 2 + a) = -(y ^ 2 - x ^ 2) by ring, neg_div] at this
    unfold pot; linarith

lemma continuous_pot {d x : ℝ → ℝ} (hd : ∀ s, 0 < d s) (hdc : Continuous d) (hx : Continuous x) :
    Continuous fun s => pot (d s) (x s) := by
  unfold pot
  refine continuous_const.div (by fun_prop) fun s => ?_
  have := hd s
  positivity

lemma le_of_deriv_le {f K K' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hK : ∀ s, HasDerivAt K (K' s) s) (h : ∀ s ∈ Ioo a b, f s ≤ K' s) :
    ∫ s in a..b, f s ≤ K b - K a := by
  have hF : ∀ s, HasDerivAt (fun s => ∫ r in a..s, f r) (f s) s := fun s =>
    (hf.integral_hasStrictDerivAt a s).hasDerivAt
  have := mono_of_deriv (f := fun s => K s - ∫ r in a..s, f r) hab
    (fun s _ => ((hK s).sub (hF s)).continuousAt.continuousWithinAt)
    (fun s _ => (hK s).sub (hF s)) fun s hs => sub_nonneg.mpr (h s hs)
  simp only [intervalIntegral.integral_same, sub_zero] at this
  linarith

namespace Parabolic

variable {d z v : ℝ → ℝ}

lemma cont_z (h : Parabolic d z v) : Continuous z :=
  continuous_iff_continuousAt.mpr fun s => (h.dz s).continuousAt

lemma cont_v (h : Parabolic d z v) : Continuous v :=
  continuous_iff_continuousAt.mpr fun s => (h.dv s).continuousAt

/-- The calibrating function vanishes at the launch. -/
lemma tendsto_calibration (h : Parabolic d z v) {x : ℝ → ℝ} {x₀ : ℝ} (hx0 : x 0 = 0)
    (hx : HasDerivAt x x₀ 0) :
    Tendsto (fun s => v s / (2 * z s) * (x s ^ 2 - z s ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hx
  have h2 := hasDerivAt_iff_tendsto_slope_zero.mp (h.dz 0)
  simp only [zero_add, hx0, h.z_zero, sub_zero, smul_eq_mul] at h1 h2
  have hv := h.v_pos 0 le_rfl
  have h3 : Tendsto x (𝓝[≠] 0) (𝓝 0) := by
    have := hx.continuousAt.tendsto; rw [hx0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto z (𝓝[≠] 0) (𝓝 0) := by
    have := (h.dz 0).continuousAt.tendsto; rw [h.z_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h5 : Tendsto v (𝓝[≠] 0) (𝓝 (v 0)) :=
    (h.dv 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h6 := (h5.div_const 2).mul (((h1.mul h3).div h2 hv.ne').sub h4)
  simp only [mul_zero, zero_div, sub_zero] at h6
  refine h6.congr' ?_
  have h7 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s⁻¹ * z s ≠ 0 := h2.eventually_ne hv.ne'
  filter_upwards [h7, self_mem_nhdsWithin] with s hs hs0
  have hs0' : s ≠ 0 := hs0
  have hz : z s ≠ 0 := right_ne_zero_of_mul hs
  simp only [Pi.div_apply]
  field_simp

/-- **A parabolic orbit minimises the action** among the paths launched from the plane at the
same date, up to a term that depends on the end points only. -/
theorem calibration (h : Parabolic d z v) (hd : ∀ s, 0 < d s) (hdc : Continuous d)
    {x x' : ℝ → ℝ} (hx0 : x 0 = 0) (hx : ∀ s, HasDerivAt x (x' s) s) (hx' : Continuous x')
    {T : ℝ} (hT : 0 ≤ T) :
    v T / (2 * z T) * (x T ^ 2 - z T ^ 2) ≤
      (∫ s in (0 : ℝ)..T, (x' s ^ 2 / 2 + pot (d s) (x s)))
        - ∫ s in (0 : ℝ)..T, (v s ^ 2 / 2 + pot (d s) (z s)) := by
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun s => (hx s).continuousAt
  have hc1 : Continuous fun s => x' s ^ 2 / 2 + pot (d s) (x s) :=
    ((hx'.pow 2).div_const 2).add (continuous_pot hd hdc hxc)
  have hc2 : Continuous fun s => v s ^ 2 / 2 + pot (d s) (z s) :=
    ((h.cont_v.pow 2).div_const 2).add (continuous_pot hd hdc h.cont_z)
  have hF1 : ∀ s, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, (x' r ^ 2 / 2 + pot (d r) (x r)))
      (x' s ^ 2 / 2 + pot (d s) (x s)) s := fun s => (hc1.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hF2 : ∀ s, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, (v r ^ 2 / 2 + pot (d r) (z r)))
      (v s ^ 2 / 2 + pot (d s) (z s)) s := fun s => (hc2.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hg : ∀ s, 0 < s → HasDerivAt (fun s => v s / (2 * z s) * (x s ^ 2 - z s ^ 2))
      ((-(z s) / ((z s ^ 2 + d s) * √(z s ^ 2 + d s)) * (2 * z s) - v s * (2 * v s))
        / (2 * z s) ^ 2 * (x s ^ 2 - z s ^ 2)
        + v s / (2 * z s) * (2 * x s * x' s - 2 * z s * v s)) s := fun s hs => by
    have hz := h.z_pos hs
    refine ((((h.dv s).div ((h.dz s).const_mul 2) (by positivity)).mul
      (((hx s).pow 2).sub ((h.dz s).pow 2)))).congr_deriv ?_
    simp
  have key := mono_of_deriv (f := fun s => (∫ r in (0 : ℝ)..s, (x' r ^ 2 / 2 + pot (d r) (x r)))
      - (∫ r in (0 : ℝ)..s, (v r ^ 2 / 2 + pot (d r) (z r)))
      - v s / (2 * z s) * (x s ^ 2 - z s ^ 2)) hT ?_
    (fun s hs => ((hF1 s).sub (hF2 s)).sub (hg s hs.1)) ?_
  · simp only [intervalIntegral.integral_same, hx0, h.z_zero] at key
    norm_num at key
    linarith
  · intro s hs
    rcases hs.1.eq_or_lt with rfl | hs0
    · refine (((hF1 0).sub (hF2 0)).continuousAt.continuousWithinAt).sub ?_
      have h1 : ContinuousAt (fun s => v s / (2 * z s) * (x s ^ 2 - z s ^ 2)) 0 := by
        refine continuousAt_iff_punctured_nhds.mpr ?_
        simp only [hx0, h.z_zero]
        simpa using h.tendsto_calibration hx0 (hx 0)
      exact h1.continuousWithinAt
    · exact (((hF1 s).sub (hF2 s)).sub (hg s hs0)).continuousAt.continuousWithinAt
  · intro s hs
    have hz := h.z_pos hs.1
    have h1 := pot_convex (hd s) (x s) (z s)
    set κ := 1 / ((z s ^ 2 + d s) * √(z s ^ 2 + d s)) with hκ
    have h2 : -(z s) / ((z s ^ 2 + d s) * √(z s ^ 2 + d s)) = -(z s) * κ := by
      rw [hκ, mul_one_div]
    rw [h2]
    have h3 : (-(z s) * κ * (2 * z s) - v s * (2 * v s)) / (2 * z s) ^ 2 * (x s ^ 2 - z s ^ 2)
        + v s / (2 * z s) * (2 * x s * x' s - 2 * z s * v s)
        = -κ * (x s ^ 2 - z s ^ 2) / 2 + x' s ^ 2 / 2 - v s ^ 2 / 2
          - (x' s - v s / z s * x s) ^ 2 / 2 := by
      field_simp; ring
    rw [h3]
    nlinarith [sq_nonneg (x' s - v s / z s * x s)]

/-- The climb is at least that of the parabolic orbit of a point mass, up to a shift. -/
lemma le_climb' (h : Parabolic d z v) (hd : ∀ s, 0 < d s) {R : ℝ} (hR : 0 < R)
    (hdR : ∀ s, d s ≤ R ^ 2) {s : ℝ} (hs : 0 ≤ s) :
    3 / 2 * √2 * s ≤ (z s + R) * √(z s + R) := by
  have key := mono_of_deriv (f := fun t => (z t + R) * √(z t + R) - 3 / 2 * √2 * t)
    (f' := fun t => 3 / 2 * (√(z t + R) * v t) - 3 / 2 * √2) hs ?_ ?_ ?_
  · simp only [h.z_zero, zero_add, mul_zero, sub_zero] at key
    have : 0 < R * √R := by positivity
    linarith
  · have hzc := h.cont_z
    exact (by fun_prop : Continuous fun t => (z t + R) * √(z t + R) - 3 / 2 * √2 * t).continuousOn
  · intro t ht
    have hz : 0 < z t + R := by linarith [h.z_nonneg ht.1.le]
    have hr : 0 < √(z t + R) := sqrt_pos.mpr hz
    have hd := (h.dz t).add_const R
    have h1 := (hd.mul (hd.sqrt hz.ne')).sub ((hasDerivAt_id t).const_mul (3 / 2 * √2))
    refine h1.congr_deriv ?_
    have h2 : z t + R = √(z t + R) ^ 2 := (sq_sqrt hz.le).symm
    have h3 : (z t + R) * (v t / (2 * √(z t + R))) = √(z t + R) * v t / 2 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) two_ne_zero]
      nth_rewrite 1 [h2]; ring
    simp only [mul_one]; rw [h3]; ring
  · intro t ht
    have hz0 := h.z_nonneg ht.1.le
    have hz : 0 < z t + R := by linarith
    have hv := h.v_pos t ht.1.le
    have h1 : 1 / √(z t ^ 2 + R ^ 2) ≤ v t ^ 2 / 2 := by
      have := h.energy_nonneg (a := R ^ 2) ht.1.le hd hdR
      unfold energy at this; linarith
    have h2 : 1 / (z t + R) ≤ 1 / √(z t ^ 2 + R ^ 2) := by
      refine one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity)) ?_
      exact (sqrt_le_left (by linarith)).mpr (by nlinarith)
    have h3 : 2 ≤ v t ^ 2 * (z t + R) := by
      have := h2.trans h1
      rw [div_le_div_iff₀ hz two_pos] at this; linarith
    have h4 : √2 ≤ √(z t + R) * v t := by
      refine (sqrt_le_left (by positivity)).mpr ?_
      rw [mul_pow, sq_sqrt hz.le]; linarith
    linarith

/-- Two parabolic orbits stay within bounded distance of each other. -/
lemma le_add (h : Parabolic d z v) (hd : ∀ s, 0 < d s) {R : ℝ} (hR : 0 < R)
    (hdR : ∀ s, d s ≤ R ^ 2) {d₁ z₁ v₁ : ℝ → ℝ} (h₁ : Parabolic d₁ z₁ v₁) {m : ℝ} (hm : 0 < m)
    (hd₁ : ∀ s, m ≤ d₁ s) {s : ℝ} (hs : 0 ≤ s) : z₁ s ≤ z s + R := by
  by_contra hcon
  push Not at hcon
  have hz := h.z_nonneg hs
  have h1 := h₁.climb_le hm hd₁ hs
  have h2 := h.le_climb' hd hR hdR hs
  have h3 : √(z s + R) ≤ √(z₁ s) := sqrt_le_sqrt hcon.le
  have h4 : 0 < √(z s + R) := sqrt_pos.mpr (by linarith)
  nlinarith

/-- The boundary term of the calibration vanishes at infinity. -/
lemma tendsto_boundary (h : Parabolic d z v) (hd : ∀ s, 0 < d s) {d₁ z₁ v₁ : ℝ → ℝ}
    (h₁ : Parabolic d₁ z₁ v₁) {m R : ℝ} (hm : 0 < m) (hR : 0 < R) (hdm : ∀ s, m ≤ d s)
    (hdR : ∀ s, d s ≤ R ^ 2) (hdm₁ : ∀ s, m ≤ d₁ s) (hdR₁ : ∀ s, d₁ s ≤ R ^ 2) :
    Tendsto (fun T => v T / (2 * z T) * (z₁ T ^ 2 - z T ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T => R * (v T * (1 + R / 2 * (z T)⁻¹))) atTop (𝓝 0) := by
    have := ((h.v_lim.mul (((tendsto_inv_atTop_zero.comp h.z_lim).const_mul (R / 2)).const_add
      1)).const_mul R)
    simpa using this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hz := h.z_pos hT
  have hz₁ := h₁.z_pos hT
  have hv := h.v_pos T hT.le
  have h2 := h.le_add hd hR hdR h₁ hm hdm₁ hT.le
  have h3 := h₁.le_add (fun s => hm.trans_le (hdm₁ s)) hR hdR₁ h hm hdm hT.le
  have h4 : |z₁ T ^ 2 - z T ^ 2| ≤ R * (2 * z T + R) := by
    rw [show z₁ T ^ 2 - z T ^ 2 = (z₁ T - z T) * (z₁ T + z T) by ring, abs_mul]
    refine mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) ?_ (abs_nonneg _) hR.le
    rw [abs_of_pos (by linarith)]; linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < v T / (2 * z T))]
  calc v T / (2 * z T) * |z₁ T ^ 2 - z T ^ 2| ≤ v T / (2 * z T) * (R * (2 * z T + R)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = R * (v T * (1 + R / 2 * (z T)⁻¹)) := by field_simp

end Parabolic

end ThreeBody.Sitnikov

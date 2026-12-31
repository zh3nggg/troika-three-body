import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Comparison of two parabolic orbits on the axis

`c s` is the squared distance of the primaries from the centre, `s` the time since launch.
If the primaries are far (`c ≥ q`) during `[0,π]` for the first orbit and near (`c ≤ q`)
for the second one, then the first orbit needs strictly less speed to be parabolic.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

/-- A parabolic orbit launched from the plane of the primaries at time `0`. -/
structure Parabolic (c z v : ℝ → ℝ) : Prop where
  z_zero : z 0 = 0
  dz : ∀ s, HasDerivAt z (v s) s
  dv : ∀ s, HasDerivAt v (-(z s) / ((z s ^ 2 + c s) * √(z s ^ 2 + c s))) s
  v_pos : ∀ s, 0 ≤ s → 0 < v s
  v_lim : Tendsto v atTop (𝓝 0)
  z_lim : Tendsto z atTop atTop

/-- Energy measured with the primaries frozen at squared distance `a`. -/
noncomputable def energy (z v : ℝ → ℝ) (a s : ℝ) : ℝ := v s ^ 2 / 2 - 1 / √(z s ^ 2 + a)

lemma mono_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hf : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (h : ∀ s ∈ Ioo a b, 0 ≤ f' s) : f a ≤ f b := by
  have key := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (fun s hs => (hf s (by simpa using hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hf s (by simpa using hs)).deriv]; exact h s (by simpa using hs))
  exact key ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

lemma inv_mono {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) : 1 / (B * √B) ≤ 1 / (A * √A) := by
  have h1 : 0 < √A := sqrt_pos.mpr hA
  have h2 : √A ≤ √B := sqrt_le_sqrt hAB
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hAB h2 h1.le (hA.le.trans hAB))

lemma recip_lower {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (B - A) / (2 * (B * √B)) ≤ 1 / √A - 1 / √B := by
  have ha : 0 < √A := sqrt_pos.mpr hA
  have hab : √A ≤ √B := sqrt_le_sqrt hAB
  have hb : 0 < √B := ha.trans_le hab
  have hA' : A = √A ^ 2 := (sq_sqrt hA.le).symm
  have hB' : B = √B ^ 2 := (sq_sqrt (hA.le.trans hAB)).symm
  set a := √A; set b := √B
  rw [hA', hB', div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg hb.le
    (add_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hab)) (mul_nonneg (add_pos ha hb).le
      (sub_nonneg.mpr hab)))), mul_pos ha hb, mul_pos hb hb]

lemma recip_upper {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    1 / √A - 1 / √B ≤ (B - A) / (2 * (A * √A)) := by
  have ha : 0 < √A := sqrt_pos.mpr hA
  have hab : √A ≤ √B := sqrt_le_sqrt hAB
  have hb : 0 < √B := ha.trans_le hab
  have hA' : A = √A ^ 2 := (sq_sqrt hA.le).symm
  have hB' : B = √B ^ 2 := (sq_sqrt (hA.le.trans hAB)).symm
  set a := √A; set b := √B
  rw [hA', hB', div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg ha.le
    (add_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hab)) (mul_nonneg (add_pos ha hb).le
      (sub_nonneg.mpr hab)))), mul_pos ha hb, mul_pos ha ha]

namespace Parabolic

variable {c z v : ℝ → ℝ}

lemma z_nonneg (h : Parabolic c z v) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ z s := by
  rw [← h.z_zero]
  exact mono_of_deriv hs (fun t _ => (h.dz t).continuousAt.continuousWithinAt)
    (fun t _ => h.dz t) fun t ht => (h.v_pos t ht.1.le).le

lemma z_pos (h : Parabolic c z v) {s : ℝ} (hs : 0 < s) : 0 < z s := by
  have hm : StrictMonoOn z (Icc 0 s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 s)
      (fun t _ => (h.dz t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(h.dz t).deriv]
    exact h.v_pos t (by simp at ht; exact ht.1.le)
  have := hm ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs
  rwa [h.z_zero] at this

lemma dEnergy (h : Parabolic c z v) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (energy z v a) (z s * v s * (1 / ((z s ^ 2 + a) * √(z s ^ 2 + a))
      - 1 / ((z s ^ 2 + c s) * √(z s ^ 2 + c s)))) s := by
  have hA : 0 < z s ^ 2 + a := by positivity
  have h1 : HasDerivAt (fun t => v t ^ 2 / 2)
      (v s * (-(z s) / ((z s ^ 2 + c s) * √(z s ^ 2 + c s)))) s := by
    have := ((h.dv s).pow 2).div_const 2
    refine this.congr_deriv ?_
    simp; ring
  have h2 : HasDerivAt (fun t => z t ^ 2 + a) (2 * z s * v s) s := by
    have := ((h.dz s).pow 2).add_const a
    refine this.congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun t => 1 / √(z t ^ 2 + a))
      (-(z s * v s) / ((z s ^ 2 + a) * √(z s ^ 2 + a))) s := by
    have := (h2.sqrt hA.ne').inv (sqrt_pos.mpr hA).ne'
    simp only [one_div]
    refine this.congr_deriv ?_
    have h4 : √(z s ^ 2 + a) ≠ 0 := (sqrt_pos.mpr hA).ne'
    rw [sq_sqrt hA.le]
    field_simp
  refine (h1.sub h3).congr_deriv ?_
  ring

lemma energy_lim (h : Parabolic c z v) {a : ℝ} : Tendsto (energy z v a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s => v s ^ 2 / 2) atTop (𝓝 0) := by
    simpa using (h.v_lim.pow 2).div_const 2
  have h2 : Tendsto (fun s => 1 / √(z s ^ 2 + a)) atTop (𝓝 0) := by
    simp only [one_div]
    refine tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp ?_)
    exact tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp h.z_lim)
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  exact h3

/-- The frozen energy grows while the primaries are farther than the frozen distance. -/
lemma energy_mono (h : Parabolic c z v) {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t)
    (hc : ∀ x ∈ Icc s t, a ≤ c x) : energy z v a s ≤ energy z v a t := by
  refine mono_of_deriv hst (fun x _ => (h.dEnergy ha x).continuousAt.continuousWithinAt)
    (fun x _ => h.dEnergy ha x) fun x hx => ?_
  have hx0 : 0 ≤ x := hs.trans hx.1.le
  refine mul_nonneg (mul_nonneg (h.z_nonneg hx0) (h.v_pos x hx0).le) (sub_nonneg.mpr ?_)
  exact inv_mono (by positivity) (by linarith [hc x ⟨hx.1.le, hx.2.le⟩])

/-- The frozen energy decreases while the primaries are nearer than the frozen distance. -/
lemma energy_anti (h : Parabolic c z v) {a s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hc0 : ∀ x ∈ Icc s t, 0 < c x) (hc : ∀ x ∈ Icc s t, c x ≤ a) :
    energy z v a t ≤ energy z v a s := by
  have ha : 0 < a := (hc0 s ⟨le_rfl, hst⟩).trans_le (hc s ⟨le_rfl, hst⟩)
  have := mono_of_deriv (f := fun x => -energy z v a x) hst
    (fun x _ => (h.dEnergy ha x).neg.continuousAt.continuousWithinAt)
    (fun x _ => (h.dEnergy ha x).neg) fun x hx => ?_
  · linarith
  have hx0 : 0 ≤ x := hs.trans hx.1.le
  have hcx := hc0 x ⟨hx.1.le, hx.2.le⟩
  have h1 := inv_mono (A := z x ^ 2 + c x) (B := z x ^ 2 + a) (by positivity)
    (by linarith [hc x ⟨hx.1.le, hx.2.le⟩])
  have h2 := mul_nonneg (h.z_nonneg hx0) (h.v_pos x hx0).le
  nlinarith

lemma energy_nonpos (h : Parabolic c z v) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (hc : ∀ x, a ≤ c x) : energy z v a s ≤ 0 :=
  ge_of_tendsto h.energy_lim (by
    filter_upwards [eventually_ge_atTop s] with t ht
    exact h.energy_mono ha hs ht fun x _ => hc x)

lemma energy_nonneg (h : Parabolic c z v) {a s : ℝ} (hs : 0 ≤ s)
    (hc0 : ∀ x, 0 < c x) (hc : ∀ x, c x ≤ a) : 0 ≤ energy z v a s :=
  le_of_tendsto h.energy_lim (by
    filter_upwards [eventually_ge_atTop s] with t ht
    exact h.energy_anti hs ht (fun x _ => hc0 x) fun x _ => hc x)

/-- The orbit cannot climb faster than a parabolic orbit of a single point mass. -/
lemma climb_le (h : Parabolic c z v) {m : ℝ} (hm : 0 < m) (hc : ∀ x, m ≤ c x) {s : ℝ}
    (hs : 0 ≤ s) : z s * √(z s) ≤ 3 / 2 * √2 * s := by
  have key := mono_of_deriv (f := fun t => 3 / 2 * √2 * t - z t * √(z t))
    (f' := fun t => 3 / 2 * √2 - 3 / 2 * (√(z t) * v t)) hs ?_ ?_ ?_
  · simp only [h.z_zero] at key
    simp at key; linarith
  · have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (h.dz t).continuousAt
    exact (by fun_prop : Continuous fun t => 3 / 2 * √2 * t - z t * √(z t)).continuousOn
  · intro t ht
    have hz : 0 < z t := h.z_pos ht.1
    have hr : 0 < √(z t) := sqrt_pos.mpr hz
    have h1 := ((hasDerivAt_id t).const_mul (3 / 2 * √2)).sub
      ((h.dz t).mul ((h.dz t).sqrt hz.ne'))
    refine h1.congr_deriv ?_
    have h2 : z t = √(z t) ^ 2 := (sq_sqrt hz.le).symm
    have h3 : z t * (v t / (2 * √(z t))) = √(z t) * v t / 2 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) two_ne_zero]
      nth_rewrite 1 [h2]; ring
    simp only [mul_one]; rw [h3]; ring
  · intro t ht
    have hz : 0 < z t := h.z_pos ht.1
    have hv := h.v_pos t ht.1.le
    have h1 : v t ^ 2 / 2 ≤ 1 / √(z t ^ 2 + m) := by
      have := h.energy_nonpos hm ht.1.le hc
      unfold energy at this; linarith
    have h2 : 1 / √(z t ^ 2 + m) ≤ 1 / z t := by
      refine one_div_le_one_div_of_le hz (le_sqrt_of_sq_le (by linarith))
    have h3 : v t ^ 2 * z t ≤ 2 := by
      have := h1.trans h2
      rw [div_le_div_iff₀ two_pos hz] at this; linarith
    have h4 : √(z t) * v t ≤ √2 := by
      refine le_sqrt_of_sq_le ?_
      rw [mul_pow, sq_sqrt hz.le]; linarith
    linarith

/-- A lower bound for the climb when the primaries stay within distance `1`. -/
lemma le_climb (h : Parabolic c z v) (hc0 : ∀ x, 0 < c x) (hc : ∀ x, c x ≤ 1) {s : ℝ}
    (hs : 0 ≤ s) : 1 + 3 / 2 * √2 * s ≤ (z s + 1) * √(z s + 1) := by
  have key := mono_of_deriv (f := fun t => (z t + 1) * √(z t + 1) - 3 / 2 * √2 * t)
    (f' := fun t => 3 / 2 * (√(z t + 1) * v t) - 3 / 2 * √2) hs ?_ ?_ ?_
  · simp only [h.z_zero] at key
    simp at key; linarith
  · have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (h.dz t).continuousAt
    exact (by fun_prop : Continuous fun t => (z t + 1) * √(z t + 1) - 3 / 2 * √2 * t).continuousOn
  · intro t ht
    have hz : 0 < z t + 1 := by linarith [h.z_nonneg ht.1.le]
    have hr : 0 < √(z t + 1) := sqrt_pos.mpr hz
    have hd := (h.dz t).add_const 1
    have h1 := (hd.mul (hd.sqrt hz.ne')).sub ((hasDerivAt_id t).const_mul (3 / 2 * √2))
    refine h1.congr_deriv ?_
    have h2 : z t + 1 = √(z t + 1) ^ 2 := (sq_sqrt hz.le).symm
    have h3 : (z t + 1) * (v t / (2 * √(z t + 1))) = √(z t + 1) * v t / 2 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) two_ne_zero]
      nth_rewrite 1 [h2]; ring
    simp only [mul_one]; rw [h3]; ring
  · intro t ht
    have hz0 := h.z_nonneg ht.1.le
    have hz : 0 < z t + 1 := by linarith
    have hv := h.v_pos t ht.1.le
    have h1 : 1 / √(z t ^ 2 + 1) ≤ v t ^ 2 / 2 := by
      have := h.energy_nonneg (a := 1) ht.1.le hc0 hc
      unfold energy at this; linarith
    have h2 : 1 / (z t + 1) ≤ 1 / √(z t ^ 2 + 1) := by
      refine one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity)) ?_
      exact (sqrt_le_left (by linarith)).mpr (by nlinarith)
    have h3 : 2 ≤ v t ^ 2 * (z t + 1) := by
      have := h2.trans h1
      rw [div_le_div_iff₀ hz two_pos] at this; linarith
    have h4 : √2 ≤ √(z t + 1) * v t := by
      refine (sqrt_le_left (by positivity)).mpr ?_
      rw [mul_pow, sq_sqrt hz.le]; linarith
    linarith

end Parabolic

/-- The final bookkeeping: the gain on the way up beats the two losses at large height. -/
lemma balance {z₁ v₁ z₂ v₂ : ℝ → ℝ} {m p q M t₁ t₂ T : ℝ} (hmM : m < M)
    (gap : 0.11 * (M - m) ≤ q - p)
    (e1 : energy z₁ v₁ q 0 ≤ energy z₁ v₁ q T) (e2 : energy z₁ v₁ m T ≤ 0)
    (e3 : energy z₂ v₂ q t₁ ≤ energy z₂ v₂ q 0) (e4 : energy z₂ v₂ p t₂ ≤ energy z₂ v₂ p t₁)
    (e5 : energy z₂ v₂ q T ≤ energy z₂ v₂ q t₂) (e6 : 0 ≤ energy z₂ v₂ M T)
    (g1 : 0.3016 * (q - p) ≤ 1 / √(z₂ t₁ ^ 2 + p) - 1 / √(z₂ t₁ ^ 2 + q))
    (g2 : 1 / √(z₂ t₂ ^ 2 + p) - 1 / √(z₂ t₂ ^ 2 + q) ≤ (q - p) / (2 * 18.39))
    (l1 : 1 / √(z₁ T ^ 2 + m) - 1 / √(z₁ T ^ 2 + q) ≤ (q - m) / (2 * 23.88))
    (l2 : 1 / √(z₂ T ^ 2 + q) - 1 / √(z₂ T ^ 2 + M) ≤ (M - q) / (2 * 23.88)) :
    energy z₁ v₁ q 0 < energy z₂ v₂ q 0 := by
  have k1 : (q - p) / (2 * 18.39) ≤ 0.0272 * (q - p) := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  have k2 : (q - m) / (2 * 23.88) + (M - q) / (2 * 23.88) ≤ 0.021 * (M - m) := by
    rw [← add_div, div_le_iff₀ (by norm_num)]; linarith
  simp only [energy] at e1 e2 e3 e4 e5 e6 ⊢
  linarith

lemma cube_eq {x : ℝ} (hx : 0 ≤ x) : (x * √x) ^ 2 = x ^ 3 := by
  rw [mul_pow, sq_sqrt hx]; ring

lemma sqrt_two_gt : (1.4142 : ℝ) < √2 := by
  rw [lt_sqrt (by norm_num)]; norm_num

lemma height_early {c z v : ℝ → ℝ} (h : Parabolic c z v) {m : ℝ} (hm : 0 < m)
    (hc : ∀ s, m ≤ c s) : z (1 / 3) ≤ 0.794 := by
  have ha0 := h.z_nonneg (s := 1 / 3) (by norm_num)
  have hA := h.climb_le hm hc (s := 1 / 3) (by norm_num)
  have ha3 : z (1 / 3) ^ 3 ≤ 1 / 2 := by
    rw [← cube_eq ha0]
    calc (z (1 / 3) * √(z (1 / 3))) ^ 2 ≤ (3 / 2 * √2 * (1 / 3)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hA 2
      _ = 1 / 2 := by ring_nf; rw [sq_sqrt (by norm_num)]; norm_num
  by_contra hcon
  push Not at hcon
  have := pow_lt_pow_left₀ hcon (by norm_num) (three_ne_zero)
  norm_num at this ha3; linarith

/-- A height is at least `y` as soon as the climb estimate exceeds `k` and `(y+1)^3 ≤ k^2`. -/
lemma height_late {c z v : ℝ → ℝ} (h : Parabolic c z v) (hc0 : ∀ s, 0 < c s)
    (hc : ∀ s, c s ≤ 1) {s y k : ℝ} (hs : 0 ≤ s) (_hy : 0 ≤ y) (hk : 0 ≤ k)
    (hks : k ≤ 1 + 3 / 2 * √2 * s) (hyk : (y + 1) ^ 3 ≤ k ^ 2) : y ≤ z s := by
  have hz := h.z_nonneg hs
  have h1 : k ^ 2 ≤ (z s + 1) ^ 3 := by
    rw [← cube_eq (by linarith)]
    exact pow_le_pow_left₀ hk (hks.trans (h.le_climb hc0 hc hs)) 2
  by_contra hcon
  push Not at hcon
  have h2 := pow_lt_pow_left₀ (show z s + 1 < y + 1 by linarith) (by linarith) (three_ne_zero)
  linarith

lemma height_b {c z v : ℝ → ℝ} (h : Parabolic c z v) (hc0 : ∀ s, 0 < c s)
    (hc : ∀ s, c s ≤ 1) : 2.64 ≤ z (π - 1 / 3) := by
  have hπ : (3.1415 : ℝ) < π := pi_gt_d4
  have hr := sqrt_two_gt
  refine height_late h hc0 hc (k := 6.956) (by linarith) (by norm_num) (by norm_num) ?_
    (by norm_num)
  have h1 : (2.8081 : ℝ) ≤ π - 1 / 3 := by linarith
  have h2 : (1.4142 : ℝ) * 2.8081 ≤ √2 * (π - 1 / 3) :=
    mul_le_mul hr.le h1 (by norm_num) (by positivity)
  norm_num at h2 ⊢; linarith

lemma height_pi {c z v : ℝ → ℝ} (h : Parabolic c z v) (hc0 : ∀ s, 0 < c s)
    (hc : ∀ s, c s ≤ 1) : 2.88 ≤ z π := by
  have hπ : (3.1415 : ℝ) < π := pi_gt_d4
  have hr := sqrt_two_gt
  refine height_late h hc0 hc (k := 7.664) (by linarith) (by norm_num) (by norm_num) ?_
    (by norm_num)
  have h2 : (1.4142 : ℝ) * 3.1415 ≤ √2 * π :=
    mul_le_mul hr.le hπ.le (by norm_num) (by positivity)
  norm_num at h2 ⊢; linarith

lemma gain {a p q : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 0.794) (hp : 0 < p) (hpq : p ≤ q)
    (hq : q ≤ 0.77) : 0.3016 * (q - p) ≤ 1 / √(a ^ 2 + p) - 1 / √(a ^ 2 + q) := by
  have hq0 : 0 < q := hp.trans_le hpq
  refine le_trans ?_ (recip_lower (A := a ^ 2 + p) (B := a ^ 2 + q) (by positivity)
    (by linarith))
  have h0 : a ^ 2 ≤ 0.794 ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have h1 : a ^ 2 + q ≤ 1.4005 := by norm_num at h0 ⊢; linarith
  have h2 : √(a ^ 2 + q) ≤ 1.1835 := by
    rw [sqrt_le_left (by norm_num)]; norm_num at h1 ⊢; linarith
  have h3 : (a ^ 2 + q) * √(a ^ 2 + q) ≤ 1.4005 * 1.1835 :=
    mul_le_mul h1 h2 (sqrt_nonneg _) (by norm_num)
  have h5 : a ^ 2 + q - (a ^ 2 + p) = q - p := by ring
  rw [h5, le_div_iff₀ (by positivity)]
  have h6 : 0.3016 * (2 * ((a ^ 2 + q) * √(a ^ 2 + q))) ≤ 1 := by
    norm_num at h3 ⊢; linarith
  calc 0.3016 * (q - p) * (2 * ((a ^ 2 + q) * √(a ^ 2 + q)))
      = (q - p) * (0.3016 * (2 * ((a ^ 2 + q) * √(a ^ 2 + q)))) := by ring
    _ ≤ (q - p) * 1 := mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr hpq)
    _ = q - p := mul_one _

lemma loss {x y c c' k : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hc : 0 < c) (hcc : c ≤ c')
    (hk : 0 < k) (hky : k ≤ y ^ 3) :
    1 / √(x ^ 2 + c) - 1 / √(x ^ 2 + c') ≤ (c' - c) / (2 * k) := by
  have hx : 0 ≤ x := hy0.trans hyx
  refine (recip_upper (by positivity) (by linarith)).trans ?_
  have h1 : x ^ 2 + c' - (x ^ 2 + c) = c' - c := by ring
  rw [h1]
  refine div_le_div_of_nonneg_left (sub_nonneg.mpr hcc) (by positivity) ?_
  have h2 : x ≤ √(x ^ 2 + c) := le_sqrt_of_sq_le (by linarith)
  have h3 : x ^ 3 ≤ (x ^ 2 + c) * √(x ^ 2 + c) := by
    calc x ^ 3 = x ^ 2 * x := by ring
      _ ≤ (x ^ 2 + c) * √(x ^ 2 + c) := mul_le_mul (by linarith) h2 hx (by positivity)
  have h4 : y ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hy0 hyx 3
  linarith

/-- **Comparison.**  With the primaries far during `[0,π]` for the first orbit and near for
the second, the first orbit is launched with strictly smaller speed. -/
theorem compare {c₁ z₁ v₁ c₂ z₂ v₂ : ℝ → ℝ} (h₁ : Parabolic c₁ z₁ v₁)
    (h₂ : Parabolic c₂ z₂ v₂) {m p q M : ℝ} (hm : 0 < m) (hmp : m ≤ p) (hpq : p ≤ q)
    (hqM : q ≤ M) (hM : M ≤ 1) (hmM : m < M) (hq : q ≤ 0.77)
    (gap : 0.11 * (M - m) ≤ q - p)
    (h₁m : ∀ s, m ≤ c₁ s) (h₁M : ∀ s, c₁ s ≤ M) (h₂m : ∀ s, m ≤ c₂ s) (h₂M : ∀ s, c₂ s ≤ M)
    (h₁q : ∀ s ∈ Icc 0 π, q ≤ c₁ s) (h₂q : ∀ s ∈ Icc 0 π, c₂ s ≤ q)
    (h₂p : ∀ s ∈ Icc (1 / 3) (π - 1 / 3), c₂ s ≤ p) : v₁ 0 < v₂ 0 := by
  have hπ : (3.1415 : ℝ) < π := pi_gt_d4
  have hπ0 : (0 : ℝ) ≤ π := by linarith
  have hp : 0 < p := hm.trans_le hmp
  have hq0 : 0 < q := hp.trans_le hpq
  have c₁0 : ∀ s, 0 < c₁ s := fun s => hm.trans_le (h₁m s)
  have c₂0 : ∀ s, 0 < c₂ s := fun s => hm.trans_le (h₂m s)
  have e1 := h₁.energy_mono hq0 le_rfl hπ0 h₁q
  have e2 := h₁.energy_nonpos hm hπ0 h₁m
  have e3 := h₂.energy_anti (a := q) (s := 0) (t := 1 / 3) le_rfl (by norm_num)
    (fun s _ => c₂0 s) fun s hs => h₂q s ⟨hs.1, by linarith [hs.2]⟩
  have e4 := h₂.energy_anti (a := p) (s := 1 / 3) (t := π - 1 / 3) (by norm_num) (by linarith)
    (fun s _ => c₂0 s) h₂p
  have e5 := h₂.energy_anti (a := q) (s := π - 1 / 3) (t := π) (by linarith) (by linarith)
    (fun s _ => c₂0 s) fun s hs => h₂q s ⟨by linarith [hs.1], hs.2⟩
  have e6 := h₂.energy_nonneg (a := M) hπ0 c₂0 h₂M
  have g1 := gain (h₂.z_nonneg (by norm_num)) (height_early h₂ hm h₂m) hp hpq hq
  have g2 := loss (k := 18.39) (by norm_num) (height_b h₂ c₂0 fun s => (h₂M s).trans hM)
    hp hpq (by norm_num) (by norm_num)
  have l1 := loss (k := 23.88) (by norm_num) (height_pi h₁ c₁0 fun s => (h₁M s).trans hM)
    hm (hmp.trans hpq) (by norm_num) (by norm_num)
  have l2 := loss (k := 23.88) (by norm_num) (height_pi h₂ c₂0 fun s => (h₂M s).trans hM)
    hq0 hqM (by norm_num) (by norm_num)
  have final := balance hmM gap e1 e2 e3 e4 e5 e6 g1 g2 l1 l2
  unfold energy at final
  rw [h₁.z_zero, h₂.z_zero] at final
  have hv2 := h₂.v_pos 0 le_rfl
  have h3 : v₁ 0 ^ 2 < v₂ 0 ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hv2.le h3

end ThreeBody.Sitnikov

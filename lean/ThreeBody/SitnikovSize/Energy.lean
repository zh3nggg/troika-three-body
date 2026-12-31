import ThreeBody.SitnikovSize.Clock

/-! A two-solution estimate, using the exact equations at a common physical time. -/
noncomputable section
open Real Set ThreeBody.Sitnikov
namespace ThreeBody.SitnikovSize

lemma deriv_b {r : ℝ → ℝ} {t v : ℝ}
    (hd : HasDerivAt r v t) (hr : 0 < r t) :
    HasDerivAt (fun s => b (r s)) (v / (4 * b (r t))) t := by
  refine ((hd.div_const 2).sqrt (by positivity)).congr_deriv ?_
  unfold b
  ring

lemma deriv_scale {r : ℝ → ℝ} {t v : ℝ}
    (hd : HasDerivAt r v t) (hr : 0 < r t) :
    HasDerivAt (fun s => scale (r s)) (3 / 2 * (b (r t) * v)) t := by
  refine (hd.mul (deriv_b hd hr)).congr_deriv ?_
  have hb := b_pos hr
  field_simp
  nlinarith only [congrArg (fun x => x * v) (b_sq hr)]

lemma deriv_budget {r v : ℝ → ℝ} {t f : ℝ} (C σ : ℝ)
    (hd : HasDerivAt r (v t) t) (hv : HasDerivAt v (-f) t) (hr : 0 < r t) :
    HasDerivAt (fun s => budget C σ (r s) (v s)) (budgetRate C σ (r t) (v t) f) t := by
  have hh := ((hd.log hr.ne').const_mul (3 / 2 + 5 / 2 * σ)).sub
    (((hasDerivAt_const t C).div hd hr.ne').const_mul (5 / 2 * σ))
  refine (hh.sub (((deriv_b hd hr).mul hv).const_mul 10)).congr_deriv ?_
  unfold budgetRate scale
  have hb := b_pos hr
  generalize he : b (r t) = q at *
  have hq : r t = 2 * q ^ 2 := by rw [← he, b_sq hr]; ring
  rw [hq]
  field_simp
  ring

def Q (r x y : ℝ) := x ^ 2 + (scale r * y) ^ 2

def Qrate (r v x y a : ℝ) :=
  2 * x * y + 2 * (scale r * y) * (3 / 2 * (b r * v) * y + scale r * a)

lemma deriv_Q {r x y : ℝ → ℝ} {t v a : ℝ}
    (hd : HasDerivAt r v t) (hx : HasDerivAt x (y t) t) (hy : HasDerivAt y a t)
    (hr : 0 < r t) :
    HasDerivAt (fun s => Q (r s) (x s) (y s)) (Qrate (r t) v (x t) (y t) a) t := by
  refine ((hx.pow 2).add (((deriv_scale hd hr).mul hy).pow 2)).congr_deriv ?_
  unfold Qrate
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply]

lemma energy_rate {C σ r v f x y a : ℝ} (hr : 0 < r) (hC : C ≤ r)
    (hu : |b r * v| ≤ 1) (hσ : σ * (b r * v) = |b r * v|)
    (hf : 1 - C / r / 2 ≤ r ^ 2 * f) (ha : |a| ≤ 2 / r ^ 3 * |x|) :
    Qrate r v x y a ≤ budgetRate C σ r v f * Q r x y := by
  have hl := scale_pos hr
  have h1 : |scale r ^ 2 * a| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), scale_sq hr]
    exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ r ^ 3 / 2)).trans_eq (by field_simp)
  have h2 := le_abs_self (x * (scale r * y))
  have h3 := le_abs_self (scale r ^ 2 * a * (scale r * y))
  rw [abs_mul] at h2 h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  have h5 := quadratic_bound hu x (scale r * y)
  have h6 := mul_le_mul_of_nonneg_right (rate_bound hr hC hu hσ hf)
    (show 0 ≤ x ^ 2 + (scale r * y) ^ 2 by positivity)
  apply le_of_mul_le_mul_left _ hl
  unfold Qrate Q
  linarith only [h2, h4, h5, h6]

/-- Scalar integrating factor, including zero energy. -/
lemma integrate_rate {E B E' B' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hE : ∀ i ∈ Icc s t, HasDerivAt E (E' i) i)
    (hB : ∀ i ∈ Icc s t, HasDerivAt B (B' i) i)
    (h : ∀ i ∈ Ioo s t, E' i ≤ B' i * E i) :
    E t ≤ E s * exp (B t - B s) := by
  have hd (i) (hi : i ∈ Icc s t) : HasDerivAt (fun x => -(E x * exp (-B x)))
      (-(E' i * exp (-B i) + E i * (exp (-B i) * -B' i))) i :=
    ((hE i hi).mul (hB i hi).neg.exp).neg
  have h1 := mono_of_deriv (f := fun x => -(E x * exp (-B x)))
    (f' := fun i => -(E' i * exp (-B i) + E i * (exp (-B i) * -B' i))) hst
    (fun i hi => (hd i hi).continuousAt.continuousWithinAt)
    (fun i hi => hd i (Ioo_subset_Icc_self hi))
    (fun i hi => by linarith only [mul_le_mul_of_nonneg_right (h i hi) (exp_pos (-B i)).le])
  have h2 := neg_le_neg_iff.mp h1
  apply le_of_mul_le_mul_right _ (exp_pos (-B t))
  rw [mul_assoc, ← exp_add, show B t - B s + -B t = -B s by ring]
  exact h2

variable {S : System} {d : ℝ} {z v w u : ℝ → ℝ}

def diffQ (z v w u : ℝ → ℝ) (s : ℝ) := Q (z s - 1) (z s - w s) (v s - u s)

lemma leg_estimate (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    {s t σ : ℝ} (hst : s ≤ t)
    (hr : ∀ i ∈ Icc s t, cut S ≤ z i - 1)
    (hv : ∀ i ∈ Icc s t, |b (z i - 1) * v i| ≤ 1)
    (hσ : ∀ i ∈ Icc s t, σ * (b (z i - 1) * v i) = |b (z i - 1) * v i|)
    (htube : ∀ i ∈ Ioo s t, |z i - w i| ≤ 1) :
    diffQ z v w u t ≤ diffQ z v w u s *
      exp (budget (cut S) σ (z t - 1) (v t) - budget (cut S) σ (z s - 1) (v s)) := by
  let f i := pull (S.c (d + i)) (z i)
  let a i := -f i - -pull (S.c (d + i)) (w i)
  have hp (i) (hi : i ∈ Icc s t) : 0 < z i - 1 := by linarith [cut_ge S, hr i hi]
  apply integrate_rate (E := diffQ z v w u)
    (E' := fun i => Qrate (z i - 1) (v i) (z i - w i) (v i - u i) (a i))
    (B := fun i => budget (cut S) σ (z i - 1) (v i))
    (B' := fun i => budgetRate (cut S) σ (z i - 1) (v i) (f i)) hst
  · intro i hi
    exact deriv_Q ((hz.dz i).sub_const 1) ((hz.dz i).sub (hw.dz i))
      ((hz.dv' i).sub (hw.dv' i)) (hp i hi)
  · intro i hi
    exact deriv_budget _ _ ((hz.dz i).sub_const 1) (hz.dv' i) (hp i hi)
  · intro i hi
    have hc := Ioo_subset_Icc_self hi
    apply energy_rate (hp i hc) (hr i hc) (hv i hc) (hσ i hc)
    · have h := tail_gravity (hp i hc) (S.pos (d + i)) (S.upper _)
      rw [sub_add_cancel] at h
      exact h
    · have h := tail_lip (S.pos (d + i)) (hp i hc) (by linarith : z i - 1 ≤ z i)
        (by linarith [(abs_le.mp (htube i hi)).2] : z i - 1 ≤ w i)
      unfold a f
      rw [neg_sub_neg, abs_sub_comm]
      exact h

end ThreeBody.SitnikovSize

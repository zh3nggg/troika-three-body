import ThreeBody.SitnikovMeasureStep
import ThreeBody.SitnikovReturn
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Finite-difference control over a long flight. At high altitude put
r = z - 1, b = √(r/2), L = r*b, u = b*v. The clock runs at rate 1/L.
The shift by one is the safety margin for comparing a second solution.
-/
noncomputable section
open Real Set ThreeBody.Sitnikov
namespace ThreeBody.SitnikovSize
open ThreeBody.Sitnikov.System

def b (r : ℝ) := √(r / 2)
def scale (r : ℝ) := r * b r
def cut (S : System) := 6 * (S.M + 2)

lemma cut_ge (S : System) : 2 ≤ cut S := by
  unfold cut
  linarith [S.M_pos]

lemma b_sq {r : ℝ} (hr : 0 < r) : b r ^ 2 = r / 2 := sq_sqrt (by positivity)
lemma b_pos {r : ℝ} (hr : 0 < r) : 0 < b r := sqrt_pos.mpr (by positivity)
lemma scale_pos {r : ℝ} (hr : 0 < r) : 0 < scale r := mul_pos hr (b_pos hr)
lemma scale_sq {r : ℝ} (hr : 0 < r) : scale r ^ 2 = r ^ 3 / 2 := by
  rw [scale, mul_pow, b_sq hr]
  ring

/-- Uniform force derivative bound in a tube above a given positive radius. -/
lemma tail_lip {a r x y : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    |pull a x - pull a y| ≤ 2 / r ^ 3 * |x - y| := by
  have hd : ∀ t ∈ Ici r, HasDerivWithinAt (pull a)
      ((1 - 3 * (t ^ 2 / (t ^ 2 + a))) * ((t ^ 2 + a) * √(t ^ 2 + a))⁻¹) (Ici r) t := by
    intro t _
    have hu : 0 < t ^ 2 + a := by positivity
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + a) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).add_const a
    have h2 := (hasDerivAt_id t).mul ((hasDerivAt_kernel hu).comp t h1)
    have h3 : pull a = fun s => id s * ((s ^ 2 + a) * √(s ^ 2 + a))⁻¹ := by
      funext s
      simp [pull, div_eq_mul_inv]
    rw [h3]
    apply HasDerivAt.hasDerivWithinAt
    refine h2.congr_deriv ?_
    simp only [id_eq, Function.comp_apply]
    field_simp
    ring
  have hb : ∀ t ∈ Ici r, ‖(1 - 3 * (t ^ 2 / (t ^ 2 + a))) *
      ((t ^ 2 + a) * √(t ^ 2 + a))⁻¹‖ ≤ 2 / r ^ 3 := by
    intro t ht
    have hu : 0 < t ^ 2 + a := by positivity
    have h1 : 0 ≤ t ^ 2 / (t ^ 2 + a) := by positivity
    have h2 : t ^ 2 / (t ^ 2 + a) ≤ 1 := (div_le_one hu).mpr (by linarith)
    have h3 : r ^ 2 ≤ t ^ 2 + a := (pow_le_pow_left₀ hr.le ht 2).trans (by linarith)
    have h4 : r ≤ √(t ^ 2 + a) := le_sqrt_of_sq_le h3
    have h5 : r ^ 3 ≤ (t ^ 2 + a) * √(t ^ 2 + a) := by
      rw [pow_succ]
      exact mul_le_mul h3 h4 hr.le hu.le
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), div_eq_mul_inv (2 : ℝ)]
    have hh : |1 - 3 * (t ^ 2 / (t ^ 2 + a))| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul hh (inv_anti₀ (by positivity) h5) (by positivity) (by norm_num)
  simpa [Real.norm_eq_abs] using
    (convex_Ici r).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hy hx

/-- The loss from the inverse square force is integrable in log height. -/
lemma tail_gravity {S : System} {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (haM : a ≤ S.M) :
    1 - cut S / r / 2 ≤ r ^ 2 * pull a (r + 1) := by
  let D := S.M + 2
  have hm := S.M_pos
  have hD : 0 < D := by unfold D; positivity
  have ht : 0 < r + D := by positivity
  have h1 : (r + 1) ^ 2 + a ≤ (r + D) ^ 2 := by
    unfold D
    nlinarith
  have h2 : √((r + 1) ^ 2 + a) ≤ r + D := (sqrt_le_iff).mpr ⟨ht.le, h1⟩
  have h3 : ((r + 1) ^ 2 + a) * √((r + 1) ^ 2 + a) ≤ (r + D) ^ 3 := by
    rw [pow_succ (r + D) 2]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have he : cut S = 6 * D := rfl
  calc
    _ ≤ (r / (r + D)) ^ 3 := by
      rw [he, show 1 - 6 * D / r / 2 = 1 - 3 * (D / r) by ring]
      have h4 : 1 - D / r ≤ r / (r + D) := by
        field_simp
        nlinarith [sq_nonneg D]
      have h5 : 0 ≤ r / (r + D) := by positivity
      nlinarith only [h4, mul_nonneg (sq_nonneg (r / (r + D) - 1))
        (show 0 ≤ r / (r + D) + 2 by linarith)]
    _ = r ^ 2 * (r / (r + D) ^ 3) := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div₀ (by linarith : 0 ≤ r + 1) (by linarith : r ≤ r + 1) (by positivity) h3) (sq_nonneg _)

/-- Algebra for the two eigenvalues. The estimate is sharp at both ends u = ±1. -/
lemma quadratic_bound {u : ℝ} (hu : |u| ≤ 1) (x y : ℝ) :
    4 * |x| * |y| + 3 * u * y ^ 2 ≤ (5 + 3 * u) / 2 * (x ^ 2 + y ^ 2) := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  have h1 := mul_nonneg (show 0 ≤ 1 + u by linarith) (sq_nonneg (2 * |x| - |y|))
  have h2 := mul_nonneg (show 0 ≤ 1 - u by linarith) (sq_nonneg (|x| - 2 * |y|))
  rw [← sq_abs x, ← sq_abs y]
  linarith only [h1, h2]

/-- A primitive controlling the clock on one leg. σ is +1 on ascent and -1 on descent. -/
def budget (C σ r v : ℝ) :=
  (3 / 2 + 5 / 2 * σ) * log r - 5 / 2 * σ * (C / r) - 10 * (b r * v)

def budgetRate (C σ r v f : ℝ) :=
  ((3 / 2 + 5 / 2 * σ * (1 + C / r)) * (b r * v)
    + 5 * (r ^ 2 * f - (b r * v) ^ 2)) / scale r

lemma rate_bound {C σ r v f : ℝ} (hr : 0 < r) (hC : C ≤ r)
    (hu : |b r * v| ≤ 1) (hσ : σ * (b r * v) = |b r * v|)
    (hf : 1 - C / r / 2 ≤ r ^ 2 * f) :
    (5 + 3 * (b r * v)) / 2 ≤ scale r * budgetRate C σ r v f := by
  unfold budgetRate
  rw [mul_div_cancel₀ _ (scale_pos hr).ne']
  have h1 := (div_le_one hr).mpr hC
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hu)
  have h3 := mul_nonneg (abs_nonneg (b r * v)) (sub_nonneg.mpr hu)
  have h4 := congrArg (fun x => C / r * x) hσ
  change C / r * (σ * (b r * v)) = C / r * |b r * v| at h4
  linarith only [h2, h3, hf, hσ, h4, sq_abs (b r * v)]

end ThreeBody.SitnikovSize

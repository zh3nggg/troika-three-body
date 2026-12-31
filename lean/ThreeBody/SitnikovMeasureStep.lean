import ThreeBody.SitnikovMeasureState
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure

/-!
# One step of the splitting scheme

A kick followed by a drift preserves the area of the plane of states, and it follows the motion
up to an error of second order in the length of the step.
-/

open Set Filter Topology Real MeasureTheory
open scoped NNReal

namespace ThreeBody.Sitnikov

lemma continuous_pull {a : ℝ} (ha : 0 < a) : Continuous (pull a) := by
  have h1 : Continuous fun z : ℝ => (z ^ 2 + a) * √(z ^ 2 + a) := by fun_prop
  have h2 : ∀ z : ℝ, (z ^ 2 + a) * √(z ^ 2 + a) ≠ 0 := fun z => by
    have : 0 < z ^ 2 + a := by positivity
    positivity
  exact continuous_id.div h1 h2

namespace Motion

variable {S : System} {d : ℝ} {z v : ℝ → ℝ}

lemma dv' (h : Motion S.c d z v) (s : ℝ) :
    HasDerivAt v (-pull (S.c (d + s)) (z s)) s :=
  (h.dv s).congr_deriv (by simp [pull, neg_div])

/-- The speed changes at most at the rate `1 / m`. -/
lemma abs_speed_sub_le (h : Motion S.c d z v) (s : ℝ) : |v s - v 0| ≤ 1 / S.m * |s| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := v) (C := 1 / S.m)
    (fun x _ => (h.dv' x).hasDerivWithinAt)
    (fun x _ => by
      rw [norm_neg]; exact abs_pull_le S.m_pos (S.lower _)) (mem_univ 0) (mem_univ s)
  simpa [Real.norm_eq_abs] using this

lemma abs_speed_le (h : Motion S.c d z v) {r s : ℝ} (hr : |r| ≤ |s|) :
    |v r| ≤ |v 0| + 1 / S.m * |s| := by
  have h1 := h.abs_speed_sub_le r
  have h2 : |v r| ≤ |v 0| + |v r - v 0| := by
    calc |v r| = |v 0 + (v r - v 0)| := by rw [add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
  have h3 : 1 / S.m * |r| ≤ 1 / S.m * |s| :=
    mul_le_mul_of_nonneg_left hr (by have := S.m_pos; positivity)
  linarith

/-- During `[0, s]` the height changes at most by `|s|` times the largest speed. -/
lemma abs_height_sub_le (h : Motion S.c d z v) (s : ℝ) :
    |z s - z 0| ≤ (|v 0| + 1 / S.m * |s|) * |s| := by
  have := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := z)
    (C := |v 0| + 1 / S.m * |s|) (fun x _ => (h.dz x).hasDerivWithinAt)
    (fun x hx => h.abs_speed_le (by simpa using abs_sub_left_of_mem_uIcc hx))
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

end Motion

namespace System

variable (S : System)

/-- One step of the splitting scheme: a kick followed by a drift. -/
noncomputable def step (d h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + h * (x.2 - h * pull (S.c d) x.1), x.2 - h * pull (S.c d) x.1)

/-- **A step preserves the area.** -/
lemma measurePreserving_step (d h : ℝ) :
    MeasurePreserving (S.step d h) (volume : Measure (ℝ × ℝ)) volume := by
  have hc := continuous_pull (S.pos d)
  have h1 : MeasurePreserving (fun x : ℝ × ℝ => (x.1, x.2 - h * pull (S.c d) x.1))
      (volume : Measure (ℝ × ℝ)) volume := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun z v => v - h * pull (S.c d) z) ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ × ℝ => x.2 - h * pull (S.c d) x.1).measurable
    · exact Eventually.of_forall fun z => (measurePreserving_sub_right volume _).map_eq
  have h2 : MeasurePreserving (fun x : ℝ × ℝ => (x.1, x.2 + h * x.1))
      (volume : Measure (ℝ × ℝ)) volume := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun z v => v + h * z) ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ × ℝ => x.2 + h * x.1).measurable
    · exact Eventually.of_forall fun z => (measurePreserving_add_right volume _).map_eq
  have h3 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  exact ((h3.comp h2).comp h3).comp h1

/-- The constant in the error of one step for speeds up to `R`. -/
noncomputable def stepConst (R : ℝ) : ℝ :=
  2 / S.m + (2 / (S.m * √S.m) * (R + 1 / S.m) + 3 / 2 / S.m ^ 2 * S.L)

lemma stepConst_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ S.stepConst R := by
  have := S.m_pos; have := S.L_nonneg
  unfold stepConst; positivity

/-- **The error of one step is of second order.** -/
lemma dist_step_le (d : ℝ) {h R : ℝ} (hh : |h| ≤ 1) {x : ℝ × ℝ} (hx : |x.2| ≤ R) :
    dist (S.step d h x) (S.state d x h) ≤ S.stepConst R * h ^ 2 := by
  have hm := S.m_pos
  have hL := S.L_nonneg
  have hR : 0 ≤ R := (abs_nonneg _).trans hx
  have hM := S.motion_state d x
  set z := fun s => (S.state d x s).1 with hz
  set v := fun s => (S.state d x s).2 with hv
  have hz0 : z 0 = x.1 := by simp [hz]
  have hv0 : v 0 = x.2 := by simp [hv]
  have hsq : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
  set p := pull (S.c d) x.1 with hp
  have hpb : |p| ≤ 1 / S.m := abs_pull_le hm (S.lower d)
  have hsub : ∀ s ∈ uIcc 0 h, |s| ≤ |h| := fun s hs => by
    simpa using abs_sub_left_of_mem_uIcc hs
  -- the speed
  have e1 : |v h - (x.2 - h * p)| ≤
      (2 / (S.m * √S.m) * (R + 1 / S.m) + 3 / 2 / S.m ^ 2 * S.L) * h ^ 2 := by
    have := (convex_uIcc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => v s + s * p) (f' := fun s => -pull (S.c (d + s)) (z s) + 1 * p)
      (C := (2 / (S.m * √S.m) * (R + 1 / S.m) + 3 / 2 / S.m ^ 2 * S.L) * |h|)
      (fun s _ => ((hM.dv' s).add ((hasDerivAt_id s).mul_const p)).hasDerivWithinAt)
      (fun s hs => ?_) left_mem_uIcc right_mem_uIcc
    · simp only [Real.norm_eq_abs, zero_mul, add_zero, sub_zero, hv0] at this
      rw [mul_assoc, hsq] at this
      have h1 : v h - (x.2 - h * p) = v h + h * p - x.2 := by ring
      rw [h1]; exact this
    · have hs' := hsub s hs
      have hs1 := hs'.trans hh
      have h1 : |z s - x.1| ≤ (R + 1 / S.m) * |h| := by
        have h2 := hM.abs_height_sub_le s
        simp only [hz, hv, state_zero] at h2
        refine h2.trans (mul_le_mul (add_le_add hx ?_) hs' (abs_nonneg _) (by positivity))
        exact mul_le_of_le_one_right (by positivity) hs1
      have h3 := pull_sub_height hm (S.lower (d + s)) (z s) x.1
      have h4 := pull_sub_dist hm (S.lower (d + s)) (S.lower d) x.1
      have h5 := S.lip (d + s) d
      rw [add_sub_cancel_left] at h5
      have h6 : -pull (S.c (d + s)) (z s) + 1 * p
          = -((pull (S.c (d + s)) (z s) - pull (S.c (d + s)) x.1)
            + (pull (S.c (d + s)) x.1 - pull (S.c d) x.1)) := by rw [hp]; ring
      rw [h6, norm_neg, Real.norm_eq_abs]
      calc _ ≤ |pull (S.c (d + s)) (z s) - pull (S.c (d + s)) x.1|
            + |pull (S.c (d + s)) x.1 - pull (S.c d) x.1| := abs_add_le _ _
        _ ≤ 2 / (S.m * √S.m) * ((R + 1 / S.m) * |h|) + 3 / 2 / S.m ^ 2 * (S.L * |h|) := by
            refine add_le_add (h3.trans ?_) (h4.trans ?_)
            · exact mul_le_mul_of_nonneg_left h1 (by positivity)
            · exact mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left hs' hL))
                (by positivity)
        _ = _ := by ring
  -- the height
  have e2 : |z h - (x.1 + h * (x.2 - h * p))| ≤ 2 / S.m * h ^ 2 := by
    have := (convex_uIcc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => z s - s * (x.2 - h * p)) (f' := fun s => v s - 1 * (x.2 - h * p))
      (C := 2 / S.m * |h|)
      (fun s _ => ((hM.dz s).sub ((hasDerivAt_id s).mul_const _)).hasDerivWithinAt)
      (fun s hs => ?_) left_mem_uIcc right_mem_uIcc
    · simp only [Real.norm_eq_abs, zero_mul, sub_zero, hz0] at this
      rw [mul_assoc, hsq] at this
      have h1 : z h - (x.1 + h * (x.2 - h * p)) = z h - h * (x.2 - h * p) - x.1 := by ring
      rw [h1]; exact this
    · have hs' := hsub s hs
      have h1 := hM.abs_speed_sub_le s
      simp only [hv, state_zero] at h1
      have h2 : v s - 1 * (x.2 - h * p) = (v s - x.2) + h * p := by ring
      rw [h2, Real.norm_eq_abs]
      calc _ ≤ |v s - x.2| + |h * p| := abs_add_le _ _
        _ ≤ 1 / S.m * |h| + |h| * (1 / S.m) := by
            refine add_le_add (h1.trans (mul_le_mul_of_nonneg_left hs' (by positivity))) ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hpb (abs_nonneg _)
        _ = _ := by ring
  have hc : 0 ≤ 2 / (S.m * √S.m) * (R + 1 / S.m) + 3 / 2 / S.m ^ 2 * S.L := by positivity
  have hc' : 0 ≤ 2 / S.m := by positivity
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (S.step d h x).2]
  refine max_le (e2.trans ?_) (e1.trans ?_)
  · unfold stepConst; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · unfold stepConst; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- A step changes the speed by at most `|h| / m`. -/
lemma abs_step_speed_le (d h : ℝ) (x : ℝ × ℝ) :
    |(S.step d h x).2| ≤ |x.2| + 1 / S.m * |h| := by
  have hpb : |pull (S.c d) x.1| ≤ 1 / S.m := abs_pull_le S.m_pos (S.lower d)
  calc |x.2 - h * pull (S.c d) x.1| ≤ |x.2| + |h * pull (S.c d) x.1| := abs_sub _ _
    _ ≤ |x.2| + 1 / S.m * |h| := by
        rw [abs_mul, mul_comm (|h|)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hpb (abs_nonneg _))

end System

end ThreeBody.Sitnikov

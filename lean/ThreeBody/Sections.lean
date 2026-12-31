import ThreeBody.Containment
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactness.Compact

/-!
# A verifiable criterion for the phase lift

Collars are parametrised by `Y × (0,1)`, where `Y` is the (compact) parabolic set.  If the
gates contain sections of the phase circle, and the two sections differ by a phase with a
real-valued lift, then the phase advance lifts away from the gates.
-/

open Set Filter Topology MeasureTheory

namespace ThreeBody

/-- A continuous real lift of a circle-valued function that avoids `1`. -/
noncomputable def lift (u : Circle) : ℝ := Complex.arg ((u * Circle.exp Real.pi : Circle) : ℂ) - Real.pi

lemma exp_lift (u : Circle) : Circle.exp (lift u) = u := by
  rw [lift, Circle.exp_sub, Circle.exp_arg, mul_div_assoc, div_self', mul_one]

lemma lift_nonpos (u : Circle) : lift u ≤ 0 := by
  have := Complex.arg_le_pi ((u * Circle.exp Real.pi : Circle) : ℂ)
  rw [lift]; linarith

lemma neg_two_pi_lt_lift (u : Circle) : -(2 * Real.pi) < lift u := by
  have := Complex.neg_pi_lt_arg ((u * Circle.exp Real.pi : Circle) : ℂ)
  rw [lift]; linarith

lemma continuousAt_lift {u : Circle} (hu : u ≠ 1) : ContinuousAt lift u := by
  have h1 : ((u * Circle.exp Real.pi : Circle) : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => hu ?_, Circle.coe_ne_zero _⟩
    have h2 := Circle.exp_arg (u * Circle.exp Real.pi)
    rw [h] at h2
    exact (mul_eq_right.mp h2.symm)
  have h2 : ContinuousAt (fun v : Circle => ((v * Circle.exp Real.pi : Circle) : ℂ)) u := by
    fun_prop
  exact (ContinuousAt.comp (f := fun v : Circle => ((v * Circle.exp Real.pi : Circle) : ℂ))
    (g := Complex.arg) (Complex.continuousAt_arg h1) h2).sub continuousAt_const

lemma circle_cancel (a b c d : Circle) : b = a * b / (c * d) / (a / c) * d := by
  have h : a * b / (c * d) / (a / c) * d = b * (a * a⁻¹) * (c * c⁻¹) * (d * d⁻¹) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ac_rfl
  rw [h]; simp

variable {X : Type*} [TopologicalSpace X] {S : OpenPartialHomeomorph X X}

/-- **Section criterion.**  `α` is the departure phase; the departure phase avoids the
section `σ`, the arrival phase `α · exp(iτ)` avoids the section `σ · exp(ih)`. -/
noncomputable def phaseLiftOfSections (c : Collar S) {U V : Set X} (α σ : X → Circle)
    (h : X → ℝ) (H : ℝ)
    (hα : ContinuousOn α {x ∈ c.C | x ∉ U ∧ S x ∉ V})
    (hσ : ContinuousOn σ {x ∈ c.C | x ∉ U ∧ S x ∉ V})
    (hh : ContinuousOn h {x ∈ c.C | x ∉ U ∧ S x ∉ V})
    (hH : ∀ x ∈ c.C, |h x| ≤ H)
    (h₀ : ∀ x ∈ c.C, x ∉ U → α x ≠ σ x)
    (h₁ : ∀ x ∈ c.C, S x ∉ V → α x * Circle.exp (c.τ x) ≠ σ x * Circle.exp (h x)) :
    PhaseLift c U V where
  φ x := lift (α x * Circle.exp (c.τ x) / (σ x * Circle.exp (h x))) - lift (α x / σ x) + h x
  M := 2 * Real.pi + H
  continuousOn_φ := by
    have hτ : ContinuousOn c.τ {x ∈ c.C | x ∉ U ∧ S x ∉ V} :=
      c.continuousOn_τ.mono fun x hx => hx.1
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) hh
    · intro x hx
      refine ContinuousAt.comp_continuousWithinAt
        (f := fun x => α x * Circle.exp (c.τ x) / (σ x * Circle.exp (h x))) (g := lift)
        (continuousAt_lift ?_) ?_
      · exact fun hcon => h₁ x hx.1 hx.2.2 (div_eq_one.mp hcon)
      · exact ((hα x hx).mul (Circle.exp.continuous.continuousAt.comp_continuousWithinAt
          (hτ x hx))).div' ((hσ x hx).mul
          (Circle.exp.continuous.continuousAt.comp_continuousWithinAt (hh x hx)))
    · intro x hx
      refine ContinuousAt.comp_continuousWithinAt (f := fun x => α x / σ x) (g := lift)
        (continuousAt_lift ?_) ((hα x hx).div' (hσ x hx))
      exact fun hcon => h₀ x hx.1 hx.2.1 (div_eq_one.mp hcon)
  bound := by
    intro x hx _ _
    have a1 := lift_nonpos (α x * Circle.exp (c.τ x) / (σ x * Circle.exp (h x)))
    have a2 := neg_two_pi_lt_lift (α x * Circle.exp (c.τ x) / (σ x * Circle.exp (h x)))
    have a3 := lift_nonpos (α x / σ x)
    have a4 := neg_two_pi_lt_lift (α x / σ x)
    have a5 := abs_le.mp (hH x hx)
    rw [abs_le]; constructor <;> linarith [a5.1, a5.2]
  period := by
    intro x hx _ _
    have h2 : Circle.exp (c.τ x) = Circle.exp
        (lift (α x * Circle.exp (c.τ x) / (σ x * Circle.exp (h x))) - lift (α x / σ x) + h x) := by
      rw [Circle.exp_add, Circle.exp_sub, exp_lift, exp_lift]
      exact circle_cancel _ _ _ _
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h2
    exact ⟨m, by linarith [hm]⟩

end ThreeBody

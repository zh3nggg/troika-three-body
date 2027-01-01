import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Change of time
-/

open Set Filter

namespace ThreeBody.TimeChange

/-- For a positive continuous speed `g` on `[a, b]` there is a new time `S` with `S' = g`; the old
time is a differentiable function of the new one. -/
theorem exists_time {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (pos : ∀ t ∈ Icc a b, 0 < g t) :
    ∃ S : ℝ ≃o ℝ, S 0 = 0 ∧ (∀ t ∈ Icc a b, HasDerivAt S (g t) t) ∧
      ∀ t ∈ Icc a b, HasDerivAt S.symm (g t)⁻¹ (S t) := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hg
  set m := g t₀
  have hm : 0 < m := pos t₀ ht₀
  set G : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict g) with hG
  have Gc : Continuous G := (continuousOn_iff_continuous_domRestrict.mp hg).Icc_extend'
  have Ge (t) (ht : t ∈ Icc a b) : G t = g t := IccExtend_of_mem hab _ ht
  have Gm (t) : m ≤ G t := hmin (projIcc a b hab t).2
  set s : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, G τ
  have ds (t) : HasDerivAt s (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (Gc.intervalIntegrable _ _)
      (Gc.stronglyMeasurableAtFilter _ _) Gc.continuousAt
  have hs0 : s 0 = 0 := intervalIntegral.integral_same
  have dm (t) : HasDerivAt (fun t => s t - m * t) (G t - m) t :=
    ((ds t).sub ((hasDerivAt_id t).const_mul m)).congr_deriv (by rw [mul_one])
  have mono : Monotone fun t => s t - m * t := by
    refine monotone_of_deriv_nonneg (fun t => (dm t).differentiableAt) fun t => ?_
    rw [(dm t).deriv]; linarith [Gm t]
  have smono : StrictMono s := fun x y h => by
    have h1 := mono h.le
    have h2 : m * x < m * y := mul_lt_mul_of_pos_left h hm
    simp only at h1; linarith
  have surj : Function.Surjective s := fun y => by
    have cont : Continuous s := continuous_iff_continuousAt.mpr fun t => (ds t).continuousAt
    have hp : 0 ≤ |y| / m := by positivity
    have e : m * (|y| / m) = |y| := by field_simp
    have h1 := mono hp
    have h2 := mono (neg_nonpos.mpr hp)
    simp only [hs0, mul_zero, sub_zero, mul_neg, e] at h1 h2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (neg_le_self hp) cont.continuousOn
      (show y ∈ Icc (s (-(|y| / m))) (s (|y| / m)) from
        ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
    exact ⟨t, ht⟩
  refine ⟨smono.orderIsoOfSurjective s surj, hs0, fun t ht => Ge t ht ▸ ds t, fun t ht => ?_⟩
  set S := smono.orderIsoOfSurjective s surj
  have e : S.symm (S t) = t := S.symm_apply_apply t
  refine HasDerivAt.of_local_left_inverse S.symm.continuous.continuousAt (f := s) ?_ (pos t ht).ne'
    (Eventually.of_forall fun y => S.apply_symm_apply y)
  rw [e, ← Ge t ht]; exact ds t

end ThreeBody.TimeChange

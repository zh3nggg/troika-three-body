import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Averages along a linear circle action

`Φ s` is a one-parameter group of linear maps of period `1` with generator `A`, for instance the flow
of harmonic oscillators with equal frequencies.  The action need not be free.  We show that weighted
averages `∫ s in 0..1, w s • g (Φ s x)` of smooth functions are smooth and compute their derivative
along the orbits.
-/

open Set MeasureTheory

open scoped ContDiff

namespace ThreeBody.FastPhase

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A linear circle action with generator `A`. -/
structure Circle (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  Φ : ℝ → E →L[ℂ] E
  A : E →L[ℂ] E
  cont : Continuous Φ
  zero : Φ 0 = ContinuousLinearMap.id ℂ E
  one : Φ 1 = ContinuousLinearMap.id ℂ E
  deriv : ∀ x s, HasDerivAt (fun s => Φ s x) (A (Φ s x)) s
  comm : ∀ x s, Φ s (A x) = A (Φ s x)

variable (c : Circle E)

section

variable {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
  [NormedSpace ℂ G]

/-- General weighted average. -/
noncomputable def CJ (B : ℝ → F →L[ℂ] G) (g : E → F) (x : E) : G :=
  ∫ s in (0 : ℝ)..1, B s (g (c.Φ s x))

/-- The weight of the derivative. -/
noncomputable def dW (B : ℝ → F →L[ℂ] G) (s : ℝ) : (E →L[ℂ] F) →L[ℂ] (E →L[ℂ] G) :=
  (ContinuousLinearMap.compL ℂ E F G (B s)).comp ((ContinuousLinearMap.compL ℂ E E F).flip (c.Φ s))

lemma dW_cont {B : ℝ → F →L[ℂ] G} (hB : Continuous B) : Continuous (dW c B) :=
  ((ContinuousLinearMap.compL ℂ E F G).continuous.comp hB).clm_comp
    ((ContinuousLinearMap.compL ℂ E E F).flip.continuous.comp c.cont)

lemma dW_apply (B : ℝ → F →L[ℂ] G) (s : ℝ) (b : E →L[ℂ] F) (v : E) :
    dW c B s b v = B s (b (c.Φ s v)) := rfl

variable {c} {U : Set E} (hU : IsOpen U) (inv : ∀ x ∈ U, ∀ s, c.Φ s x ∈ U)
include hU inv

lemma hasFDerivAt_CJ {B : ℝ → F →L[ℂ] G} (hB : Continuous B) {g : E → F} (hg : ContDiffOn ℂ ∞ g U)
    {x : E} (hx : x ∈ U) : HasFDerivAt (CJ c B g) (CJ c (dW c B) (fderiv ℂ g) x) x := by
  have maps : MapsTo (fun p : E × ℝ => c.Φ p.2 p.1) (U ×ˢ Icc (0 : ℝ) 1) U :=
    fun p hp => inv _ hp.1 _
  have hc : Continuous fun p : E × ℝ => c.Φ p.2 p.1 :=
    (c.cont.comp continuous_snd).clm_apply continuous_fst
  have hg' : ContinuousOn (fderiv ℂ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have hd (y : E) (hy : y ∈ U) (s : ℝ) : HasFDerivAt (fun y => B s (g (c.Φ s y)))
      (dW c B s (fderiv ℂ g (c.Φ s y))) y := by
    have h1 : HasFDerivAt g (fderiv ℂ g (c.Φ s y)) (c.Φ s y) :=
      ((hg.contDiffAt (hU.mem_nhds (inv y hy s))).differentiableAt (by simp)).hasFDerivAt
    exact (B s).hasFDerivAt.comp y (h1.comp y (c.Φ s).hasFDerivAt)
  have key := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ) (μ := volume)
    (F := fun y (s : ℝ) => B s (g (c.Φ s y))) (hU.mem_nhds hx) (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (by simp) Ioc_subset_Icc_self
    ((hB.comp continuous_snd).continuousOn.clm_apply (hg.continuousOn.comp hc.continuousOn maps))
    (fun s _ y hy => (hd y hy s).differentiableAt.differentiableWithinAt)
    ((((dW_cont c hB).comp continuous_snd).continuousOn.clm_apply
      (hg'.comp hc.continuousOn maps)).congr fun p hp => (hd p.1 hp.1 p.2).fderiv)
  have e1 : CJ c B g = fun x => ∫ s in Ioc (0 : ℝ) 1, B s (g (c.Φ s x)) := by
    funext y; rw [CJ, intervalIntegral.integral_of_le zero_le_one]
  rw [e1, CJ, intervalIntegral.integral_of_le zero_le_one]
  refine key.congr_fderiv ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => (hd x hx s).fderiv)

end

lemma contDiffOn_CJ_nat {c : Circle E} {U : Set E} (hU : IsOpen U)
    (inv : ∀ x ∈ U, ∀ s, c.Φ s x ∈ U) (n : ℕ) :
    ∀ {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
      [NormedSpace ℂ G] {B : ℝ → F →L[ℂ] G} (_ : Continuous B) {g : E → F},
      ContDiffOn ℂ ∞ g U → ContDiffOn ℂ n (CJ c B g) U := by
  induction n with
  | zero =>
    intro F G _ _ _ _ B hB g hg
    exact contDiffOn_zero.mpr fun x hx =>
      (hasFDerivAt_CJ hU inv hB hg hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro F G _ _ _ _ B hB g hg
    push_cast
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨fun x hx =>
      (hasFDerivAt_CJ hU inv hB hg hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (dW_cont c hB) (hg.fderiv_of_isOpen hU (by simp))).congr
      fun x hx => (hasFDerivAt_CJ hU inv hB hg hx).fderiv

variable {c} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Scalar weight. -/
noncomputable def scalar (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] (w : ℝ → ℂ) (s : ℝ) :
    F →L[ℂ] F := w s • ContinuousLinearMap.id ℂ F

lemma scalar_cont {w : ℝ → ℂ} (hw : Continuous w) : Continuous (scalar F w) :=
  hw.smul continuous_const

section

variable {U : Set E} (hU : IsOpen U) (inv : ∀ x ∈ U, ∀ s, c.Φ s x ∈ U) {g : E → F}
  (hg : ContDiffOn ℂ ∞ g U) {x : E} (hx : x ∈ U)
include hU inv hg hx

omit hx in
lemma contDiffOn_CJ {w : ℝ → ℂ} (hw : Continuous w) : ContDiffOn ℂ ∞ (CJ c (scalar F w) g) U :=
  contDiffOn_infty.mpr fun n => contDiffOn_CJ_nat hU inv n (scalar_cont hw) hg

lemma hasDerivAt_circle (s : ℝ) : HasDerivAt (fun s : ℝ => g (c.Φ s x))
    (fderiv ℂ g (c.Φ s x) (c.A (c.Φ s x))) s := by
  have h1 : HasFDerivAt g (fderiv ℂ g (c.Φ s x)) (c.Φ s x) :=
    ((hg.contDiffAt (hU.mem_nhds (inv x hx s))).differentiableAt (by simp)).hasFDerivAt
  exact (h1.restrictScalars ℝ).comp_hasDerivAt s (c.deriv x s)

lemma cont_dcircle : Continuous fun s : ℝ => fderiv ℂ g (c.Φ s x) (c.A (c.Φ s x)) := by
  have hg' : ContinuousOn (fderiv ℂ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have h : Continuous fun s => c.Φ s x := c.cont.clm_apply continuous_const
  exact (hg'.comp_continuous h fun s => inv x hx s).clm_apply (c.A.continuous.comp h)

lemma fderiv_CJ_generator [CompleteSpace F] {w : ℝ → ℂ} (hw : Continuous w) :
    fderiv ℂ (CJ c (scalar F w) g) x (c.A x)
      = ∫ s in (0 : ℝ)..1, w s • fderiv ℂ g (c.Φ s x) (c.A (c.Φ s x)) := by
  have hg' : ContinuousOn (fderiv ℂ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have h : Continuous fun s => c.Φ s x := c.cont.clm_apply continuous_const
  have hi : IntervalIntegrable (fun s => dW c (scalar F w) s (fderiv ℂ g (c.Φ s x))) volume 0 1 :=
    ((dW_cont c (scalar_cont hw)).clm_apply
      (hg'.comp_continuous h fun s => inv x hx s)).intervalIntegrable _ _
  rw [(hasFDerivAt_CJ hU inv (scalar_cont hw) hg hx).fderiv, CJ,
    ContinuousLinearMap.intervalIntegral_apply hi]
  simp only [dW_apply, c.comm]; rfl

lemma fderiv_circle_mean [CompleteSpace F] :
    fderiv ℂ (CJ c (scalar F fun _ => 1) g) x (c.A x) = 0 := by
  rw [fderiv_CJ_generator hU inv hg hx continuous_const]
  simp only [one_smul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_circle hU inv hg hx s)
    ((cont_dcircle hU inv hg hx).intervalIntegrable _ _)]
  simp [c.zero, c.one]

lemma fderiv_circle_primitive [CompleteSpace F] :
    fderiv ℂ (CJ c (scalar F fun s => (s : ℂ)) g) x (c.A x)
      = g x - CJ c (scalar F fun _ => 1) g x := by
  have hs : Continuous fun s : ℝ => (s : ℂ) := Complex.continuous_ofReal
  have h : Continuous fun s => c.Φ s x := c.cont.clm_apply continuous_const
  have hc0 : Continuous fun s : ℝ => g (c.Φ s x) :=
    hg.continuousOn.comp_continuous h fun s => inv x hx s
  have hc := cont_dcircle hU inv hg hx
  have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) • g (c.Φ s x))
      ((s : ℂ) • fderiv ℂ g (c.Φ s x) (c.A (c.Φ s x)) + (1 : ℂ) • g (c.Φ s x)) s :=
    (Complex.ofRealCLM.hasDerivAt (x := s)).smul (hasDerivAt_circle hU inv hg hx s)
  have i1 : IntervalIntegrable (fun s : ℝ => (s : ℂ) • fderiv ℂ g (c.Φ s x) (c.A (c.Φ s x)))
      volume 0 1 := (hs.smul hc).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s : ℝ => (1 : ℂ) • g (c.Φ s x)) volume 0 1 :=
    (hc0.const_smul (1 : ℂ)).intervalIntegrable _ _
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => h1 s)
    (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2] at h2
  rw [fderiv_CJ_generator hU inv hg hx hs, CJ]
  have e : (fun s => scalar F (fun _ => 1) s (g (c.Φ s x))) = fun s => (1 : ℂ) • g (c.Φ s x) := rfl
  rw [e]
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, sub_zero, c.one,
    ContinuousLinearMap.id_apply] at h2 ⊢
  exact eq_sub_of_add_eq h2

end

end ThreeBody.FastPhase

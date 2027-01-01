import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Weighted averages along a direction

`J w g x = ∫ s in 0..1, w s • g (x + s e)`.  If `g` is smooth (in the complex sense) on an open set
`U` which is invariant under the real translations along `e`, so is `J w g`, and differentiation
commutes with `J`.
-/

open Set MeasureTheory

open scoped ContDiff

namespace ThreeBody.FastPhase

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Weighted average along `e`. -/
noncomputable def J (e : E) (w : ℝ → ℂ) (g : E → F) (x : E) : F :=
  ∫ s in (0 : ℝ)..1, w s • g (x + (s : ℂ) • e)

variable {e : E} {U : Set E} (hU : IsOpen U) (inv : ∀ x ∈ U, ∀ r : ℝ, x + (r : ℂ) • e ∈ U)
  {w : ℝ → ℂ} (hw : Continuous w)
include hU inv hw

lemma hasFDerivAt_J {g : E → F} (hg : ContDiffOn ℂ ∞ g U) {x : E} (hx : x ∈ U) :
    HasFDerivAt (J e w g) (J e w (fderiv ℂ g) x) x := by
  have maps : MapsTo (fun p : E × ℝ => p.1 + (p.2 : ℂ) • e) (U ×ˢ Icc (0 : ℝ) 1) U :=
    fun p hp => inv _ hp.1 _
  have hc : Continuous fun p : E × ℝ => p.1 + (p.2 : ℂ) • e := by fun_prop
  have hg' : ContinuousOn (fderiv ℂ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have hd (y : E) (hy : y ∈ U) (s : ℝ) :
      HasFDerivAt (fun y => w s • g (y + (s : ℂ) • e)) (w s • fderiv ℂ g (y + (s : ℂ) • e)) y := by
    have h1 : HasFDerivAt g (fderiv ℂ g (y + (s : ℂ) • e)) (y + (s : ℂ) • e) :=
      ((hg.contDiffAt (hU.mem_nhds (inv y hy s))).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun y => y + (s : ℂ) • e) (ContinuousLinearMap.id ℂ E) y :=
      (hasFDerivAt_id y).add_const _
    have h3 : HasFDerivAt (fun y => g (y + (s : ℂ) • e)) (fderiv ℂ g (y + (s : ℂ) • e)) y := by
      simpa [Function.comp_def] using h1.comp y h2
    exact h3.const_smul (w s)
  have key := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ) (μ := volume)
    (F := fun y (s : ℝ) => w s • g (y + (s : ℂ) • e)) (hU.mem_nhds hx) (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (by simp) Ioc_subset_Icc_self
    ((hw.comp continuous_snd).continuousOn.smul (hg.continuousOn.comp hc.continuousOn maps))
    (fun s _ y hy => (hd y hy s).differentiableAt.differentiableWithinAt)
    (((hw.comp continuous_snd).continuousOn.smul (hg'.comp hc.continuousOn maps)).congr
      fun p hp => (hd p.1 hp.1 p.2).fderiv)
  have e1 : J e w g = fun x => ∫ s in Ioc (0 : ℝ) 1, w s • g (x + (s : ℂ) • e) := by
    funext y; rw [J, intervalIntegral.integral_of_le zero_le_one]
  rw [e1, J, intervalIntegral.integral_of_le zero_le_one]
  refine key.congr_fderiv ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => (hd x hx s).fderiv)

end

lemma contDiffOn_J_nat {e : E} {U : Set E} (hU : IsOpen U)
    (inv : ∀ x ∈ U, ∀ r : ℝ, x + (r : ℂ) • e ∈ U) {w : ℝ → ℂ} (hw : Continuous w) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F},
      ContDiffOn ℂ ∞ g U → ContDiffOn ℂ n (J e w g) U := by
  induction n with
  | zero =>
    intro F _ _ g hg
    exact contDiffOn_zero.mpr fun x hx =>
      (hasFDerivAt_J hU inv hw hg hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro F _ _ g hg
    push_cast
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨fun x hx =>
      (hasFDerivAt_J hU inv hw hg hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (hg.fderiv_of_isOpen hU (by simp))).congr
      fun x hx => (hasFDerivAt_J hU inv hw hg hx).fderiv

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma contDiffOn_J {e : E} {U : Set E} (hU : IsOpen U)
    (inv : ∀ x ∈ U, ∀ r : ℝ, x + (r : ℂ) • e ∈ U) {w : ℝ → ℂ} (hw : Continuous w) {g : E → F}
    (hg : ContDiffOn ℂ ∞ g U) : ContDiffOn ℂ ∞ (J e w g) U :=
  contDiffOn_infty.mpr fun n => contDiffOn_J_nat hU inv hw n hg

/-- Derivative along the orbit. -/
lemma hasDerivAt_orbit {e : E} {U : Set E} (hU : IsOpen U)
    (inv : ∀ x ∈ U, ∀ r : ℝ, x + (r : ℂ) • e ∈ U) {g : E → F} (hg : ContDiffOn ℂ ∞ g U) {x : E}
    (hx : x ∈ U) (s : ℝ) : HasDerivAt (fun s : ℝ => g (x + (s : ℂ) • e))
      (fderiv ℂ g (x + (s : ℂ) • e) e) s := by
  have h1 : HasFDerivAt g (fderiv ℂ g (x + (s : ℂ) • e)) (x + (s : ℂ) • e) :=
    ((hg.contDiffAt (hU.mem_nhds (inv x hx s))).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => x + (s : ℂ) • e) e s := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).smul_const e).const_add x
    simpa using h
  exact (h1.restrictScalars ℝ).comp_hasDerivAt s h2

variable [CompleteSpace F]

omit [CompleteSpace F] in
/-- The derivative of the average along `e`. -/
lemma fderiv_J_apply {e : E} {U : Set E} (hU : IsOpen U)
    (inv : ∀ x ∈ U, ∀ r : ℝ, x + (r : ℂ) • e ∈ U) {w : ℝ → ℂ} (hw : Continuous w) {g : E → F}
    (hg : ContDiffOn ℂ ∞ g U) {x : E} (hx : x ∈ U) : fderiv ℂ (J e w g) x e
      = ∫ s in (0 : ℝ)..1, w s • fderiv ℂ g (x + (s : ℂ) • e) e := by
  have hg' : ContinuousOn (fderiv ℂ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have hc : Continuous fun s : ℝ => fderiv ℂ g (x + (s : ℂ) • e) :=
    hg'.comp_continuous (by fun_prop) fun s => inv x hx s
  have hi : IntervalIntegrable (fun s => w s • fderiv ℂ g (x + (s : ℂ) • e)) volume 0 1 :=
    (hw.smul hc).intervalIntegrable _ _
  rw [(hasFDerivAt_J hU inv hw hg hx).fderiv, J, ContinuousLinearMap.intervalIntegral_apply hi]
  rfl

lemma fderiv_mean {e : E} {U : Set E} (hU : IsOpen U)
    (inv : ∀ x ∈ U, ∀ r : ℝ, x + (r : ℂ) • e ∈ U) {g : E → F} (hg : ContDiffOn ℂ ∞ g U)
    (per : ∀ x, g (x + e) = g x) {x : E} (hx : x ∈ U) :
    fderiv ℂ (J e (fun _ => 1) g) x e = 0 := by
  have hg' : ContinuousOn (fderiv ℂ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have hc : Continuous fun s : ℝ => fderiv ℂ g (x + (s : ℂ) • e) e :=
    (hg'.comp_continuous (by fun_prop) fun s => inv x hx s).clm_apply continuous_const
  rw [fderiv_J_apply hU inv continuous_const hg hx]
  simp only [one_smul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_orbit hU inv hg hx s) (hc.intervalIntegrable _ _)]
  simp [per]

lemma fderiv_primitive {e : E} {U : Set E} (hU : IsOpen U)
    (inv : ∀ x ∈ U, ∀ r : ℝ, x + (r : ℂ) • e ∈ U) {g : E → F} (hg : ContDiffOn ℂ ∞ g U)
    (per : ∀ x, g (x + e) = g x) {x : E} (hx : x ∈ U) :
    fderiv ℂ (J e (fun s => (s : ℂ)) g) x e = g x - J e (fun _ => 1) g x := by
  have hg' : ContinuousOn (fderiv ℂ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have hc : Continuous fun s : ℝ => fderiv ℂ g (x + (s : ℂ) • e) e :=
    (hg'.comp_continuous (by fun_prop) fun s => inv x hx s).clm_apply continuous_const
  have hc0 : Continuous fun s : ℝ => g (x + (s : ℂ) • e) :=
    hg.continuousOn.comp_continuous (by fun_prop) fun s => inv x hx s
  have hs : Continuous fun s : ℝ => (s : ℂ) := Complex.continuous_ofReal
  have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) • g (x + (s : ℂ) • e))
      ((s : ℂ) • fderiv ℂ g (x + (s : ℂ) • e) e + (1 : ℂ) • g (x + (s : ℂ) • e)) s :=
    (Complex.ofRealCLM.hasDerivAt (x := s)).smul (hasDerivAt_orbit hU inv hg hx s)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => h1 s)
    (((hs.smul hc).add (hc0.const_smul (1 : ℂ))).intervalIntegrable _ _)
  have i1 : IntervalIntegrable (fun s : ℝ => (s : ℂ) • fderiv ℂ g (x + (s : ℂ) • e) e) volume 0 1 :=
    (hs.smul hc).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s : ℝ => (1 : ℂ) • g (x + (s : ℂ) • e)) volume 0 1 :=
    (hc0.const_smul (1 : ℂ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2] at h2
  rw [fderiv_J_apply hU inv hs hg hx, J]
  simp only [Complex.ofReal_one, one_smul, per, Complex.ofReal_zero, zero_smul, sub_zero] at h2 ⊢
  exact eq_sub_of_add_eq h2

end ThreeBody.FastPhase

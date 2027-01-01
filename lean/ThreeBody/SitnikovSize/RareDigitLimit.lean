import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A two-sided exponential estimate for a dimension excess determines its
logarithmic asymptotic. Finiteness is needed only near the limit point.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit
open Real Set Filter Topology
open scoped ENNReal

variable {a c C l : ℝ} {F : ℝ → ℝ≥0∞}

lemma excess_bounds (hc : 0 < c) (hC : 0 < C) (hl : 0 < l)
    (lo : ENNReal.ofReal (1 + c * Real.exp (-(a/l))) ≤ F l)
    (hi : F l ≤ ENNReal.ofReal (1 + C * Real.exp (-(a/l)))) :
    l*Real.log c-a ≤ l*Real.log ((F l).toReal-1) ∧
    l*Real.log ((F l).toReal-1) ≤ l*Real.log C-a := by
  have hf : F l ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  have h₁ := ENNReal.toReal_mono hf lo
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  rw [ENNReal.toReal_ofReal (by positivity)] at h₁ h₂
  have hx : c*Real.exp (-(a/l)) ≤ (F l).toReal-1 := by linarith only [h₁]
  have hy : (F l).toReal-1 ≤ C*Real.exp (-(a/l)) := by linarith only [h₂]
  have hp : 0 < c*Real.exp (-(a/l)) := by positivity
  have h₃ := Real.log_le_log hp hx
  have h₄ := Real.log_le_log (hp.trans_le hx) hy
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at h₃
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at h₄
  have he : l*(a/l) = a := mul_div_cancel₀ _ hl.ne'
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left h₃ hl.le]
  · linarith only [he,mul_le_mul_of_nonneg_left h₄ hl.le]

theorem log_limit (hc : 0 < c) (hC : 0 < C)
    (lo : ∀ᶠ l : ℝ in 𝓝[>] 0, ENNReal.ofReal (1 + c * Real.exp (-(a/l))) ≤ F l)
    (hi : ∀ᶠ l : ℝ in 𝓝[>] 0, F l ≤ ENNReal.ofReal (1 + C * Real.exp (-(a/l)))) :
    Tendsto (fun l : ℝ => l*Real.log ((F l).toReal-1)) (𝓝[>] 0) (𝓝 (-a)) := by
  have hlin (D : ℝ) :
      Tendsto (fun l : ℝ => l*Real.log D-a) (𝓝[>] 0) (𝓝 (-a)) := by
    have h₀ : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h₀.mul_const (Real.log D)).sub_const a
  have h : ∀ᶠ l : ℝ in 𝓝[>] 0, l*Real.log c-a ≤ l*Real.log ((F l).toReal-1) ∧
      l*Real.log ((F l).toReal-1) ≤ l*Real.log C-a := by
    filter_upwards [lo,hi,self_mem_nhdsWithin] with l hlo hhi hl
    exact excess_bounds hc hC hl hlo hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlin c) (hlin C)
    (h.mono fun _ hh => hh.1) (h.mono fun _ hh => hh.2)

end ThreeBody.SitnikovSize.RareDigit

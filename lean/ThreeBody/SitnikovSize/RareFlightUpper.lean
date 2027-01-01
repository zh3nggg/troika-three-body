import ThreeBody.SitnikovSize.RareFlightOccupation

/-!
Quantitative upper bounds at positive rates. The second exponent uses
only a positive lower density at one end for one pair of cutoffs.
No gate or coding assumption enters either estimate.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking
open scoped ENNReal

variable {S : System} {d l a : ℝ} {U A : Set (ℝ × ℝ)}

lemma round_upper (ha : 1 ≤ a) (hl : 0 < l) (hu : l < 1/192) :
    ∃ D : ℕ, 1 < (D:ℝ) ∧ l*(exponent D + Real.log 4) < a ∧
      4/((D:ℝ)-1) ≤ 384*Real.exp (-(a/l)) := by
  let x := Real.exp (a/l)
  have he : 192 ≤ x := by
    have hh := (lt_div_iff₀ hl).mpr (show 192*l < a by linarith only [ha,hu])
    unfold x
    linarith only [hh,Real.add_one_le_exp (a/l)]
  let D := ⌊x/48⌋₊
  have h₀ : 0 < x := Real.exp_pos _
  have h₁ : (D:ℝ) ≤ x/48 := Nat.floor_le (by positivity)
  have h₂ : x/48 < (D:ℝ)+1 := Nat.lt_floor_add_one _
  have hd : 1 < (D:ℝ) := by linarith only [h₂,he]
  refine ⟨D,hd,?_,?_⟩
  · have hh : (6*(D:ℝ)+2)*4 < Real.exp (a/l) := by
      change _ < x
      linarith only [h₁,he]
    have hg := Real.log_lt_log (by positivity) hh
    rw [Real.log_mul (by positivity) (by norm_num),Real.log_exp] at hg
    exact (lt_div_iff₀' hl).mp hg
  · rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_div_iff₀ (sub_pos.mpr hd) h₀).mpr (by
      change 4*x ≤ _
      linarith only [he,h₂])

theorem free_upper (h : S.Symmetric) (hl : 0 < l) (hu : l < 1/192) (d : ℝ) :
    dimH (sparsePlane S d l) ≤ ENNReal.ofReal (1 + 384 * Real.exp (-(1/l))) := by
  obtain ⟨D,hd,hr,he⟩ := round_upper le_rfl hl hu
  have h₀ := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hh : l*exponent D < 1 := by linarith only [hr,mul_pos hl h₀]
  exact (sparse_bound h hl.le hd hh d).trans (ENNReal.ofReal_le_ofReal (add_le_add_right he 1))

theorem visits_upper (h : S.Symmetric) (hl : 0 < l) (hu : l < 1/192) (d : ℝ) :
    dimH (sparsePlane S d l ∩ {x | visits S d x}) ≤
      ENNReal.ofReal (1 + 384 * Real.exp (-(2/l))) := by
  obtain ⟨D,hd,hr,he⟩ := round_upper (by norm_num : (1:ℝ) ≤ 2) hl hu
  exact (biased_bound h hl.le hd hr d).trans (ENNReal.ofReal_le_ofReal (add_le_add_right he 1))

end ThreeBody.SitnikovSize.RareFlight

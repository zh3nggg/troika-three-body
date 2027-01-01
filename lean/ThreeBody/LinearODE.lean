import Mathlib.Analysis.ODE.ExistUnique

/-!
# Linear differential equations have solutions on the whole interval
-/

open Set Metric

open scoped NNReal

namespace ThreeBody.LinearODE

variable {n : ℕ}

/-- Coordinates cut off at `± R`. -/
def clamp (R : ℝ) (u : Fin n → ℝ) : Fin n → ℝ := fun i => max (-R) (min R (u i))

lemma lipschitz_clamp (R : ℝ) : LipschitzWith 1 (clamp R : (Fin n → ℝ) → Fin n → ℝ) := by
  have h : LipschitzWith 1 fun x : ℝ => max (-R) (min R x) :=
    (LipschitzWith.id.const_min R).const_max (-R)
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have := h.dist_le_mul (u i) (v i)
  rw [NNReal.coe_one, one_mul] at this
  exact this.trans (dist_le_pi_dist u v i)

lemma norm_clamp_le {R : ℝ} (hR : 0 ≤ R) (u : Fin n → ℝ) : ‖clamp R u‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma norm_clamp_le_norm {R : ℝ} (hR : 0 ≤ R) (u : Fin n → ℝ) : ‖clamp R u‖ ≤ ‖u‖ := by
  have h0 : clamp R (0 : Fin n → ℝ) = 0 := by ext i; simp [clamp, hR]
  have := (lipschitz_clamp (n := n) R).dist_le_mul u 0
  rwa [NNReal.coe_one, one_mul, h0, dist_zero_right, dist_zero_right] at this

lemma clamp_eq {R : ℝ} {u : Fin n → ℝ} (hu : ‖u‖ ≤ R) : clamp R u = u := by
  ext i
  have := abs_le.mp ((norm_le_pi_norm u i).trans hu)
  simp only [clamp]
  rw [min_eq_right this.2, max_eq_right this.1]

/-- A linear equation with continuous coefficients has a solution on the whole interval. -/
theorem exists_solution {a b : ℝ} (hab : a ≤ b) {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hA : ContinuousOn A (Icc a b)) (u₀ : Fin n → ℝ) :
    ∃ u : ℝ → Fin n → ℝ, u a = u₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t := by
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set M : ℝ≥0 := M'.toNNReal
  have hM (t) (ht : t ∈ Icc a b) : ‖A t‖ ≤ M := (hM' t ht).trans (Real.le_coe_toNNReal _)
  set R : ℝ≥0 := ⟨gronwallBound ‖u₀‖ M 0 (b - a), by
    rw [gronwallBound_ε0]; positivity⟩
  set ℓ : ℝ≥0 := ⟨b - a, by linarith⟩
  have hf : IsPicardLindelof (fun t u => A t (clamp R u)) (⟨a, le_rfl, hab⟩ : Icc a b) u₀
      (M * R * ℓ) 0 (M * R) M := by
    refine ⟨fun t ht => ?_, fun u _ => ?_, fun t ht u _ => ?_, ?_⟩
    · refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun u v => ?_)
      rw [dist_eq_norm, ← map_sub]
      refine ((A t).le_opNorm _).trans (mul_le_mul (hM t ht) ?_ (norm_nonneg _) M.2)
      have := (lipschitz_clamp (n := n) (R : ℝ)).dist_le_mul u v
      rwa [NNReal.coe_one, one_mul, dist_eq_norm] at this
    · exact hA.clm_apply continuousOn_const
    · refine ((A t).le_opNorm _).trans ?_
      rw [NNReal.coe_mul]
      exact mul_le_mul (hM t ht) (norm_clamp_le R.2 u) (norm_nonneg _) M.2
    · have : max (b - a) (a - a) = b - a := max_eq_left (by linarith)
      simp only [this, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      exact le_rfl
  obtain ⟨u, h0, hu⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u, h0, fun t ht => ?_⟩
  have hb : ‖u t‖ ≤ R := by
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (δ := ‖u₀‖) (K := M) (ε := 0)
      (fun s hs => (hu s hs).continuousWithinAt)
      (fun s hs => (hu s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (by rw [show u a = u₀ from h0])
      (fun s hs => by
        rw [add_zero]
        exact ((A s).le_opNorm _).trans (mul_le_mul (hM s ⟨hs.1, hs.2.le⟩)
          (norm_clamp_le_norm R.2 _) (norm_nonneg _) M.2)) t ht
    refine this.trans ?_
    change _ ≤ gronwallBound ‖u₀‖ M 0 (b - a)
    rw [gronwallBound_ε0, gronwallBound_ε0]
    gcongr
    exact ht.2
  have := hu t ht
  rwa [clamp_eq hb] at this

end ThreeBody.LinearODE

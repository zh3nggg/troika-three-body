import ThreeBody.KSRegion
import ThreeBody.KSHamiltonianMotion

/-!
# The average of the perturbation along the fast rotation, at real points
-/

open Set Matrix MeasureTheory

namespace ThreeBody.KS

open FastPhase

lemma norm_fast_sq (z : Phase) : ‖z.1‖ ^ 2 = ∑ i, ‖cu i z‖ ^ 2 + ∑ i, ‖cU i z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; rfl

lemma norm_fast_point {l : ℝ} (A B : ℝ) (u U : Fin 4 → ℝ) (r P : Fin 3 → ℝ) :
    ‖(point l A B u U r P).1‖ ^ 2 = u ⬝ᵥ u / l ^ 2 + l ^ 2 * (U ⬝ᵥ U) := by
  rw [norm_fast_sq]
  simp only [cu_point, cU_point, Complex.norm_real, Real.norm_eq_abs, sq_abs, dotProduct,
    Finset.sum_div, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

lemma point_snd (l A B : ℝ) (u U : Fin 4 → ℝ) (r P : Fin 3 → ℝ) : (point l A B u U r P).2
    = (fun j => ((r j / A : ℝ) : ℂ), fun j => ((P j / B : ℝ) : ℂ)) := by
  refine Prod.ext ?_ ?_
  · funext j; exact cr_point l A B u U r P j
  · funext j; exact cP_point l A B u U r P j

/-- The rotation of a real point. -/
lemma turn_point {l : ℝ} (hl : l ≠ 0) (A B : ℝ) (u U : Fin 4 → ℝ) (r P : Fin 3 → ℝ) (s : ℝ) :
    turn s (point l A B u U r P)
      = point l A B (fun i => Real.cos (2 * Real.pi * s) * u i
          - Real.sin (2 * Real.pi * s) * (l ^ 2 * U i))
        (fun i => Real.sin (2 * Real.pi * s) * u i / l ^ 2 + Real.cos (2 * Real.pi * s) * U i)
        r P := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  refine phase_ext (fun i => ?_) (fun i => ?_) ?_
  · rw [cu_turn, cu_point, cU_point, cu_point]; push_cast; field_simp
  · rw [cU_turn, cu_point, cU_point, cU_point]; push_cast; field_simp
  · rw [turn_snd, point_snd, point_snd]

/-- Averages of quadratic trigonometric polynomials. -/
lemma trig_average (α β γ κ : ℝ) : ∫ s in (0 : ℝ)..1, (Real.cos (2 * Real.pi * s) ^ 2 * α
    - 2 * (Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * s)) * γ
    + Real.sin (2 * Real.pi * s) ^ 2 * β - κ) = (α + β) / 2 - κ := by
  have hπ := Real.pi_pos
  have d (s : ℝ) : HasDerivAt (fun s => α * (s / 2 + Real.sin (2 * Real.pi * s)
      * Real.cos (2 * Real.pi * s) / (4 * Real.pi)) + β * (s / 2 - Real.sin (2 * Real.pi * s)
      * Real.cos (2 * Real.pi * s) / (4 * Real.pi)) - γ * (Real.sin (2 * Real.pi * s) ^ 2
        / (2 * Real.pi)) - κ * s)
      (Real.cos (2 * Real.pi * s) ^ 2 * α
        - 2 * (Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * s)) * γ
        + Real.sin (2 * Real.pi * s) ^ 2 * β - κ) s := by
    have hl : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have h1 := (hl.sin.mul hl.cos).div_const (4 * Real.pi)
    have h2 := (hasDerivAt_id s).div_const 2
    have h3 := (hl.sin.pow 2).div_const (2 * Real.pi)
    have h4 := (hasDerivAt_id s).const_mul κ
    refine ((((h2.add h1).const_mul α).add ((h2.sub h1).const_mul β)).sub (h3.const_mul γ)).sub h4
      |>.congr_deriv ?_
    have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    simp only [Nat.cast_ofNat]
    field_simp
    linear_combination (-(4 * (α + β))) * e
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

/-- **The average of the perturbation** at a real point, if the potential is almost constant along the
rotation. -/
theorem mean_point {l A B μ ν k R ρ Q M δ v e : ℝ} {σ : ℂ} (hl : 0 < l) (hA : A ≠ 0) (hB : B ≠ 0)
    (hμ : 0 < μ) (hδ : 0 < δ) {V : Slow → ℂ} {X : Obs (region R ρ Q M δ) (poisson σ)}
    (hX : ∀ z ∈ (region R ρ Q M δ).U, X.1 z = pert l A B μ ν k V z) {u U : Fin 4 → ℝ}
    {r P : Fin 3 → ℝ} (hz : point l A B u U r P ∈ core R ρ Q M) {W : (Fin 3 → ℝ) → ℝ}
    (hW : ∀ x, V (fun j => (x j : ℂ), fun j => (r j : ℂ)) = W x)
    (he : ∀ x, len x ≤ l ^ 2 * R ^ 2 → |W x - v| ≤ e) :
    |(((region_symmetry σ R ρ Q M δ).mean X).1 (point l A B u U r P)).re
      - 8 * Real.pi * μ * l ^ 2 * ((P ⬝ᵥ P / (2 * ν) + v) * ((u ⬝ᵥ u + l ^ 4 * (U ⬝ᵥ U)) / 2) - k)|
      ≤ 8 * Real.pi * μ * l ^ 2 * (l ^ 2 * R ^ 2 * e) := by
  set z := point l A B u U r P with hzdef
  set c := 8 * Real.pi * μ * l ^ 2 with hc
  have c0 : 0 < c := by positivity
  set w : ℝ → Fin 4 → ℝ := fun s i => Real.cos (2 * Real.pi * s) * u i
    - Real.sin (2 * Real.pi * s) * (l ^ 2 * U i) with hw
  set q := P ⬝ᵥ P / (2 * ν) + v with hq
  have sub : ∀ y ∈ core R ρ Q M, y ∈ (region R ρ Q M δ).U := fun y hy =>
    ⟨y, hy, by rw [sub_self, norm_zero]; positivity⟩
  have ww (s : ℝ) : w s ⬝ᵥ w s = Real.cos (2 * Real.pi * s) ^ 2 * (u ⬝ᵥ u)
      - 2 * (Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * s)) * (l ^ 2 * (u ⬝ᵥ U))
      + Real.sin (2 * Real.pi * s) ^ 2 * (l ^ 4 * (U ⬝ᵥ U)) := by
    simp only [hw, dotProduct, Fin.sum_univ_four]; ring
  have wle (s : ℝ) : w s ⬝ᵥ w s ≤ l ^ 2 * R ^ 2 := by
    have h1 := (turn_core hz s).1
    rw [hzdef, turn_point hl.ne'] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_fast_point] at h2
    have h3 : 0 ≤ l ^ 2 * ((fun i => Real.sin (2 * Real.pi * s) * u i / l ^ 2
        + Real.cos (2 * Real.pi * s) * U i) ⬝ᵥ fun i => Real.sin (2 * Real.pi * s) * u i / l ^ 2
        + Real.cos (2 * Real.pi * s) * U i) :=
      mul_nonneg (sq_nonneg l) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have h4 : w s ⬝ᵥ w s / l ^ 2 ≤ R ^ 2 := by
      change (w s ⬝ᵥ w s) / l ^ 2 + _ ≤ R ^ 2 at h2; linarith
    rw [div_le_iff₀ (by positivity)] at h4; linarith
  have val (s : ℝ) : X.1 (turn s z) = ((c * (w s ⬝ᵥ w s * (P ⬝ᵥ P / (2 * ν) + W (ks (w s))) - k) : ℝ)
      : ℂ) := by
    rw [hX _ (sub _ (turn_core hz s)), hzdef, turn_point hl.ne']
    exact pert_point hl.ne' hA hB μ ν k (w s) _ r P (hW _)
  set main : ℝ → ℝ := fun s => c * (w s ⬝ᵥ w s * q - k) with hmain
  have cm : Continuous main := by
    simp only [hmain, ww]; fun_prop
  have cf : Continuous fun s => X.1 (turn s z) :=
    X.2.1.continuousOn.comp_continuous (circle.cont.clm_apply continuous_const)
      fun s => sub _ (turn_core hz s)
  have im : ∫ s in (0 : ℝ)..1, (main s : ℂ)
      = ((c * (q * ((u ⬝ᵥ u + l ^ 4 * (U ⬝ᵥ U)) / 2) - k) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal]
    congr 1
    have := trig_average (c * q * (u ⬝ᵥ u)) (c * q * (l ^ 4 * (U ⬝ᵥ U)))
      (c * q * (l ^ 2 * (u ⬝ᵥ U))) (c * k)
    rw [show c * (q * ((u ⬝ᵥ u + l ^ 4 * (U ⬝ᵥ U)) / 2) - k)
      = (c * q * (u ⬝ᵥ u) + c * q * (l ^ 4 * (U ⬝ᵥ U))) / 2 - c * k by ring, ← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hmain, ww]; ring
  have e1 : ((region_symmetry σ R ρ Q M δ).mean X).1 z = ∫ s in (0 : ℝ)..1, X.1 (turn s z) := by
    change ∫ s in (0 : ℝ)..1, (1 : ℂ) • X.1 (turn s z) = _
    simp only [one_smul]
  have e2 := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := 1)
    (cf.intervalIntegrable 0 1) ((Complex.continuous_ofReal.comp cm).intervalIntegrable 0 1)
  have e3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s => X.1 (turn s z) - (main s : ℂ)) (C := c * (l ^ 2 * R ^ 2 * e)) fun s _ => by
      have h0 : 0 ≤ w s ⬝ᵥ w s := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have h1 := he (ks (w s)) (by rw [len_ks]; exact wle s)
      rw [val, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show c * (w s ⬝ᵥ w s * (P ⬝ᵥ P / (2 * ν) + W (ks (w s))) - k) - main s
          = c * (w s ⬝ᵥ w s * (W (ks (w s)) - v)) by simp only [hmain, hq]; ring,
        abs_mul c, abs_mul (w s ⬝ᵥ w s), abs_of_pos c0, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (wle s) h1 (abs_nonneg _) (by positivity)) c0.le
  rw [sub_zero, abs_one, mul_one] at e3
  simp only [Function.comp_def] at e2
  rw [e2, im, ← e1] at e3
  have e4 := (Complex.abs_re_le_norm _).trans e3
  rwa [Complex.sub_re, Complex.ofReal_re] at e4

end ThreeBody.KS

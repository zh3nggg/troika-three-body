import ThreeBody.KSHamiltonian

/-!
# Every collision-free motion of the pair is a motion of the regularised Hamiltonian
-/

open Set Matrix

namespace ThreeBody.KS

lemma oscillator_point (l A B : ℝ) (u U : Fin 4 → ℝ) (r P : Fin 3 → ℝ) :
    oscillator (point l A B u U r P)
      = ((Real.pi * (u ⬝ᵥ u / l ^ 2 + l ^ 2 * (U ⬝ᵥ U)) : ℝ) : ℂ) := by
  simp only [oscillator, cu_point, cU_point, dotProduct, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by ring

lemma pert_point {l A B : ℝ} (hl : l ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (μ ν k : ℝ) {V : Slow → ℂ}
    {v : ℝ} (u U : Fin 4 → ℝ) (r P : Fin 3 → ℝ)
    (hv : V (fun j => ((ks u j : ℝ) : ℂ), fun j => (r j : ℂ)) = v) :
    pert l A B μ ν k V (point l A B u U r P)
      = ((8 * Real.pi * μ * l ^ 2 * (u ⬝ᵥ u * (P ⬝ᵥ P / (2 * ν) + v) - k) : ℝ) : ℂ) := by
  have e : 8 * Real.pi * μ * l ^ 2 * (u ⬝ᵥ u * (P ⬝ᵥ P / (2 * ν) + v) - k)
      = 8 * Real.pi * μ * l ^ 2 * (l ^ 2 * (u ⬝ᵥ u / l ^ 2)
        * (B ^ 2 / (2 * ν) * (P ⬝ᵥ P / B ^ 2) + v) - k) := by
    have e1 : l ^ 2 * (u ⬝ᵥ u / l ^ 2) = u ⬝ᵥ u := by field_simp
    have e2 : B ^ 2 / (2 * ν) * (P ⬝ᵥ P / B ^ 2) = P ⬝ᵥ P / (2 * ν) := by field_simp
    rw [e1, e2]
  rw [pert, sum_cu_point, sum_cP_point, place_point l A B u U r P hl hA, hv, e]
  push_cast
  rfl

/-- **The regularised equations are Hamilton's equations.**  Let `(x, p, r, P)` be a motion on `[a, b]`
without collision of the pair, with total energy `-η`, for the potential `V` (holomorphic near the
motion).  In a new time `T` with `dT = dt / (8 π μ l² |x|)` it is the projection of a solution `γ` of
Hamilton's equations for `oscillator + pert`, lying on the zero level; the oscillator has the value
`8 π μ l² |x| (|p|²/(2μ) + η)`. -/
theorem exists_hamiltonian_motion {V : Slow → ℂ} {V' : ℝ → Slow →L[ℂ] ℂ}
    {x p r P gx gr : ℝ → Fin 3 → ℝ} {v : ℝ → ℝ} {μ ν k η l A B a b : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    (hA : A ≠ 0) (hB : B ≠ 0) (unit : 8 * μ * η * l ^ 4 = 1) (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (μ⁻¹ • p t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (-(k / len (x t) ^ 3) • x t - gx t) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, HasDerivWithinAt r (ν⁻¹ • P t) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, HasDerivWithinAt P (-gr t) (Icc a b) t)
    (ne : ∀ t ∈ Icc a b, x t ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasFDerivAt V (V' t) (fun j => (x t j : ℂ), fun j => (r t j : ℂ)))
    (hV' : ∀ t ∈ Icc a b, ∀ w, V' t w = ∑ j, (gx t j : ℂ) * w.1 j + ∑ j, (gr t j : ℂ) * w.2 j)
    (hv : ∀ t ∈ Icc a b, V (fun j => (x t j : ℂ), fun j => (r t j : ℂ)) = v t)
    (energy : ∀ t ∈ Icc a b, p t ⬝ᵥ p t / (2 * μ) - k / len (x t) + P t ⬝ᵥ P t / (2 * ν) + v t
      = -η) :
    ∃ (T : ℝ ≃o ℝ) (γ : ℝ → Phase), T 0 = 0 ∧
      (∀ t ∈ Icc a b, HasDerivAt T (1 / (8 * Real.pi * μ * l ^ 2 * len (x t))) t) ∧
      (∀ t ∈ Icc a b, (∃ u, ks u = x t ∧
          γ (T t) = point l A B u ((2 : ℝ) • lift (p t) u) (r t) (P t)) ∧
        oscillator (γ (T t))
          = ((8 * Real.pi * μ * l ^ 2 * (len (x t) * (p t ⬝ᵥ p t / (2 * μ) + η)) : ℝ) : ℂ) ∧
        oscillator (γ (T t)) + pert l A B μ ν k V (γ (T t)) = 0) ∧
      ∀ t ∈ Ioo a b, HasDerivAt γ ((poisson (1 / (A * B : ℝ) : ℝ)).𝕁
        (fderiv ℂ oscillator (γ (T t)) + fderiv ℂ (pert l A B μ ν k V) (γ (T t)))) (T t) := by
  have hμ' := hμ.ne'
  have hl' := hl.ne'
  set c : ℝ := 8 * Real.pi * μ * l ^ 2 with hc
  have c0 : 0 < c := by positivity
  obtain ⟨S, u, U, S0, dS, dS', lifted, motion⟩ := exists_regular_motion
    (E := fun t => η + P t ⬝ᵥ P t / (2 * ν) + v t) hμ' hab hx hp ne
    (fun t ht => by linarith [energy t ht])
  let T : ℝ ≃o ℝ := S.trans (OrderIso.mulLeft₀ c⁻¹ (inv_pos.mpr c0))
  have hT (t) : T t = c⁻¹ * S t := rfl
  have cT (t) : c * T t = S t := by rw [hT, mul_inv_cancel_left₀ c0.ne']
  refine ⟨T, fun τ => point l A B (u (c * τ)) (U (c * τ)) (r (S.symm (c * τ)))
    (P (S.symm (c * τ))), by rw [hT, S0, mul_zero], fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine ((dS t ht).const_mul c⁻¹).congr_deriv ?_
    rw [one_div, one_div, ← mul_inv]
  · obtain ⟨h1, h2, -⟩ := lifted t ht
    have hlen : len (x t) = u (S t) ⬝ᵥ u (S t) := by rw [← h1, len_ks]
    have pos : 0 < len (x t) := len_pos (ne t ht)
    have hUU : U (S t) ⬝ᵥ U (S t) = 4 * ((p t ⬝ᵥ p t) * len (x t)) := by
      rw [h2, hlen, ← lift_dot_lift, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have osc : Real.pi * (u (S t) ⬝ᵥ u (S t) / l ^ 2 + l ^ 2 * (U (S t) ⬝ᵥ U (S t)))
        = c * (len (x t) * (p t ⬝ᵥ p t / (2 * μ) + η)) := by
      have e1 : 1 / l ^ 2 = 8 * μ * η * l ^ 2 := by
        field_simp; linarith
      have e2 : μ * (p t ⬝ᵥ p t / (2 * μ)) = p t ⬝ᵥ p t / 2 := by field_simp
      rw [hUU, ← hlen, hc, div_eq_mul_one_div, e1]
      linear_combination (-(8 * Real.pi * l ^ 2 * len (x t))) * e2
    simp only [cT, OrderIso.symm_apply_apply]
    refine ⟨⟨u (S t), h1, by rw [h2]⟩, by rw [oscillator_point, osc], ?_⟩
    rw [oscillator_point, osc, pert_point hl' hA hB μ ν k (v := v t) _ _ _ _
      (by rw [h1]; exact hv t ht), ← Complex.ofReal_add, Complex.ofReal_eq_zero, ← hlen]
    have en := energy t ht
    have e : len (x t) * (k / len (x t)) = k := mul_div_cancel₀ k pos.ne'
    change c * _ + c * _ = 0
    linear_combination c * len (x t) * en + c * e
  · have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have nb := Icc_mem_nhds ht.1 ht.2
    have es : S.symm (S t) = t := S.symm_apply_apply t
    obtain ⟨d1, d2⟩ := motion t ht
    obtain ⟨h1, -, -⟩ := lifted t ht'
    have hlen : len (x t) = u (S t) ⬝ᵥ u (S t) := by rw [← h1, len_ks]
    have d3 := HasDerivAt.scomp (S t) (h := S.symm)
      (by rw [es]; exact (hr t ht').hasDerivAt nb) (dS' t ht')
    have d4 := HasDerivAt.scomp (S t) (h := S.symm)
      (by rw [es]; exact (hP t ht').hasDerivAt nb) (dS' t ht')
    have dc : HasDerivAt (fun τ => c * τ) c (T t) := by
      simpa using (hasDerivAt_id (T t)).const_mul c
    have key := hasDerivAt_point (l := l) (A := A) (B := B)
      (HasDerivAt.scomp (T t) (h := fun τ => c * τ) (by rw [cT]; exact d1) dc)
      (HasDerivAt.scomp (T t) (h := fun τ => c * τ) (by rw [cT]; exact d2) dc)
      (HasDerivAt.scomp (T t) (h := fun τ => c * τ) (by rw [cT]; exact d3) dc)
      (HasDerivAt.scomp (T t) (h := fun τ => c * τ) (by rw [cT]; exact d4) dc)
    refine key.congr_deriv ?_
    simp only [cT, es, hlen]
    exact (vector_field hl' hA hB hμ' unit (V' := V' t) (v := v t) (u (S t)) (U (S t)) (r t) (P t)
      (gx t) (gr t) (by rw [h1]; exact hV t ht') (hV' t ht') (by rw [h1]; exact hv t ht')).symm

end ThreeBody.KS

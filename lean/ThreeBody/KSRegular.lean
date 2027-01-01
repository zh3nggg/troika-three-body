import ThreeBody.KSMotion
import ThreeBody.TimeChange

/-!
# From Newton's equations to the regularised equations, with the change of time

`x` is the relative position in a close pair, `p` its momentum, `G` the force of the other bodies with
the sign changed, `-E` the osculating energy of the pair (which varies with time).  In the new time
`S`, `dS = dt / |x|`, the lifted motion solves equations without singularity at `u = 0`.
-/

open Set Matrix

namespace ThreeBody.KS

theorem exists_regular_motion {x p G : ℝ → Fin 3 → ℝ} {E : ℝ → ℝ} {μ k a b : ℝ} (hμ : μ ≠ 0)
    (hab : a ≤ b) (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (μ⁻¹ • p t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b,
      HasDerivWithinAt p (-(k / len (x t) ^ 3) • x t - G t) (Icc a b) t)
    (ne : ∀ t ∈ Icc a b, x t ≠ 0)
    (energy : ∀ t ∈ Icc a b, p t ⬝ᵥ p t / (2 * μ) - k / len (x t) = -E t) :
    ∃ (S : ℝ ≃o ℝ) (u U : ℝ → Fin 4 → ℝ), S 0 = 0 ∧
      (∀ t ∈ Icc a b, HasDerivAt S (1 / len (x t)) t) ∧
      (∀ t ∈ Icc a b, HasDerivAt S.symm (len (x t)) (S t)) ∧
      (∀ t ∈ Icc a b, ks (u (S t)) = x t ∧ U (S t) = (2 : ℝ) • lift (p t) (u (S t)) ∧
        gauge (u (S t)) (U (S t)) = 0) ∧
      ∀ t ∈ Ioo a b, HasDerivAt u ((1 / (4 * μ)) • U (S t)) (S t) ∧
        HasDerivAt U (-(2 * E t) • u (S t)
          - (2 * (u (S t) ⬝ᵥ u (S t))) • lift (G t) (u (S t))) (S t) := by
  have cx : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  have cp : ContinuousOn p (Icc a b) := fun t ht => (hp t ht).continuousWithinAt
  have pos (t) (ht : t ∈ Icc a b) : 0 < len (x t) := len_pos (ne t ht)
  obtain ⟨u, hu⟩ := exists_lift hab hx (cp.const_smul μ⁻¹) ne
  obtain ⟨S, S0, dS, dS'⟩ := TimeChange.exists_time hab (g := fun t => 1 / len (x t))
    (continuousOn_const.div (continuous_len.comp_continuousOn cx) fun t ht => (pos t ht).ne')
    fun t ht => one_div_pos.mpr (pos t ht)
  have dS'' (t) (ht : t ∈ Icc a b) : HasDerivAt S.symm (len (x t)) (S t) := by
    simpa using dS' t ht
  refine ⟨S, fun s => u (S.symm s), fun s => (2 : ℝ) • lift (p (S.symm s)) (u (S.symm s)),
    S0, dS, dS'', fun t ht => ?_, fun t ht => ?_⟩
  · simp only [OrderIso.symm_apply_apply]
    refine ⟨(hu t ht).1, trivial, ?_⟩
    rw [← lift_smul_left, gauge_lift]
  · have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have e : len (x t) = u t ⬝ᵥ u t := by rw [← (hu t ht').1, len_ks]
    have h0 : u t ⬝ᵥ u t ≠ 0 := e ▸ (pos t ht').ne'
    have hp' := hp t ht'
    have en := energy t ht'
    rw [← (hu t ht').1, len_ks] at hp' en
    obtain ⟨d1, d2⟩ := regularised hμ h0 (hu t ht').2 hp' en
    have nb := Icc_mem_nhds ht.1 ht.2
    have es : S.symm (S t) = t := S.symm_apply_apply t
    have c1 := HasDerivAt.scomp (S t) (h := S.symm) (by rw [es]; exact d1.hasDerivAt nb) (dS'' t ht')
    have c2 := HasDerivAt.scomp (S t) (h := S.symm) (by rw [es]; exact d2.hasDerivAt nb) (dS'' t ht')
    rw [e, smul_inv_smul₀ h0] at c1 c2
    simp only [es]
    exact ⟨c1, c2⟩

end ThreeBody.KS

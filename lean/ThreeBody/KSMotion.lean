import ThreeBody.KS
import ThreeBody.LinearODE
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lifting of motions by the KS map

Every curve `x` in `ℝ³ \ {0}` with continuous velocity is the image `ks u` of a curve satisfying the
bilinear relation (`exists_lift`).  If `x` is a motion in a Kepler field with an additional force, the
lift satisfies the regularised equations of motion (`regularised`), in which the singularity is gone.
-/

open Set Matrix

namespace ThreeBody.KS

section Derivatives

variable {u v : ℝ → Fin 4 → ℝ} {u' v' : Fin 4 → ℝ} {p : ℝ → Fin 3 → ℝ} {p' : Fin 3 → ℝ}
  {s : Set ℝ} {t : ℝ}

theorem hasDerivWithinAt_bil (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun t => bil (u t) (v t)) (bil u' (v t) + bil (u t) v') s t := by
  have U := hasDerivWithinAt_pi.mp hu
  have V := hasDerivWithinAt_pi.mp hv
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  fin_cases i
  · refine HasDerivWithinAt.congr_deriv ((((U 0).mul (V 0)).add ((U 1).mul (V 1))).sub
      ((U 2).mul (V 2)) |>.sub ((U 3).mul (V 3))) ?_
    simp [bil]; ring
  · refine HasDerivWithinAt.congr_deriv ((((U 0).mul (V 3)).add ((U 3).mul (V 0))).add
      ((U 1).mul (V 2)) |>.add ((U 2).mul (V 1))) ?_
    simp [bil]; ring
  · refine HasDerivWithinAt.congr_deriv ((((U 1).mul (V 3)).add ((U 3).mul (V 1))).sub
      ((U 0).mul (V 2)) |>.sub ((U 2).mul (V 0))) ?_
    simp [bil]; ring

theorem hasDerivWithinAt_ks (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun t => ks (u t)) ((2 : ℝ) • bil (u t) u') s t :=
  (hasDerivWithinAt_bil hu hu).congr_deriv (by rw [bil_comm u', two_smul])

theorem hasDerivWithinAt_lift (hp : HasDerivWithinAt p p' s t) (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun t => lift (p t) (u t)) (lift p' (u t) + lift (p t) u') s t := by
  have U := hasDerivWithinAt_pi.mp hu
  have P := hasDerivWithinAt_pi.mp hp
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  fin_cases i
  · refine HasDerivWithinAt.congr_deriv ((((P 0).mul (U 0)).add ((P 1).mul (U 3))).sub
      ((P 2).mul (U 2))) ?_
    simp [lift]; ring
  · refine HasDerivWithinAt.congr_deriv ((((P 0).mul (U 1)).add ((P 1).mul (U 2))).add
      ((P 2).mul (U 3))) ?_
    simp [lift]; ring
  · refine HasDerivWithinAt.congr_deriv ((((P 0).mul (U 2)).neg.add ((P 1).mul (U 1))).sub
      ((P 2).mul (U 0))) ?_
    simp [lift]; ring
  · refine HasDerivWithinAt.congr_deriv ((((P 0).mul (U 3)).neg.add ((P 1).mul (U 0))).add
      ((P 2).mul (U 1))) ?_
    simp [lift]; ring

end Derivatives

/-- Euclidean length. -/
noncomputable def len {n : ℕ} (x : Fin n → ℝ) : ℝ := √(x ⬝ᵥ x)

lemma len_eq_norm {n : ℕ} (x : Fin n → ℝ) : len x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, len]
  congr 1
  simp [dotProduct, pow_two]

lemma len_ks (u : Fin 4 → ℝ) : len (ks u) = u ⬝ᵥ u := by
  rw [len, ks_dot_ks, Real.sqrt_sq (show 0 ≤ u ⬝ᵥ u from Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))]

lemma len_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < len x := by
  rw [len_eq_norm, norm_pos_iff]; simpa using hx

lemma len_le (x : Fin 3 → ℝ) : len x ≤ 2 * ‖x‖ := by
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  have h (i) : x i * x i ≤ ‖x‖ ^ 2 := by
    have := norm_le_pi_norm x i
    rw [← abs_mul_abs_self, ← pow_two]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [h 0, h 1, h 2, sq_nonneg ‖x‖]

lemma abs_len_sub_le (x y : Fin 3 → ℝ) : |len x - len y| ≤ 2 * ‖x - y‖ := by
  refine le_trans ?_ (len_le (x - y))
  simp only [len_eq_norm]
  exact abs_norm_sub_norm_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma continuous_len {n : ℕ} : Continuous (len : (Fin n → ℝ) → ℝ) := by
  unfold len dotProduct
  fun_prop

/-- `lift` as a linear map into the space of operators. -/
noncomputable def liftL : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (lift : (Fin 3 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ) (fun p q u => lift_add_left u p q)
      (fun c p u => lift_smul_left u p c)
      (fun p u v => by
        ext i; fin_cases i <;> simp [lift] <;> ring)
      (fun c p u => lift_smul_right u p c))

lemma liftL_apply (p : Fin 3 → ℝ) (u : Fin 4 → ℝ) : liftL p u = lift p u := rfl

/-- **Lifting of curves.**  The lift satisfies the bilinear relation by `gauge_lift`. -/
theorem exists_lift {x x' : ℝ → Fin 3 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) (cx : ContinuousOn x' (Icc a b))
    (ne : ∀ t ∈ Icc a b, x t ≠ 0) :
    ∃ u : ℝ → Fin 4 → ℝ, ∀ t ∈ Icc a b, ks (u t) = x t ∧
      HasDerivWithinAt u ((1 / (2 * (u t ⬝ᵥ u t))) • lift (x' t) (u t)) (Icc a b) t := by
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  have hlen : ContinuousOn (fun t => len (x t)) (Icc a b) := continuous_len.comp_continuousOn hxc
  have pos (t) (ht : t ∈ Icc a b) : 0 < len (x t) := len_pos (ne t ht)
  have hA : ContinuousOn (fun t => (1 / (2 * len (x t))) • liftL (x' t)) (Icc a b) :=
    (continuousOn_const.div (continuousOn_const.mul hlen) fun t ht => by
      exact (mul_pos two_pos (pos t ht)).ne').smul (liftL.continuous.comp_continuousOn cx)
  obtain ⟨u₀, hu₀⟩ := ks_surjective (x a)
  obtain ⟨u, h0, hu⟩ := LinearODE.exists_solution hab hA u₀
  have hu (t) (ht : t ∈ Icc a b) :
      HasDerivWithinAt u ((1 / (2 * len (x t))) • lift (x' t) (u t)) (Icc a b) t := hu t ht
  have hy (t) (ht : t ∈ Icc a b) : HasDerivWithinAt (fun t => ks (u t) - x t)
      (((u t ⬝ᵥ u t - len (x t)) / len (x t)) • x' t) (Icc a b) t := by
    refine ((hasDerivWithinAt_ks (hu t ht)).sub (hx t ht)).congr_deriv ?_
    have e : bil (u t) ((1 / (2 * len (x t))) • lift (x' t) (u t))
        = (1 / (2 * len (x t))) • bil (u t) (lift (x' t) (u t)) := by
      ext i; fin_cases i <;> simp [bil] <;> ring
    rw [e, bil_lift]
    have := (pos t ht).ne'
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hq : ContinuousOn (fun t => 2 * ‖x' t‖ / len (x t)) (Icc a b) :=
    (continuousOn_const.mul cx.norm).div hlen fun t ht => (pos t ht).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := M)
    (fun t ht => (hy t ht).continuousWithinAt)
    (fun t ht => (hy t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by rw [show u a = u₀ from h0, hu₀, sub_self])
    (fun t ht => by
      have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
      have hp := pos t ht'
      have h1 := abs_len_sub_le (ks (u t)) (x t)
      rw [len_ks] at h1
      have h2 := (Real.le_norm_self _).trans (hM t ht')
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hp]
      calc |u t ⬝ᵥ u t - len (x t)| / len (x t) * ‖x' t‖
          ≤ 2 * ‖ks (u t) - x t‖ / len (x t) * ‖x' t‖ := by gcongr
        _ = 2 * ‖x' t‖ / len (x t) * ‖ks (u t) - x t‖ := by ring
        _ ≤ _ := by gcongr)
  refine ⟨u, fun t ht => ?_⟩
  have e : ks (u t) = x t := sub_eq_zero.mp (zero t ht)
  have := hu t ht
  rw [← e, len_ks] at this
  exact ⟨e, this⟩

/-- **The regularised equations.**  Let `μ x' = p` and `p' = - k x / |x|³ - G`, let `u` be the lift of
`x`, `U = 2 lift p u` the lifted momentum, and let `E` be minus the energy of the Kepler motion.
In the time with `dt = |u|² ds` the equations are `u' = U / (4 μ)`, `U' = - 2 E u - 2 |u|² lift G u`. -/
theorem regularised {u : ℝ → Fin 4 → ℝ} {p : ℝ → Fin 3 → ℝ} {G : Fin 3 → ℝ} {μ k E : ℝ} {s : Set ℝ}
    {t : ℝ} (hμ : μ ≠ 0) (h0 : u t ⬝ᵥ u t ≠ 0)
    (hu : HasDerivWithinAt u ((1 / (2 * (u t ⬝ᵥ u t))) • lift (μ⁻¹ • p t) (u t)) s t)
    (hp : HasDerivWithinAt p (-(k / (u t ⬝ᵥ u t) ^ 3) • ks (u t) - G) s t)
    (energy : p t ⬝ᵥ p t / (2 * μ) - k / (u t ⬝ᵥ u t) = -E) :
    HasDerivWithinAt u ((u t ⬝ᵥ u t)⁻¹ • (1 / (4 * μ)) • (2 : ℝ) • lift (p t) (u t)) s t ∧
    HasDerivWithinAt (fun t => (2 : ℝ) • lift (p t) (u t))
      ((u t ⬝ᵥ u t)⁻¹ • (-(2 * E) • u t - (2 * (u t ⬝ᵥ u t)) • lift G (u t))) s t := by
  constructor
  · refine hu.congr_deriv ?_
    rw [lift_smul_left]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · refine ((hasDerivWithinAt_lift hp hu).const_smul (2 : ℝ)).congr_deriv ?_
    have e1 : lift (-(k / (u t ⬝ᵥ u t) ^ 3) • ks (u t) - G) (u t)
        = -(k / (u t ⬝ᵥ u t) ^ 3) • (u t ⬝ᵥ u t) • u t - lift G (u t) := by
      rw [sub_eq_add_neg, lift_add_left, lift_smul_left, lift_ks, ← neg_one_smul ℝ G,
        lift_smul_left, neg_one_smul, sub_eq_add_neg]
    rw [e1, lift_smul_left, lift_smul_right, lift_smul_right, lift_lift]
    have e2 : p t ⬝ᵥ p t = 2 * μ * (k / (u t ⬝ᵥ u t) - E) := by
      have := energy
      field_simp at this ⊢
      linarith
    rw [e2]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

end ThreeBody.KS

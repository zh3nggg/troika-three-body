import ThreeBody.KSRegion
import ThreeBody.NewtonPotential

/-!
# The perturbation is small on the complex domain

Units `r = J² r̃`, `P = P̃ / J`.  On a complex neighbourhood of the core, of width independent of `J`,
the Hamiltonian vector field of the perturbation is at most `C / J²`; the constant does not depend on
the size `M` of the region.
-/

open Set Matrix

open scoped ContDiff

namespace ThreeBody.KS

open FastPhase

variable {l μ ν k g₁ β₁ g₂ β₂ R ρ Q M δ J : ℝ}

lemma norm_bil_le {u v : Fin 4 → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hu : ∀ i, ‖u i‖ ≤ a)
    (hv : ∀ i, ‖v i‖ ≤ b) (j : Fin 3) : ‖bil u v j‖ ≤ 4 * (a * b) := by
  have h (i k) : ‖u i * v k‖ ≤ a * b := by
    rw [norm_mul]; exact mul_le_mul (hu i) (hv k) (norm_nonneg _) ha
  have t4 (w x y z : ℂ) : ‖w + x + y + z‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ + ‖z‖ := by
    linarith [norm_add_le (w + x + y) z, norm_add_le (w + x) y, norm_add_le w x]
  have s4 (w x y z : ℂ) : ‖w + x - y - z‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ + ‖z‖ := by
    linarith [norm_sub_le (w + x - y) z, norm_sub_le (w + x) y, norm_add_le w x]
  fin_cases j
  · exact (s4 _ _ _ _).trans (by linarith [h 0 0, h 1 1, h 2 2, h 3 3])
  · exact (t4 _ _ _ _).trans (by linarith [h 0 3, h 3 0, h 1 2, h 2 1])
  · exact (s4 _ _ _ _).trans (by linarith [h 1 3, h 3 1, h 0 2, h 2 0])

lemma norm_lift_le {p : Fin 3 → ℂ} {u : Fin 4 → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hp : ∀ i, ‖p i‖ ≤ a)
    (hu : ∀ i, ‖u i‖ ≤ b) (j : Fin 4) : ‖lift p u j‖ ≤ 3 * (a * b) := by
  have h (i k) : ‖p i * u k‖ ≤ a * b := by
    rw [norm_mul]; exact mul_le_mul (hp i) (hu k) (norm_nonneg _) ha
  have t3 (w x y : ℂ) : ‖w + x + y‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ := by
    linarith [norm_add_le (w + x) y, norm_add_le w x]
  have s3 (w x y : ℂ) : ‖w + x - y‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ := by
    linarith [norm_sub_le (w + x) y, norm_add_le w x]
  fin_cases j
  · exact (s3 _ _ _).trans (by linarith [h 0 0, h 1 3, h 2 2])
  · exact (t3 _ _ _).trans (by linarith [h 0 1, h 1 2, h 2 3])
  · refine (s3 _ _ _).trans ?_
    rw [norm_neg]; linarith [h 0 2, h 1 1, h 2 0]
  · refine (t3 _ _ _).trans ?_
    rw [norm_neg]; linarith [h 0 3, h 1 0, h 2 1]

/-- Points of the domain: sizes of the coordinates and distances of the bodies. -/
lemma region_point (hl : 0 < l) (hJ : 0 < J) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R)
    (far : J ^ 2 * (2 * δ) + 4 * (l * (R + 2)) ^ 2 ≤ J ^ 2 * ρ / 16) {z : Phase}
    (hz : z ∈ (region R ρ Q M δ).U) :
    (∀ i, ‖cu i z‖ ≤ R + 2) ∧ (∀ j, ‖cP j z‖ ≤ Q + 2) ∧ ∃ ℓ : ℝ, J ^ 2 * ρ ≤ ℓ ∧
      ∀ β : ℝ, |β| ≤ 1 → ℓ ^ 2 / 4 ≤ (side β (place l (J ^ 2) z) ⬝ᵥ side β (place l (J ^ 2) z)).re ∧
        ∀ i, ‖side β (place l (J ^ 2) z) i‖ ≤ 2 * ℓ := by
  obtain ⟨z₀, ⟨a, r, P, b, -, d, e⟩, h⟩ := hz
  obtain ⟨n1, n2, n3, n4⟩ := norm_coord_le (z - z₀)
  have cu_le (i) : ‖cu i z‖ ≤ R + 2 := by
    have h1 := (PiLp.norm_apply_le z₀.1 (Sum.inl i)).trans a
    have h2 := norm_add_le (cu i (z - z₀)) (cu i z₀)
    rw [← map_add, sub_add_cancel] at h2
    have h3 : ‖cu i z₀‖ ≤ R := h1
    linarith [n1 i]
  refine ⟨cu_le, fun j => ?_, J ^ 2 * len r, by gcongr, fun β hβ => ?_⟩
  · have h0 : cP j z₀ = (P j : ℂ) := by rw [cP_apply, e]
    have h2 := norm_add_le (cP j (z - z₀)) (cP j z₀)
    rw [← map_add, sub_add_cancel, h0, Complex.norm_real] at h2
    linarith [n4 j, norm_le_pi_norm P j]
  · refine near_real (w₀ := fun j => J ^ 2 * r j) (by positivity [hρ.le.trans b]) ?_ fun i => ?_
    · have : len r ^ 2 = r ⬝ᵥ r :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (r i))
      rw [mul_pow, this, dot3, dot3]; ring
    · have h0 : cr i z₀ = (r i : ℂ) := by rw [cr_apply, e]
      have h1 : side β (place l (J ^ 2) z) i - ((J ^ 2 * r i : ℝ) : ℂ)
          = (J ^ 2 : ℂ) * cr i (z - z₀)
            + β * bil ((l : ℂ) • uL z) ((l : ℂ) • uL z) i := by
        rw [map_sub, h0]
        simp only [side, place, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rL,
          ContinuousLinearMap.coe_pi']
        push_cast; ring
      rw [h1]
      have h2 := norm_bil_le (u := (l : ℂ) • uL z) (v := (l : ℂ) • uL z) (a := l * (R + 2))
        (b := l * (R + 2)) (by positivity) (fun i => by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
          exact mul_le_mul_of_nonneg_left (cu_le i) hl.le) (fun i => by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
          exact mul_le_mul_of_nonneg_left (cu_le i) hl.le) i
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hJ.le, Real.norm_eq_abs]
      have h3 : J ^ 2 * ‖cr i (z - z₀)‖ ≤ J ^ 2 * (2 * δ) :=
        mul_le_mul_of_nonneg_left ((n3 i).trans h.le) (by positivity)
      have h4 := mul_le_mul hβ h2 (norm_nonneg _) zero_le_one
      have h5 : J ^ 2 * ρ ≤ J ^ 2 * len r := by gcongr
      nlinarith

/-- The constant of the estimate. -/
noncomputable def bound (l μ ν g₁ g₂ R ρ Q : ℝ) : ℝ :=
  let c := 8 * Real.pi * μ * l ^ 2
  let F := R + 2
  4 * (0 + c * (l ^ 2 * (2 * F * (3 * (Q + 2) ^ 2 / (2 * ν) + 2 * (g₁ + g₂) / ρ)
      + 4 * F ^ 2 * (2 * l ^ 2 * (3 * (16 * (g₁ + g₂) / ρ ^ 2 * F))))))
    + 3 * (c * (l ^ 2 * (4 * F ^ 2) * ((Q + 2) / ν))
      + c * (l ^ 2 * (4 * F ^ 2) * (16 * (g₁ + g₂) / ρ ^ 2)))

/-- **The Hamiltonian vector field of the perturbation has size `O(1 / J²)`.** -/
theorem norm_pert_le (hl : 0 < l) (hμ : 0 < μ) (hν : 0 < ν) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (b1 : |β₁| ≤ 1) (b2 : |β₂| ≤ 1) (hJ : 1 ≤ J) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (far : J ^ 2 * (2 * δ) + 4 * (l * (R + 2)) ^ 2 ≤ J ^ 2 * ρ / 16) {z : Phase}
    (hz : z ∈ (region R ρ Q M δ).U) :
    ‖jay (J⁻¹ : ℝ) (fderiv ℂ (pert l (J ^ 2) J⁻¹ μ ν k (newtonV g₁ β₁ g₂ β₂)) z)‖
      ≤ bound l μ ν g₁ g₂ R ρ Q / J ^ 2 := by
  have J0 : 0 < J := by linarith
  obtain ⟨hu, hP, ℓ, hℓ, hs⟩ := region_point hl J0 hρ hδ hδ1 hR far hz
  have ℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have pos (β : ℝ) (hβ : |β| ≤ 1) :
      0 < (side β (place l (J ^ 2) z) ⬝ᵥ side β (place l (J ^ 2) z)).re :=
    lt_of_lt_of_le (by positivity) (hs β hβ).1
  obtain ⟨V', hV, eV⟩ := hasFDerivAt_newtonV (g₁ := g₁) (g₂ := g₂) (pos β₁ b1) (pos β₂ b2)
  obtain ⟨v1, v2, v3⟩ := newtonV_bounds ℓ0 hg₁ hg₂ b1 b2 (hs β₁ b1) (hs β₂ b2)
  obtain ⟨L, hL, L1, L2, L3, L4⟩ := hasFDerivAt_pert l (J ^ 2) J⁻¹ μ ν k hV eV
  rw [hL.fderiv]
  set G := g₁ + g₂ with hG
  have G0 : 0 ≤ G := by positivity
  set F := R + 2 with hF
  have F0 : 0 < F := by positivity
  set c := 8 * Real.pi * μ * l ^ 2 with hc
  have c0 : 0 < c := by positivity
  have nc : ‖(8 * Real.pi * μ * l ^ 2 : ℂ)‖ = c := by
    rw [show (8 * Real.pi * μ * l ^ 2 : ℂ) = ((c : ℝ) : ℂ) by rw [hc]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg c0.le]
  have nl : ‖(l ^ 2 : ℂ)‖ = l ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have nJ : ‖((J⁻¹ : ℝ) : ℂ)‖ = J⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set e := 1 / J ^ 2 with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; exact one_le_pow₀ hJ
  have i1 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ
  -- the sums
  have nN : ‖∑ i, cu i z ^ 2‖ ≤ 4 * F ^ 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => F ^ 2) fun i _ => ?_).trans
      (le_of_eq ?_))
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
    · simp
  have nS : ‖∑ j, cP j z ^ 2‖ ≤ 3 * (Q + 2) ^ 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (Q + 2) ^ 2) fun i _ => ?_).trans
      (le_of_eq ?_))
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hP i) 2
    · simp
  -- the potential and its gradients
  have hV1 : 2 * G / ℓ ≤ e * (2 * G / ρ) := by
    calc 2 * G / ℓ ≤ 2 * G / (J ^ 2 * ρ) := by gcongr
      _ = _ := by rw [he]; field_simp
  have hV2 : 16 * G / ℓ ^ 2 ≤ e ^ 2 * (16 * G / ρ ^ 2) := by
    calc 16 * G / ℓ ^ 2 ≤ 16 * G / (J ^ 2 * ρ) ^ 2 := by gcongr
      _ = _ := by rw [he]; field_simp
  have hV3 : e ^ 2 * (16 * G / ρ ^ 2) ≤ e * (16 * G / ρ ^ 2) := by
    gcongr; nlinarith
  have nq : ‖((J⁻¹ : ℝ) : ℂ) ^ 2 / (2 * ν) * ∑ j, cP j z ^ 2
      + newtonV g₁ β₁ g₂ β₂ (place l (J ^ 2) z)‖
      ≤ e * (3 * (Q + 2) ^ 2 / (2 * ν) + 2 * G / ρ) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_div, norm_pow, nJ, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg hν.le]
    have a1 : J⁻¹ ^ 2 / (2 * ν) * ‖∑ j, cP j z ^ 2‖ ≤ J⁻¹ ^ 2 / (2 * ν) * (3 * (Q + 2) ^ 2) := by
      gcongr
    have a2 : J⁻¹ ^ 2 / (2 * ν) * (3 * (Q + 2) ^ 2) = e * (3 * (Q + 2) ^ 2 / (2 * ν)) := by
      rw [he]; field_simp
    linarith [v1.trans hV1]
  have huL (i) : ‖uL z i‖ ≤ F := hu i
  have nlift (i) : ‖lift (gradX g₁ β₁ g₂ β₂ (place l (J ^ 2) z)) (uL z) i‖
      ≤ e * (3 * (16 * G / ρ ^ 2 * F)) := by
    refine (norm_lift_le (a := e * (16 * G / ρ ^ 2)) (by positivity)
      (fun i => (v2 i).trans (hV2.trans hV3)) huL i).trans (le_of_eq (by ring))
  -- the components
  have B2 (i) : ‖L (eu i)‖ ≤ e * (c * (l ^ 2 * (2 * F * (3 * (Q + 2) ^ 2 / (2 * ν) + 2 * G / ρ)
      + 4 * F ^ 2 * (2 * l ^ 2 * (3 * (16 * G / ρ ^ 2 * F)))))) := by
    rw [L1, norm_mul, nc, norm_mul, nl]
    have t1 : ‖2 * cu i z * (((J⁻¹ : ℝ) : ℂ) ^ 2 / (2 * ν) * ∑ j, cP j z ^ 2
        + newtonV g₁ β₁ g₂ β₂ (place l (J ^ 2) z))‖
        ≤ 2 * F * (e * (3 * (Q + 2) ^ 2 / (2 * ν) + 2 * G / ρ)) := by
      rw [norm_mul, norm_mul, Complex.norm_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu i) two_pos.le) nq (norm_nonneg _)
        (by positivity)
    have t2 : ‖(∑ i, cu i z ^ 2) * (2 * (l : ℂ) ^ 2
        * lift (gradX g₁ β₁ g₂ β₂ (place l (J ^ 2) z)) (uL z) i)‖
        ≤ 4 * F ^ 2 * (2 * l ^ 2 * (e * (3 * (16 * G / ρ ^ 2 * F)))) := by
      rw [norm_mul, norm_mul, norm_mul, nl, Complex.norm_two]
      exact mul_le_mul nN (mul_le_mul_of_nonneg_left (nlift i) (by positivity))
        (by positivity) (by positivity)
    have t3 := (norm_add_le _ _).trans (add_le_add t1 t2)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t3 (by positivity)) c0.le).trans
      (le_of_eq (by ring))
  have B3 (j) : ‖((J⁻¹ : ℝ) : ℂ) * L (eP j)‖ ≤ e * (c * (l ^ 2 * (4 * F ^ 2) * ((Q + 2) / ν))) := by
    rw [L4, norm_mul, norm_mul (8 * Real.pi * μ * l ^ 2 : ℂ), nc, norm_mul, norm_mul, norm_mul, nJ, nl,
      norm_div, norm_pow, nJ,
      Complex.norm_real, Real.norm_of_nonneg hν.le]
    have ee : J⁻¹ ^ 2 = e := by rw [he]; field_simp
    rw [ee]
    calc J⁻¹ * (c * (l ^ 2 * ‖∑ i, cu i z ^ 2‖ * (e / ν * ‖cP j z‖)))
        ≤ 1 * (c * (l ^ 2 * (4 * F ^ 2) * (e / ν * (Q + 2)))) := by
          gcongr; exact hP j
      _ = _ := by ring
  have B4 (j) : ‖((J⁻¹ : ℝ) : ℂ) * L (er j)‖
      ≤ e * (c * (l ^ 2 * (4 * F ^ 2) * (16 * G / ρ ^ 2))) := by
    have nJ2 : ‖((J ^ 2 : ℝ) : ℂ)‖ = J ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [L3, norm_mul, norm_mul (8 * Real.pi * μ * l ^ 2 : ℂ), nc, norm_mul, norm_mul, norm_mul, nJ, nl,
      nJ2]
    have ee : J⁻¹ * (J ^ 2 * (e ^ 2 * (16 * G / ρ ^ 2))) = J⁻¹ * (e * (16 * G / ρ ^ 2)) := by
      rw [he]; field_simp
    calc J⁻¹ * (c * (l ^ 2 * ‖∑ i, cu i z ^ 2‖
          * (J ^ 2 * ‖gradR g₁ β₁ g₂ β₂ (place l (J ^ 2) z) j‖)))
        ≤ J⁻¹ * (c * (l ^ 2 * (4 * F ^ 2) * (J ^ 2 * (e ^ 2 * (16 * G / ρ ^ 2))))) := by
          gcongr; exact (v3 j).trans hV2
      _ = c * (l ^ 2 * (4 * F ^ 2)) * (J⁻¹ * (J ^ 2 * (e ^ 2 * (16 * G / ρ ^ 2)))) := by ring
      _ = c * (l ^ 2 * (4 * F ^ 2)) * (J⁻¹ * (e * (16 * G / ρ ^ 2))) := by rw [ee]
      _ ≤ c * (l ^ 2 * (4 * F ^ 2)) * (1 * (e * (16 * G / ρ ^ 2))) := by gcongr
      _ = _ := by ring
  refine (norm_jay_le _ L (a₁ := 0) (fun i => by rw [L2, norm_zero]) B2 B3 B4).trans (le_of_eq ?_)
  simp only [bound, ← hG, ← hF, ← hc]
  rw [div_eq_mul_one_div _ (J ^ 2), ← he]
  ring

/-- The perturbation is holomorphic on the domain. -/
theorem contDiffOn_pert (hl : 0 < l) (b1 : |β₁| ≤ 1) (b2 : |β₂| ≤ 1) (hJ : 0 < J) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R)
    (far : J ^ 2 * (2 * δ) + 4 * (l * (R + 2)) ^ 2 ≤ J ^ 2 * ρ / 16) :
    ContDiffOn ℂ ∞ (pert l (J ^ 2) J⁻¹ μ ν k (newtonV g₁ β₁ g₂ β₂)) (region R ρ Q M δ).U := by
  intro z hz
  obtain ⟨-, -, ℓ, hℓ, hs⟩ := region_point hl hJ hρ hδ hδ1 hR far hz
  have ℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have pos (β : ℝ) (hβ : |β| ≤ 1) :
      0 < (side β (place l (J ^ 2) z) ⬝ᵥ side β (place l (J ^ 2) z)).re :=
    lt_of_lt_of_le (by positivity) (hs β hβ).1
  have h1 := contDiffAt_newtonV (g₁ := g₁) (g₂ := g₂) (pos β₁ b1) (pos β₂ b2)
  have h2 : ContDiff ℂ ∞ (place l (J ^ 2)) :=
    ((bilB.contDiff.comp (uL.contDiff.const_smul (l : ℂ))).clm_apply
      (uL.contDiff.const_smul (l : ℂ))).prodMk (rL.contDiff.const_smul _)
  have h3 : ContDiffAt ℂ ∞ (fun z => newtonV g₁ β₁ g₂ β₂ (place l (J ^ 2) z)) z :=
    ContDiffAt.comp (f := place l (J ^ 2)) z h1 h2.contDiffAt
  have h4 : ContDiff ℂ ∞ fun z : Phase => ∑ i, cu i z ^ 2 := by fun_prop
  have h5 : ContDiff ℂ ∞ fun z : Phase => ∑ i, cP i z ^ 2 := by fun_prop
  exact (contDiffAt_const.mul (((contDiffAt_const.mul h4.contDiffAt).mul
    ((contDiffAt_const.mul h5.contDiffAt).add h3)).sub contDiffAt_const)).contDiffWithinAt

end ThreeBody.KS

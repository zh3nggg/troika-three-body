import ThreeBody.FrameRemainder
import ThreeBody.CircleSecond
import Mathlib.Analysis.Complex.Liouville

/-!
# The perturbation in the new frame as an observable: size `1 / J³`, and its average
-/

open Set Matrix Metric

open scoped ContDiff

namespace ThreeBody.KS

open FastPhase

/-- Cauchy's estimate for directional derivatives. -/
lemma cauchy {f : Phase → ℂ} {z e : Phase} {r C : ℝ} (hr : 0 < r) (he : ‖e‖ = 1)
    (hd : ∀ w, ‖w - z‖ ≤ r → DifferentiableAt ℂ f w) (hC : ∀ w, ‖w - z‖ ≤ r → ‖f w‖ ≤ C) :
    ‖fderiv ℂ f z e‖ ≤ C / r := by
  have n (t : ℂ) : ‖z + t • e - z‖ = ‖t‖ := by rw [add_sub_cancel_left, norm_smul, he, mul_one]
  have d (t : ℂ) : HasDerivAt (fun t : ℂ => z + t • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add z
  have h1 : DiffContOnCl ℂ (fun t : ℂ => f (z + t • e)) (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl fun t ht => ?_
    rw [closure_ball _ hr.ne', mem_closedBall_zero_iff] at ht
    exact ((hd _ (by rwa [n])).hasFDerivAt.comp_hasDerivAt t (d t)).differentiableAt
      |>.differentiableWithinAt
  have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr h1 (C := C) fun t ht =>
    hC _ (by rw [n]; exact (mem_sphere_zero_iff_norm.mp ht).le)
  have h3 : HasDerivAt (fun t : ℂ => f (z + t • e)) (fderiv ℂ f (z + (0 : ℂ) • e) e) 0 :=
    (hd (z + (0 : ℂ) • e) (by rw [n]; simpa using hr.le)).hasFDerivAt.comp_hasDerivAt 0 (d 0)
  rw [zero_smul, add_zero] at h3
  rwa [h3.deriv] at h2

namespace Data

variable {d : Data} {R ρ Q δ Λ M : ℝ} (B : d.Big R ρ Q δ Λ)

/-- `S₀` depends only on the slow variables. -/
lemma dS₀_fast {z e : Phase} (h1 : ∀ j, cP j e = 0) (h2 : ∀ j, cr j e = 0)
    (hd : DifferentiableAt ℂ d.S₀ z) : fderiv ℂ d.S₀ z e = 0 := by
  have dl : HasDerivAt (fun t : ℂ => z + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add z
  have h3 : HasDerivAt (fun t : ℂ => d.S₀ (z + t • e)) (fderiv ℂ d.S₀ z e) 0 := by
    have h4 := HasFDerivAt.comp_hasDerivAt (0 : ℂ) (l := d.S₀) (f := fun t : ℂ => z + t • e)
      (l' := fderiv ℂ d.S₀ z) (by simpa using hd.hasFDerivAt) dl
    exact h4
  have h5 : (fun t : ℂ => d.S₀ (z + t • e)) = fun _ => d.S₀ z := by
    funext t; simp [S₀, h1, h2]
  rw [h5] at h3
  exact h3.unique (hasDerivAt_const _ _)

lemma S₀_turn (z : Phase) (s : ℝ) : d.S₀ (turn s z) = d.S₀ z := by
  have h1 (j) : cP j (turn s z) = cP j z := by rw [cP_apply, turn_snd, cP_apply]
  have h2 (j) : cr j (turn s z) = cr j z := by rw [cr_apply, turn_snd, cr_apply]
  simp only [S₀, h1, h2]

include B

lemma Big.near_region {z w : Phase} (hz : z ∈ (region R ρ Q M δ).U) (hw : ‖w - z‖ ≤ δ) :
    ∃ w₀ ℓ, Loc Λ w w₀ ℓ := by
  obtain ⟨z₀, h0, h⟩ := hz
  refine B.loc h0 ?_
  have := norm_add_le (w - z) (z - z₀)
  rw [sub_add_sub_cancel] at this
  linarith

lemma Big.smooth_region : ContDiffOn ℂ ∞ d.X (region R ρ Q M δ).U := fun z hz => by
  obtain ⟨w₀, ℓ, L⟩ := B.near_region hz (w := z) (by rw [sub_self, norm_zero]; exact B.δ0.le)
  exact (B.smooth_X L).contDiffWithinAt

/-- **The Hamiltonian vector field of the perturbation has size `O(1 / J³)`.** -/
theorem Big.field_le {z : Phase} (hz : z ∈ (region R ρ Q M δ).U) :
    ‖jay d.σ (fderiv ℂ d.X z)‖ ≤ Λ ^ 38 / d.J ^ 3 := by
  have h0 := B.Λ0
  have hJ := d.hJ
  have δ0 := B.δ0
  have at' (w : Phase) (hw : ‖w - z‖ ≤ δ) : ∃ w₀ ℓ, Loc Λ w w₀ ℓ := B.near_region hz hw
  set f : Phase → ℂ := fun w => d.X w + d.ck - d.ck * d.S₀ w / 2 with hf
  have dX (w : Phase) (hw : ‖w - z‖ ≤ δ) : DifferentiableAt ℂ d.X w := by
    obtain ⟨w₀, ℓ, L⟩ := at' w hw; exact (B.smooth_X L).differentiableAt (by simp)
  have dS (w : Phase) (hw : ‖w - z‖ ≤ δ) : DifferentiableAt ℂ d.S₀ w := by
    obtain ⟨w₀, ℓ, L⟩ := at' w hw; exact (B.smooth_S₀ L).differentiableAt (by simp)
  have zz : ‖z - z‖ ≤ δ := by rw [sub_self, norm_zero]; exact δ0.le
  have df (w : Phase) (hw : ‖w - z‖ ≤ δ) : DifferentiableAt ℂ f w :=
    ((dX w hw).add_const _).sub (by
      simpa only [div_eq_mul_inv] using ((dS w hw).const_mul (d.ck : ℂ)).mul_const (2 : ℂ)⁻¹)
  have cf (e : Phase) (he : ‖e‖ = 1) : ‖fderiv ℂ f z e‖ ≤ Λ ^ 33 / d.J ^ 4 := by
    refine (cauchy (C := Λ ^ 32 / d.J ^ 4) δ0 he df fun w hw => ?_).trans ?_
    · obtain ⟨w₀, ℓ, L⟩ := at' w hw; exact B.rest_le L
    · calc Λ ^ 32 / d.J ^ 4 / δ = Λ ^ 32 / d.J ^ 4 * (1 / δ) := by ring
        _ ≤ Λ ^ 32 / d.J ^ 4 * Λ := by gcongr; exact B.δ_le
        _ = _ := by ring
  have cS (e : Phase) (he : ‖e‖ = 1) : ‖fderiv ℂ d.S₀ z e‖ ≤ Λ ^ 10 / d.J ^ 2 := by
    refine (cauchy (C := Λ ^ 9 / d.J ^ 2) δ0 he dS fun w hw => ?_).trans ?_
    · obtain ⟨w₀, ℓ, L⟩ := at' w hw; exact B.S₀_le L
    · calc Λ ^ 9 / d.J ^ 2 / δ = Λ ^ 9 / d.J ^ 2 * (1 / δ) := by ring
        _ ≤ Λ ^ 9 / d.J ^ 2 * Λ := by gcongr; exact B.δ_le
        _ = _ := by ring
  have e1 : d.X = fun w => f w + ((d.ck : ℂ) / 2 * d.S₀ w - d.ck) := by
    funext w; simp only [hf]; ring
  have D (e : Phase) : fderiv ℂ d.X z e = fderiv ℂ f z e + (d.ck : ℂ) / 2 * fderiv ℂ d.S₀ z e := by
    have h := (df z zz).hasFDerivAt.add (((dS z zz).hasFDerivAt.const_mul ((d.ck : ℂ) / 2)).sub_const
      (d.ck : ℂ))
    have h' : HasFDerivAt d.X (fderiv ℂ f z + ((d.ck : ℂ) / 2) • fderiv ℂ d.S₀ z) z :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => congrFun e1 w)
    rw [h'.fderiv]; rfl
  have nck : ‖(d.ck : ℂ) / 2‖ ≤ Λ := by
    rw [norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
    linarith [B.ck_le, abs_nonneg d.ck]
  have fast (e : Phase) (he : ‖e‖ = 1) (a : ∀ j, cP j e = 0) (b : ∀ j, cr j e = 0) :
      ‖fderiv ℂ d.X z e‖ ≤ Λ ^ 33 / d.J ^ 3 := by
    rw [D, dS₀_fast a b (dS z zz), mul_zero, add_zero]
    have := B.absorb (c := 1) (by norm_num) 0 33 33 4 3 (by norm_num) (by norm_num) (by norm_num)
    linarith [cf e he]
  have slow (e : Phase) (he : ‖e‖ = 1) : ‖d.σ * fderiv ℂ d.X z e‖ ≤ Λ ^ 34 / d.J ^ 3 := by
    rw [D, norm_mul, B.norm_σ]
    have h1 := norm_add_le (fderiv ℂ f z e) ((d.ck : ℂ) / 2 * fderiv ℂ d.S₀ z e)
    rw [norm_mul] at h1
    have h2 := mul_le_mul nck (cS e he) (norm_nonneg _) h0.le
    have h3 := B.absorb (c := 1) (by norm_num) 0 33 33 4 2 (by norm_num) (by norm_num) (by norm_num)
    have h4 := B.absorb (c := 1) (by norm_num) 0 11 33 2 2 (by norm_num) (by norm_num) le_rfl
    have h5 := B.absorb (c := 2) (by norm_num) 1 33 34 2 2 (by norm_num) (by norm_num) le_rfl
    have h6 : Λ * (Λ ^ 10 / d.J ^ 2) = Λ ^ 11 / d.J ^ 2 := by ring
    calc _ ≤ 1 / d.J * (Λ ^ 34 / d.J ^ 2) := by
          gcongr; linarith [cf e he]
      _ = _ := by field_simp
  refine (norm_jay_le _ _ (fun i => fast _ (norm_eU i) (by simp) (by simp))
    (fun i => fast _ (norm_eu i) (by simp) (by simp)) (fun j => slow _ (norm_eP j))
    (fun j => slow _ (norm_er j))).trans ?_
  have h1 := B.absorb (c := 8) (by norm_num) 3 33 36 3 3 (by norm_num) (by norm_num) le_rfl
  have h2 := B.absorb (c := 6) (by norm_num) 3 34 37 3 3 (by norm_num) (by norm_num) le_rfl
  have h3 := B.absorb (c := 1) (by norm_num) 0 36 37 3 3 (by norm_num) (by norm_num) le_rfl
  have h4 := B.absorb (c := 2) (by norm_num) 1 37 38 3 3 (by norm_num) (by norm_num) le_rfl
  linarith

open scoped Classical in
/-- The perturbation as an observable. -/
noncomputable def Big.obs (M : ℝ) : Obs (region R ρ Q M δ) (poisson d.σ) :=
  ⟨fun z => if z ∈ (region R ρ Q M δ).U then d.X z else 0,
    B.smooth_region.congr fun _ hz => ite_eq_left hz, fun _ hz => ite_eq_right hz,
    fun z => congrArg (fun z => if z ∈ (region R ρ Q M δ).U then d.X z else 0) (add_zero z)⟩

lemma Big.obs_apply {z : Phase} (hz : z ∈ (region R ρ Q M δ).U) : (B.obs M).1 z = d.X z := by
  classical exact ite_eq_left hz

lemma Big.d_obs {z : Phase} (hz : z ∈ (region R ρ Q M δ).U) :
    fderiv ℂ (B.obs M).1 z = fderiv ℂ d.X z :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
    ((region R ρ Q M δ).isOpen.mem_nhds hz) fun _ hy => B.obs_apply hy)

attribute [local irreducible] old S S₀ X G

set_option maxHeartbeats 1000000 in
/-- **The average of the perturbation**: a function of the slow variables up to order `1 / J⁴`. -/
theorem Big.mean_le {z : Phase} (hz : z ∈ core R ρ Q M) :
    ‖((region_symmetry d.σ R ρ Q M δ).mean (B.obs M)).1 z - (d.ck * d.S₀ z / 2 - d.ck)‖
      ≤ Λ ^ 32 / d.J ^ 4 := by
  have sub : ∀ y ∈ core R ρ Q M, y ∈ (region R ρ Q M δ).U := fun y hy =>
    ⟨y, hy, by rw [sub_self, norm_zero]; linarith [B.δ0]⟩
  have inv (s : ℝ) : d.S₀ (turn s z) = d.S₀ z := S₀_turn z s
  have cf : Continuous fun s => (B.obs M).1 (turn s z) :=
    (B.obs M).2.1.continuousOn.comp_continuous (circle.cont.clm_apply continuous_const)
      fun s => sub _ (turn_core hz s)
  have e1 : ((region_symmetry d.σ R ρ Q M δ).mean (B.obs M)).1 z
      = ∫ s in (0 : ℝ)..1, (B.obs M).1 (turn s z) := by
    change ∫ s in (0 : ℝ)..1, (1 : ℂ) • (B.obs M).1 (turn s z) = _
    simp only [one_smul]
  have e2 := intervalIntegral.integral_sub (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (cf.intervalIntegrable 0 1)
    (continuous_const (y := (d.ck * d.S₀ z / 2 - d.ck : ℂ)) |>.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const, sub_zero, one_smul, ← e1] at e2
  have e3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s => (B.obs M).1 (turn s z) - (d.ck * d.S₀ z / 2 - d.ck : ℂ))
    (C := Λ ^ 32 / d.J ^ 4) fun s _ => by
      have hs := turn_core hz s
      obtain ⟨w₀, ℓ, L⟩ := B.loc hs (z := turn s z)
        (by rw [sub_self, norm_zero]; linarith [B.δ0])
      have := B.rest_le L
      rw [inv] at this
      rw [B.obs_apply (sub _ hs)]
      refine le_trans (le_of_eq ?_) this
      congr 1; ring
  rw [e2, sub_zero, abs_one, mul_one] at e3
  exact e3

end Data

end ThreeBody.KS

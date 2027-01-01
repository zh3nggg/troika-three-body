import ThreeBody.CircleAction
import ThreeBody.AdiabaticSecond

/-!
# One fast oscillation: the averaged perturbation is conserved to second order
-/

open Set Metric

open scoped ContDiff

namespace ThreeBody.FastPhase

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Dom E} {Ψ : Poisson E}

open Obs CircleSymmetry

/-- Size of the values on `K s`. -/
noncomputable def vsup (K : ℝ → Set E) (s : ℝ) (f : Obs D Ψ) : ℝ := ⨆ x : K s, ‖f.1 x‖

lemma le_vsup {K : ℝ → Set E} {δ : ℝ} (hK : Exhaustion D K δ) (he : D.e = 0) {s : ℝ} (f : Obs D Ψ)
    {x : E} (hx : x ∈ K s) : ‖f.1 x‖ ≤ vsup K s f := by
  obtain ⟨k, hkU, hk, hcov⟩ := hK.compact s
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn (f.2.1.continuousOn.mono hkU)
  refine le_ciSup (f := fun x : K s => ‖f.1 x‖) ⟨M, ?_⟩ ⟨x, hx⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨n, hn⟩ := hcov y.1 y.2
  rw [he, smul_zero, add_zero] at hn
  exact hM _ hn

lemma vsup_le {K : ℝ → Set E} {s M : ℝ} {f : Obs D Ψ} (hM : 0 ≤ M) (h : ∀ x ∈ K s, ‖f.1 x‖ ≤ M) :
    vsup K s f ≤ M := Real.iSup_le (fun x => h x.1 x.2) hM

lemma vsup_nonneg (K : ℝ → Set E) (s : ℝ) (f : Obs D Ψ) : 0 ≤ vsup K s f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma isValue_vsup {K : ℝ → Set E} {δ κ : ℝ} (hK : Exhaustion D K δ) (he : D.e = 0) (hκ : 0 ≤ κ)
    (nondeg : ∀ p q, ‖p (Ψ.𝕁 q)‖ ≤ κ * (‖Ψ.𝕁 p‖ * ‖Ψ.𝕁 q‖)) (s : ℝ) :
    IsValue (hsup (D := D) (Ψ := Ψ) K s) κ (vsup K s) where
  nonneg := vsup_nonneg K s
  add f g := vsup_le (add_nonneg (vsup_nonneg _ _ _) (vsup_nonneg _ _ _)) fun x hx =>
    (norm_add_le _ _).trans (add_le_add (le_vsup hK he f hx) (le_vsup hK he g hx))
  smul c f := by
    have h : ∀ x : K s, ‖(c • f : Obs D Ψ).1 x‖ = |c| * ‖f.1 x‖ := fun x => by
      change ‖c • f.1 x‖ = _; rw [norm_smul, Real.norm_eq_abs]
    simp only [vsup, h]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
  bracket f g := by
    have n1 := hsup_nonneg K s f
    have n2 := hsup_nonneg K s g
    refine vsup_le (by positivity) fun x hx => ?_
    rw [br_apply _ _ (hK.subset _ hx)]
    exact (nondeg _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (le_hsup hK f hx) (le_hsup hK g hx) (norm_nonneg _) n1) hκ)
  const := hκ

/-- **The average of the perturbation is an adiabatic invariant.**  As long as the motion stays in
`K (1/2)`, the average of `X` along the fast rotation changes by at most
`60 κ ε² + 40 κ ε² 2 ^ (-δ / (256 ε)) t`. -/
theorem mean_stable [CompleteSpace E] {K : ℝ → Set E} {c : Circle E} {a : E → ℂ}
    (S : CircleSymmetry D Ψ K c a) {δ ε κ T : ℝ} (hK : Exhaustion D K δ) (hκ : 0 ≤ κ)
    (nondeg : ∀ p q, ‖p (Ψ.𝕁 q)‖ ≤ κ * (‖Ψ.𝕁 p‖ * ‖Ψ.𝕁 q‖)) (X : Obs D Ψ)
    (hX : ∀ x ∈ K 1, ‖Ψ.𝕁 (fderiv ℂ X.1 x)‖ ≤ ε) (hε : 0 < ε) (small : 512 * ε ≤ δ)
    {γ : ℝ → E} (inK : ∀ t ∈ Icc 0 T, γ t ∈ K (1 / 2))
    (motion : ∀ t ∈ Icc 0 T, HasDerivAt γ (Ψ.𝕁 (fderiv ℂ a (γ t) + fderiv ℂ X.1 (γ t))) t) :
    ∀ t ∈ Icc 0 T, |((S.mean X).1 (γ t)).re - ((S.mean X).1 (γ 0)).re|
      ≤ 60 * κ * ε ^ 2 + 40 * κ * ε ^ 2 * 2 ^ (-(δ / (256 * ε))) * t := by
  have hδ := hK.pos
  have e3 : 1 / (64 * (4 / δ) * 1 * ε) = δ / (256 * ε) := by field_simp; norm_num
  have hsmall : 128 * (4 / δ) * 1 * ε ≤ 1 := by
    have : 128 * (4 / δ) * 1 * ε = 512 * ε / δ := by ring
    rw [this, div_le_one hδ]; exact small
  obtain ⟨I', hI⟩ := exists_second_order_invariant (N := hsup K) (I := S.act) (X := X)
    (P := S.mean) (G := S.prim) (Obs.scale (Ψ := Ψ) hK) S.act_br_prim S.act_br_mean
    (S.hsup_mean_le hK) (S.hsup_prim_le hK) (hsup_le hε.le hX) one_pos hε hsmall
  have avg (f : Obs D Ψ) : vsup K (1 / 2) (S.mean f) ≤ vsup K (1 / 2) f := by
    refine vsup_le (vsup_nonneg _ _ _) fun x hx => ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ => scalar ℂ (fun _ => 1) s (f.1 (c.Φ s x))) (C := vsup K (1 / 2) f)
      fun s _ => by
        change ‖(1 : ℂ) • f.1 (c.Φ s x)‖ ≤ _
        rw [one_smul]; exact le_vsup hK S.e_zero f (S.invK _ x hx s)
    rw [sub_zero, abs_one, mul_one] at this
    exact this
  obtain ⟨k1, k2⟩ := hI κ _ (isValue_vsup hK S.e_zero hκ nondeg (1 / 2)) avg
  rw [e3, mul_one] at *
  have inU (t) (ht : t ∈ Icc 0 T) : γ t ∈ D.U := hK.subset _ (inK t ht)
  have val (f : Obs D Ψ) {t} (ht : t ∈ Icc 0 T) : |ev (γ t) f| ≤ vsup K (1 / 2) f :=
    (Complex.abs_re_le_norm _).trans (le_vsup hK S.e_zero f (inK t ht))
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have sub (s) (hs : s ∈ Icc 0 t) : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have drift (f : Obs D Ψ) {C : ℝ} (hC : ∀ s ∈ Icc 0 T, |ev (γ s) ⁅f, S.act + X⁆| ≤ C) :
      |ev (γ t) f - ev (γ 0) f| ≤ C * t := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => ev (γ t) f)
      (f' := fun t => ev (γ t) ⁅f, S.act + X⁆) (C := C) (a := 0) (b := t)
      (fun s hs => (S.hasDerivAt_ev X f (inU s (sub s hs)) (motion s (sub s hs))).hasDerivWithinAt)
      (fun s hs => hC s (sub s ⟨hs.1, hs.2.le⟩)) t ⟨ht.1, le_rfl⟩
    simpa using this
  have d1 := drift I' fun s hs => (val _ hs).trans k2
  have d2 := drift (S.act + X) (C := 0) fun s _ => by rw [lie_self, map_zero, abs_zero]
  have n1 := (val (I' - (S.act + X - S.mean X)) ht).trans k1
  have n2 := (val (I' - (S.act + X - S.mean X)) h0).trans k1
  simp only [map_sub] at n1 n2
  rw [zero_mul] at d2
  change |ev (γ t) (S.mean X) - ev (γ 0) (S.mean X)| ≤ _
  have a1 := abs_le.mp d1
  have a2 := abs_le.mp d2
  have a3 := abs_le.mp n1
  have a4 := abs_le.mp n2
  rw [abs_le]; constructor <;> linarith

end ThreeBody.FastPhase

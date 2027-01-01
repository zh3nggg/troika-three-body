import ThreeBody.Poisson
import ThreeBody.CircleAverage

/-!
# One fast oscillation: stability of the action, including the equilibrium of the fast motion

`H = a + X`, where the Hamiltonian flow of `a` is (up to direction of time) a linear circle action,
for instance `a` is the energy of harmonic oscillators with equal frequencies, as in the
regularisation of the Kepler problem by Kustaanheimo and Stiefel.  No angle variable is used, and the
action need not be free.  Only the vector field of `X` has to be small, not its values, and no
constant depends on the size of the domain.
-/

open Set Metric

open scoped ContDiff

namespace ThreeBody.FastPhase

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Dom E} {Ψ : Poisson E}

/-- The circle action `c` is the Hamiltonian flow of `a` (with time reversed), preserves the domains,
and does not increase the norm of Hamiltonian vectors (as for a symplectic isometry). -/
structure CircleSymmetry (D : Dom E) (Ψ : Poisson E) (K : ℝ → Set E) (c : Circle E) (a : E → ℂ) :
    Prop where
  e_zero : D.e = 0
  invU : ∀ x s, c.Φ s x ∈ D.U ↔ x ∈ D.U
  invK : ∀ r, ∀ x ∈ K r, ∀ s, c.Φ s x ∈ K r
  ham_le : ∀ b s, ‖Ψ.𝕁 (b.comp (c.Φ s))‖ ≤ ‖Ψ.𝕁 b‖
  smooth : ContDiff ℂ ∞ a
  generates : ∀ x, Ψ.𝕁 (fderiv ℂ a x) = -c.A x

namespace CircleSymmetry

open Obs

variable {K : ℝ → Set E} {c : Circle E} {a : E → ℂ} (S : CircleSymmetry D Ψ K c a)

/-- The action restricted to `U`. -/
noncomputable def act : Obs D Ψ := by
  classical
  exact ⟨fun x => if x ∈ D.U then a x else 0,
    S.smooth.contDiffOn.congr fun x hx => ite_eq_left hx, fun x hx => ite_eq_right hx,
    fun x => by rw [S.e_zero, add_zero]⟩

lemma act_apply {x : E} (hx : x ∈ D.U) : S.act.1 x = a x := by simp [act, hx]

lemma d_act {x : E} (hx : x ∈ D.U) : fderiv ℂ S.act.1 x = fderiv ℂ a x :=
  Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (D.isOpen.mem_nhds hx) fun _ hy => S.act_apply hy)

lemma act_br (f : Obs D Ψ) {x : E} (hx : x ∈ D.U) :
    (⁅S.act, f⁆ : Obs D Ψ).1 x = fderiv ℂ f.1 x (c.A x) := by
  rw [br_apply _ _ hx, S.d_act hx, ham, Ψ.skew, S.generates, map_neg, neg_neg]

include S in
lemma inv : ∀ x ∈ D.U, ∀ s, c.Φ s x ∈ D.U := fun x hx s => (S.invU x s).mpr hx

/-- Weighted average along the circle action. -/
noncomputable def avg (w : ℝ → ℂ) (hw : Continuous w) (f : Obs D Ψ) : Obs D Ψ :=
  ⟨CJ c (scalar ℂ w) f.1, contDiffOn_CJ D.isOpen S.inv f.2.1 hw, fun x hx => by
    have h (s : ℝ) : f.1 (c.Φ s x) = 0 := f.2.2.1 _ fun h => hx ((S.invU x s).mp h)
    simp only [CJ, h, map_zero, intervalIntegral.integral_zero],
    fun x => by rw [S.e_zero, add_zero]⟩

noncomputable def mean (f : Obs D Ψ) : Obs D Ψ := S.avg (fun _ => 1) continuous_const f

noncomputable def prim (f : Obs D Ψ) : Obs D Ψ :=
  S.avg (fun s => (s : ℂ)) Complex.continuous_ofReal f

lemma act_br_prim (f : Obs D Ψ) : ⁅S.act, S.prim f⁆ = f - S.mean f :=
  ext' fun _ hx => (S.act_br (S.prim f) hx).trans
    (fderiv_circle_primitive D.isOpen S.inv f.2.1 hx)

lemma act_br_mean (f : Obs D Ψ) : ⁅S.act, S.mean f⁆ = 0 :=
  ext' fun _ hx => (S.act_br (S.mean f) hx).trans (fderiv_circle_mean D.isOpen S.inv f.2.1 hx)

lemma hsup_avg_le [CompleteSpace E] {δ : ℝ} (hK : Exhaustion D K δ) {w : ℝ → ℂ}
    (hw : Continuous w) (hw1 : ∀ s ∈ Ioc (0 : ℝ) 1, ‖w s‖ ≤ 1) (r : ℝ) (f : Obs D Ψ) :
    hsup K r (S.avg w hw f) ≤ hsup K r f := by
  have h0 := hsup_nonneg K r f
  refine hsup_le h0 fun x hx => ?_
  have hxU := hK.subset r hx
  have h : Continuous fun s => c.Φ s x := c.cont.clm_apply continuous_const
  have hc : Continuous fun s : ℝ => fderiv ℂ f.1 (c.Φ s x) :=
    (smooth_d f).continuousOn.comp_continuous h fun s => S.inv x hxU s
  have hi : IntervalIntegrable (fun s => dW c (scalar ℂ w) s (fderiv ℂ f.1 (c.Φ s x)))
      MeasureTheory.volume 0 1 :=
    ((dW_cont c (scalar_cont hw)).clm_apply hc).intervalIntegrable _ _
  have e1 : ham (S.avg w hw f) x
      = ∫ s in (0 : ℝ)..1, Ψ.𝕁 (dW c (scalar ℂ w) s (fderiv ℂ f.1 (c.Φ s x))) := by
    have h1 : fderiv ℂ (S.avg w hw f).1 x = CJ c (dW c (scalar ℂ w)) (fderiv ℂ f.1) x :=
      (hasFDerivAt_CJ D.isOpen S.inv (scalar_cont hw) f.2.1 hxU).fderiv
    rw [ham, h1, CJ, ← ContinuousLinearMap.intervalIntegral_comp_comm Ψ.𝕁 hi]
  rw [e1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => Ψ.𝕁 (dW c (scalar ℂ w) s (fderiv ℂ f.1 (c.Φ s x)))) (C := hsup K r f)
    fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      have e2 : dW c (scalar ℂ w) s (fderiv ℂ f.1 (c.Φ s x))
          = w s • (fderiv ℂ f.1 (c.Φ s x)).comp (c.Φ s) := rfl
      rw [e2, map_smul, norm_smul]
      calc ‖w s‖ * ‖Ψ.𝕁 ((fderiv ℂ f.1 (c.Φ s x)).comp (c.Φ s))‖ ≤ 1 * hsup K r f :=
            mul_le_mul (hw1 s hs) ((S.ham_le _ _).trans (le_hsup hK f (S.invK r x hx s)))
              (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  simpa using this

lemma hsup_mean_le [CompleteSpace E] {δ : ℝ} (hK : Exhaustion D K δ) (r : ℝ) (f : Obs D Ψ) :
    hsup K r (S.mean f) ≤ hsup K r f :=
  S.hsup_avg_le hK continuous_const (fun _ _ => by rw [norm_one]) r f

lemma hsup_prim_le [CompleteSpace E] {δ : ℝ} (hK : Exhaustion D K δ) (r : ℝ) (f : Obs D Ψ) :
    hsup K r (S.prim f) ≤ 1 * hsup K r f := by
  rw [one_mul]
  exact S.hsup_avg_le hK Complex.continuous_ofReal (fun s hs => by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2) r f

/-- Real part of the value at a point. -/
noncomputable def ev (z : E) : Obs D Ψ →ₗ[ℝ] ℝ where
  toFun f := (f.1 z).re
  map_add' f g := Complex.add_re _ _
  map_smul' r f := by
    change (r • f.1 z).re = r • (f.1 z).re
    simp

lemma ev_br_le {δ κ : ℝ} (hK : Exhaustion D K δ) (hκ : 0 ≤ κ)
    (nondeg : ∀ p q, ‖p (Ψ.𝕁 q)‖ ≤ κ * (‖Ψ.𝕁 p‖ * ‖Ψ.𝕁 q‖)) {s : ℝ} {z : E} (hz : z ∈ K s)
    (f g : Obs D Ψ) : |ev z ⁅f, g⁆| ≤ κ * (hsup K s f * hsup K s g) := by
  have h1 : |ev z ⁅f, g⁆| ≤ ‖(⁅f, g⁆ : Obs D Ψ).1 z‖ := Complex.abs_re_le_norm _
  refine h1.trans ?_
  rw [br_apply _ _ (hK.subset _ hz)]
  refine (nondeg _ _).trans (mul_le_mul_of_nonneg_left ?_ hκ)
  exact mul_le_mul (le_hsup hK f hz) (le_hsup hK g hz) (norm_nonneg _) (hsup_nonneg _ _ _)

lemma hasDerivAt_ev (X f : Obs D Ψ) {γ : ℝ → E} {t : ℝ} (hU : γ t ∈ D.U)
    (motion : HasDerivAt γ (Ψ.𝕁 (fderiv ℂ a (γ t) + fderiv ℂ X.1 (γ t))) t) :
    HasDerivAt (fun t => ev (γ t) f) (ev (γ t) ⁅f, S.act + X⁆) t := by
  have h1 := ((diffAt f hU).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t motion
  have h2 : (⁅f, S.act + X⁆ : Obs D Ψ).1 (γ t)
      = fderiv ℂ f.1 (γ t) (Ψ.𝕁 (fderiv ℂ a (γ t) + fderiv ℂ X.1 (γ t))) := by
    rw [br_apply _ _ hU, ham, d_add _ _ hU, S.d_act hU]
  have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  change HasDerivAt (fun t => (f.1 (γ t)).re) ((⁅f, S.act + X⁆ : Obs D Ψ).1 (γ t)).re t
  rw [h2]; exact h3

lemma ev_act {z : E} (hz : z ∈ D.U) : ev z S.act = (a z).re := congrArg Complex.re (S.act_apply hz)

end CircleSymmetry

open Obs CircleSymmetry

/-- **Stability of the action of a fast oscillation for exponentially long times.**  The motion `γ`
solves Hamilton's equations for `H = a + X`; the vector field of `X` has size `ε` on `K 1`, with
`512 ε ≤ δ`; the vector field of `a` has size `η` on `K (1/2)`.  If `γ t ∈ K (1/2)` whenever the
action has changed by less than `d`, the motion stays in `K (1/2)` and the action changes by at most
`4 κ (η + 5 ε) ε + 40 κ ε² 2 ^ (-δ / (256 ε)) t`, as long as this is less than `d`. -/
theorem oscillator_action_stable [CompleteSpace E] {K : ℝ → Set E} {c : Circle E} {a : E → ℂ}
    (S : CircleSymmetry D Ψ K c a) {δ ε κ η d T : ℝ} (hK : Exhaustion D K δ) (hκ : 0 ≤ κ)
    (nondeg : ∀ p q, ‖p (Ψ.𝕁 q)‖ ≤ κ * (‖Ψ.𝕁 p‖ * ‖Ψ.𝕁 q‖)) (hη : 0 ≤ η)
    (hA : ∀ x ∈ K (1 / 2), ‖c.A x‖ ≤ η) (X : Obs D Ψ)
    (hX : ∀ x ∈ K 1, ‖Ψ.𝕁 (fderiv ℂ X.1 x)‖ ≤ ε) (hε : 0 < ε) (small : 512 * ε ≤ δ)
    {γ : ℝ → E} (inU : ∀ t ∈ Icc 0 T, γ t ∈ D.U)
    (motion : ∀ t ∈ Icc 0 T, HasDerivAt γ (Ψ.𝕁 (fderiv ℂ a (γ t) + fderiv ℂ X.1 (γ t))) t)
    (hd : 0 < d) (control : ∀ t ∈ Icc 0 T, |(a (γ t)).re - (a (γ 0)).re| < d → γ t ∈ K (1 / 2))
    (time : 4 * κ * (η + 5 * ε) * ε + 40 * κ * ε ^ 2 * 2 ^ (-(δ / (256 * ε))) * T < d) :
    ∀ t ∈ Icc 0 T, γ t ∈ K (1 / 2) ∧ |(a (γ t)).re - (a (γ 0)).re|
      ≤ 4 * κ * (η + 5 * ε) * ε + 40 * κ * ε ^ 2 * 2 ^ (-(δ / (256 * ε))) * t := by
  have hδ := hK.pos
  have hI : hsup K (1 / 2) S.act ≤ η := hsup_le hη fun x hx => by
    rw [ham, S.d_act (hK.subset _ hx), S.generates, norm_neg]; exact hA x hx
  have e3 : 1 / (64 * (4 / δ) * 1 * ε) = δ / (256 * ε) := by field_simp; norm_num
  have hle : 4 * κ * 1 * (hsup K (1 / 2) S.act + 5 * ε) * ε ≤ 4 * κ * (η + 5 * ε) * ε := by
    rw [mul_one]; gcongr
  have hsmall : 128 * (4 / δ) * 1 * ε ≤ 1 := by
    have : 128 * (4 / δ) * 1 * ε = 512 * ε / δ := by ring
    rw [this, div_le_one hδ]; exact small
  have key := action_stable (N := hsup K) (I := S.act) (X := X) (P := S.mean) (G := S.prim)
    (Obs.scale (Ψ := Ψ) hK) S.act_br_prim S.act_br_mean (S.hsup_mean_le hK)
    (S.hsup_prim_le hK) (hsup_le hε.le hX) one_pos hε hsmall (ev := ev) (Z := K (1 / 2)) hκ
    (fun z hz => ev_br_le hK hκ nondeg hz) (γ := γ) (T := T) (d := d)
    (fun f t ht => S.hasDerivAt_ev X f (inU t ht) (motion t ht)) hd
    (fun t ht h => control t ht (by
      rwa [S.ev_act (inU t ht), S.ev_act (inU 0 ⟨le_rfl, ht.1.trans ht.2⟩)] at h))
    (by rw [e3]; linarith)
  intro t ht
  obtain ⟨k1, k2⟩ := key t ht
  rw [S.ev_act (inU t ht), S.ev_act (inU 0 ⟨le_rfl, ht.1.trans ht.2⟩), e3] at k2
  exact ⟨k1, by linarith⟩

end ThreeBody.FastPhase

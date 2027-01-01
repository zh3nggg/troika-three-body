import ThreeBody.AdiabaticInvariant
import ThreeBody.PeriodicFields
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# One fast phase: a theorem for holomorphic Hamiltonian systems

`E` is a complex Banach space with a constant Poisson structure `𝕁 : E* → E` (skew-symmetric).  The
Hamiltonian vector field of `f` is `𝕁 (df)` and `{f, g} = df (𝕁 dg)`.  The observables are the
holomorphic functions on `U` with a real period `e`.

`hamiltonian_action_stable`: let `H = a + X` where `a` is a linear function whose flow is the
translation along `-e`, and let the vector field of `X` have size `ε` (the values of `X` need not be
small).  If the region is controlled by the action `a`, then along every motion `a` is almost constant
for times of order `2 ^ (δ / (256 ε))`.
-/

open Set Metric

open scoped ContDiff

namespace ThreeBody.FastPhase

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A constant Poisson structure. -/
structure Poisson (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  𝕁 : (E →L[ℂ] ℂ) →L[ℂ] E
  skew : ∀ a b : E →L[ℂ] ℂ, a (𝕁 b) = -b (𝕁 a)

/-- Observables: functions of period `e`, holomorphic on `U`, extended by zero.  (The Poisson
structure is a parameter because the bracket depends on it.) -/
def Obs (D : Dom E) (_ : Poisson E) : Submodule ℂ (E → ℂ) where
  carrier := {f | ContDiffOn ℂ ∞ f D.U ∧ (∀ x ∉ D.U, f x = 0) ∧ ∀ x, f (x + D.e) = f x}
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx],
    fun x => by simp [hf.2.2 x, hg.2.2 x]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := fun c f hf => ⟨contDiffOn_const.mul hf.1, fun x hx => by simp [hf.2.1 x hx],
    fun x => by simp [hf.2.2 x]⟩

namespace Obs

variable {D : Dom E} {Ψ : Poisson E}

lemma ext' {f g : Obs D Ψ} (h : ∀ x ∈ D.U, f.1 x = g.1 x) : f = g := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ D.U
  · exact h x hx
  · rw [f.2.2.1 x hx, g.2.2.1 x hx]

lemma smoothAt (f : Obs D Ψ) {x : E} (hx : x ∈ D.U) : ContDiffAt ℂ ∞ f.1 x :=
  f.2.1.contDiffAt (D.isOpen.mem_nhds hx)

lemma diffAt (f : Obs D Ψ) {x : E} (hx : x ∈ D.U) : DifferentiableAt ℂ f.1 x :=
  (smoothAt f hx).differentiableAt (by simp)

lemma smooth_d (f : Obs D Ψ) : ContDiffOn ℂ ∞ (fderiv ℂ f.1) D.U :=
  f.2.1.fderiv_of_isOpen D.isOpen (by simp)

lemma hasD2 (f : Obs D Ψ) {x : E} (hx : x ∈ D.U) :
    HasFDerivAt (fderiv ℂ f.1) (fderiv ℂ (fderiv ℂ f.1) x) x :=
  (((smooth_d f).contDiffAt (D.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

lemma d2_symm (f : Obs D Ψ) {x : E} (hx : x ∈ D.U) (v w : E) :
    fderiv ℂ (fderiv ℂ f.1) x v w = fderiv ℂ (fderiv ℂ f.1) x w v :=
  ((smoothAt f hx).isSymmSndFDerivAt (by simp)).eq v w

lemma fderiv_periodic (f : Obs D Ψ) (x : E) : fderiv ℂ f.1 (x + D.e) = fderiv ℂ f.1 x := by
  rw [← fderiv_comp_add_right]; congr 1; funext y; exact f.2.2.2 y

/-- Hamiltonian vector field. -/
noncomputable def ham (f : Obs D Ψ) (x : E) : E := Ψ.𝕁 (fderiv ℂ f.1 x)

open scoped Classical in
noncomputable instance : Bracket (Obs D Ψ) (Obs D Ψ) where
  bracket f g := ⟨fun x => if x ∈ D.U then fderiv ℂ f.1 x (Ψ.𝕁 (fderiv ℂ g.1 x)) else 0, by
    refine ⟨((smooth_d f).clm_apply (Ψ.𝕁.contDiff.comp_contDiffOn (smooth_d g))).congr
      fun x hx => by simp [hx], fun x hx => by simp [hx], fun x => by
        simp only [D.inv_one, fderiv_periodic]⟩⟩

lemma br_apply (f g : Obs D Ψ) {x : E} (hx : x ∈ D.U) :
    (⁅f, g⁆ : Obs D Ψ).1 x = fderiv ℂ f.1 x (ham g x) := by
  classical exact ite_eq_left hx

/-- The derivative of a bracket. -/
lemma d_br (f g : Obs D Ψ) {x : E} (hx : x ∈ D.U) (v : E) : fderiv ℂ (⁅f, g⁆ : Obs D Ψ).1 x v
    = fderiv ℂ (fderiv ℂ f.1) x (ham g x) v - fderiv ℂ (fderiv ℂ g.1) x (ham f x) v := by
  have e1 : (⁅f, g⁆ : Obs D Ψ).1 =ᶠ[nhds x] fun y => fderiv ℂ f.1 y (Ψ.𝕁 (fderiv ℂ g.1 y)) :=
    Filter.eventually_of_mem (D.isOpen.mem_nhds hx) fun y hy => br_apply f g hy
  have h1 := (hasD2 f hx).clm_apply (Ψ.𝕁.hasFDerivAt.comp x (hasD2 g hx))
  have h2 : fderiv ℂ (fun y => fderiv ℂ f.1 y (Ψ.𝕁 (fderiv ℂ g.1 y))) x = _ := h1.fderiv
  rw [e1.fderiv_eq, h2]
  change fderiv ℂ f.1 x (Ψ.𝕁 (fderiv ℂ (fderiv ℂ g.1) x v))
    + fderiv ℂ (fderiv ℂ f.1) x v (Ψ.𝕁 (fderiv ℂ g.1 x)) = _
  rw [Ψ.skew, d2_symm f hx v, d2_symm g hx v]
  simp only [ham]; ring

lemma d_add (f g : Obs D Ψ) {x : E} (hx : x ∈ D.U) :
    fderiv ℂ (f + g : Obs D Ψ).1 x = fderiv ℂ f.1 x + fderiv ℂ g.1 x :=
  fderiv_add (diffAt f hx) (diffAt g hx)

lemma d_smul (c : ℝ) (f : Obs D Ψ) {x : E} (hx : x ∈ D.U) :
    fderiv ℂ (c • f : Obs D Ψ).1 x = (c : ℂ) • fderiv ℂ f.1 x := by
  have h : ((c • f : Obs D Ψ)).1 = fun y => (c : ℂ) • f.1 y := by
    funext y; exact (Complex.coe_smul c (f.1 y)).symm
  rw [h]; exact fderiv_const_smul (diffAt f hx) (c : ℂ)

noncomputable instance : LieRing (Obs D Ψ) where
  add_lie f g h := ext' fun x hx => by
    change _ = (⁅f, h⁆ : Obs D Ψ).1 x + (⁅g, h⁆ : Obs D Ψ).1 x
    rw [br_apply _ _ hx, br_apply _ _ hx, br_apply _ _ hx, d_add f g hx]; rfl
  lie_add f g h := ext' fun x hx => by
    change _ = (⁅f, g⁆ : Obs D Ψ).1 x + (⁅f, h⁆ : Obs D Ψ).1 x
    rw [br_apply _ _ hx, br_apply _ _ hx, br_apply _ _ hx]
    simp only [ham, d_add g h hx, map_add]
  lie_self f := ext' fun x hx => by
    rw [br_apply _ _ hx]
    have := Ψ.skew (fderiv ℂ f.1 x) (fderiv ℂ f.1 x)
    exact self_eq_neg.mp this
  leibniz_lie f g h := ext' fun x hx => by
    change _ = (⁅⁅f, g⁆, h⁆ : Obs D Ψ).1 x + (⁅g, ⁅f, h⁆⁆ : Obs D Ψ).1 x
    rw [br_apply _ _ hx, br_apply _ _ hx, br_apply _ _ hx]
    have s (a b : Obs D Ψ) : fderiv ℂ a.1 x (ham b x) = -fderiv ℂ b.1 x (ham a x) := Ψ.skew _ _
    rw [s f ⁅g, h⁆, s g ⁅f, h⁆, d_br g h hx, d_br f g hx, d_br f h hx,
      d2_symm g hx (ham h x), d2_symm h hx (ham g x), d2_symm f hx (ham h x)]
    ring

noncomputable instance : LieAlgebra ℝ (Obs D Ψ) where
  lie_smul c f g := ext' fun x hx => by
    change _ = c • (⁅f, g⁆ : Obs D Ψ).1 x
    rw [br_apply _ _ hx, br_apply _ _ hx]
    simp only [ham, d_smul c g hx, map_smul]
    exact Complex.coe_smul c _

lemma ham_br (f g : Obs D Ψ) {x : E} (hx : x ∈ D.U) : ham ⁅f, g⁆ x
    = Ψ.𝕁 (fderiv ℂ (fderiv ℂ f.1) x (ham g x)) - Ψ.𝕁 (fderiv ℂ (fderiv ℂ g.1) x (ham f x)) := by
  rw [ham, ← map_sub]; congr 1; ext v; rw [d_br f g hx]; rfl

lemma hasFDerivAt_ham (f : Obs D Ψ) {x : E} (hx : x ∈ D.U) :
    HasFDerivAt (ham f) (Ψ.𝕁.comp (fderiv ℂ (fderiv ℂ f.1) x)) x :=
  Ψ.𝕁.hasFDerivAt.comp x (hasD2 f hx)

/-- Size of the Hamiltonian vector field on `K s`. -/
noncomputable def hsup (K : ℝ → Set E) (s : ℝ) (f : Obs D Ψ) : ℝ := ⨆ x : K s, ‖ham f x‖

lemma hsup_nonneg (K : ℝ → Set E) (s : ℝ) (f : Obs D Ψ) : 0 ≤ hsup K s f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma hsup_le {K : ℝ → Set E} {s M : ℝ} {f : Obs D Ψ} (hM : 0 ≤ M)
    (h : ∀ x ∈ K s, ‖ham f x‖ ≤ M) : hsup K s f ≤ M := Real.iSup_le (fun x => h x.1 x.2) hM

variable {K : ℝ → Set E} {δ : ℝ} (hK : Exhaustion D K δ)
include hK

lemma le_hsup {s : ℝ} (f : Obs D Ψ) {x : E} (hx : x ∈ K s) : ‖ham f x‖ ≤ hsup K s f := by
  obtain ⟨k, hkU, hk, hcov⟩ := hK.compact s
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn
    (Ψ.𝕁.continuous.comp_continuousOn ((smooth_d f).continuousOn.mono hkU))
  have hb : BddAbove (range fun x : K s => ‖ham f x‖) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    obtain ⟨n, hn⟩ := hcov y.1 y.2
    have h1 := hM _ hn
    have h2 : Function.Periodic (ham f) D.e := fun z => by simp only [ham, fderiv_periodic]
    have h3 : ham f (y.1 + (n : ℂ) • D.e) = ham f y.1 := by
      rw [Int.cast_smul_eq_zsmul]; exact h2.zsmul n _
    change ‖ham f (y.1 + (n : ℂ) • D.e)‖ ≤ M at h1
    rwa [h3] at h1
  exact le_ciSup hb ⟨x, hx⟩

lemma d_ham_le {t r : ℝ} (hr : 0 < r) (f : Obs D Ψ) {x : E} (hb : ball x r ⊆ K t) :
    ‖Ψ.𝕁.comp (fderiv ℂ (fderiv ℂ f.1) x)‖ ≤ 2 * hsup K t f / r := by
  have hx := le_hsup hK f (hb (mem_ball_self hr))
  rw [← (hasFDerivAt_ham f (hK.subset t (hb (mem_ball_self hr)))).fderiv]
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball (fun y hy =>
    (hasFDerivAt_ham f (hK.subset t (hb hy))).differentiableAt.differentiableWithinAt)
    (fun y hy => ?_) hr
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [le_hsup hK f (hb hy)])

theorem scale : Scale (hsup (D := D) (Ψ := Ψ) K) (4 / δ) where
  nonneg := hsup_nonneg K
  add s f g := hsup_le (add_nonneg (hsup_nonneg _ _ _) (hsup_nonneg _ _ _)) fun x hx => by
    have : ham (f + g) x = ham f x + ham g x := by
      simp only [ham, d_add f g (hK.subset s hx), map_add]
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (le_hsup hK f hx) (le_hsup hK g hx))
  smul s c f := by
    have h : ∀ x : K s, ‖ham (c • f) x‖ = |c| * ‖ham f x‖ := fun x => by
      rw [ham, d_smul c f (hK.subset s x.2), map_smul, norm_smul, Complex.norm_real,
        Real.norm_eq_abs]; rfl
    simp only [hsup, h]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
  mono f _ hst _ := hsup_le (hsup_nonneg _ _ _) fun x hx => le_hsup hK f (hK.mono hst hx)
  cauchy := by
    intro s t hs hst ht f g
    have hδ := hK.pos
    have hts : 0 < t - s := sub_pos.mpr hst
    have hr : 0 < δ * (t - s) := mul_pos hδ hts
    have nf := hsup_nonneg K t f
    have ng := hsup_nonneg K t g
    refine hsup_le (by positivity) fun x hx => ?_
    have hb := hK.thick hs hst ht x hx
    have f1 := le_hsup hK f (hK.mono hst.le hx)
    have g1 := le_hsup hK g (hK.mono hst.le hx)
    rw [ham_br f g (hK.subset s hx)]
    have a1 := (ContinuousLinearMap.le_opNorm (Ψ.𝕁.comp (fderiv ℂ (fderiv ℂ f.1) x)) (ham g x)).trans
      (mul_le_mul (d_ham_le hK hr f hb) g1 (norm_nonneg _) (by positivity))
    have a2 := (ContinuousLinearMap.le_opNorm (Ψ.𝕁.comp (fderiv ℂ (fderiv ℂ g.1) x)) (ham f x)).trans
      (mul_le_mul (d_ham_le hK hr g hb) f1 (norm_nonneg _) (by positivity))
    refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    field_simp; ring
  pos := by have := hK.pos; positivity

end Obs

end ThreeBody.FastPhase

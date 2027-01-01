import ThreeBody.OneFastPhase
import ThreeBody.PeriodicAverage
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Schwarz

/-!
# Holomorphic vector fields with a period satisfy the hypotheses of the averaging theorems

Let `e` be a vector in a complex Banach space `E` and `U` an open set invariant under the real
translations along `e`.  The holomorphic vector fields on `U` of period `e` form a Lie algebra with a
scale of norms (`Exhaustion.scale`), and for the uniform rotation along `e` the average `P` and the
homological inverse `G f x = ∫ s in 0..1, s f(x + s e)` have norm at most `1`
(`bracket_mean`, `bracket_primitive`, `sup_avg_le`).
-/

open Set Metric VectorField

open scoped ContDiff

namespace ThreeBody.FastPhase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An open set invariant under the real translations along `e`. -/
structure Dom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  e : E
  U : Set E
  isOpen : IsOpen U
  inv : ∀ x ∈ U, ∀ r : ℝ, x + (r : ℂ) • e ∈ U

/-- Vector fields of period `e`, smooth in the complex sense on `U`, extended by zero. -/
def Field (D : Dom E) : Submodule ℂ (E → E) where
  carrier := {f | ContDiffOn ℂ ∞ f D.U ∧ (∀ x ∉ D.U, f x = 0) ∧ ∀ x, f (x + D.e) = f x}
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx],
    fun x => by simp [hf.2.2 x, hg.2.2 x]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := fun c f hf => ⟨hf.1.const_smul c, fun x hx => by simp [hf.2.1 x hx],
    fun x => by simp [hf.2.2 x]⟩

namespace Dom

variable (D : Dom E)

lemma inv_iff {x : E} (r : ℝ) : x + (r : ℂ) • D.e ∈ D.U ↔ x ∈ D.U := by
  refine ⟨fun h => ?_, fun h => D.inv x h r⟩
  have := D.inv _ h (-r)
  simpa [add_assoc, ← add_smul] using this

lemma inv_one {x : E} : x + D.e ∈ D.U ↔ x ∈ D.U := by simpa using D.inv_iff (x := x) 1

end Dom

namespace Field

variable {D : Dom E}

lemma ext' {f g : Field D} (h : ∀ x ∈ D.U, f.1 x = g.1 x) : f = g := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ D.U
  · exact h x hx
  · rw [f.2.2.1 x hx, g.2.2.1 x hx]

lemma smoothAt (f : Field D) {x : E} (hx : x ∈ D.U) : ContDiffAt ℂ ∞ f.1 x :=
  f.2.1.contDiffAt (D.isOpen.mem_nhds hx)

lemma diffAt (f : Field D) {x : E} (hx : x ∈ D.U) : DifferentiableAt ℂ f.1 x :=
  (smoothAt f hx).differentiableAt (by simp)

lemma fderiv_periodic (f : Field D) (x : E) : fderiv ℂ f.1 (x + D.e) = fderiv ℂ f.1 x := by
  rw [← fderiv_comp_add_right]; congr 1; funext y; exact f.2.2.2 y

noncomputable instance : Bracket (Field D) (Field D) where
  bracket f g := ⟨lieBracket ℂ f.1 g.1,
    ((g.2.1.fderiv_of_isOpen D.isOpen (by simp)).clm_apply f.2.1).sub
      ((f.2.1.fderiv_of_isOpen D.isOpen (by simp)).clm_apply g.2.1),
    fun x hx => lieBracket_eq_zero_of_eq_zero (f.2.2.1 x hx) (g.2.2.1 x hx),
    fun x => by
      simp only [lieBracket, fderiv_periodic]; rw [f.2.2.2 x, g.2.2.2 x]⟩

lemma bracket_apply (f g : Field D) (x : E) :
    (⁅f, g⁆ : Field D).1 x = fderiv ℂ g.1 x (f.1 x) - fderiv ℂ f.1 x (g.1 x) := rfl

noncomputable instance [CompleteSpace E] : LieRing (Field D) where
  add_lie f g h := ext' fun _ hx => lieBracket_add_left (diffAt f hx) (diffAt g hx)
  lie_add f g h := ext' fun _ hx => lieBracket_add_right (diffAt g hx) (diffAt h hx)
  lie_self f := ext' fun x _ => by rw [bracket_apply]; simp
  leibniz_lie f g h := ext' fun _ hx => leibniz_identity_lieBracket (n := ∞) (by simp)
    (smoothAt f hx) (smoothAt g hx) (smoothAt h hx)

noncomputable instance [CompleteSpace E] : LieAlgebra ℝ (Field D) where
  lie_smul c f g := ext' fun _ hx => by
    have h : ((c • g : Field D)).1 = (c : ℂ) • g.1 := by
      funext y; exact (Complex.coe_smul c (g.1 y)).symm
    have h2 := lieBracket_const_smul_right (V := f.1) (c := (c : ℂ)) (diffAt g hx)
    change lieBracket ℂ f.1 (c • g : Field D).1 _ = c • lieBracket ℂ f.1 g.1 _
    rw [h, h2, Complex.coe_smul]

end Field

/-- Growing subsets of `U`, compact modulo translations along `e`, with growth speed `δ`. -/
structure Exhaustion (D : Dom E) (K : ℝ → Set E) (δ : ℝ) : Prop where
  subset : ∀ s, K s ⊆ D.U
  inv : ∀ s, ∀ x ∈ K s, ∀ r : ℝ, x + (r : ℂ) • D.e ∈ K s
  compact : ∀ s, ∃ k ⊆ D.U, IsCompact k ∧ ∀ x ∈ K s, ∃ n : ℤ, x + (n : ℂ) • D.e ∈ k
  mono : ∀ {s t}, s ≤ t → K s ⊆ K t
  pos : 0 < δ
  thick : ∀ {s t}, 1 / 2 ≤ s → s < t → t ≤ 1 → ∀ x ∈ K s, ball x (δ * (t - s)) ⊆ K t

/-- Supremum over `K s`. -/
noncomputable def sup {D : Dom E} (K : ℝ → Set E) (s : ℝ) (f : Field D) : ℝ := ⨆ x : K s, ‖f.1 x‖

namespace Exhaustion

variable {D : Dom E} {K : ℝ → Set E} {δ : ℝ} (hK : Exhaustion D K δ)

lemma sup_nonneg (K : ℝ → Set E) (s : ℝ) (f : Field D) : 0 ≤ sup K s f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma sup_le {s M : ℝ} {f : Field D} (hM : 0 ≤ M) (h : ∀ x ∈ K s, ‖f.1 x‖ ≤ M) :
    sup K s f ≤ M := Real.iSup_le (fun x => h x.1 x.2) hM

lemma periodic_int (f : Field D) (x : E) (n : ℤ) : f.1 (x + (n : ℂ) • D.e) = f.1 x := by
  have h : Function.Periodic f.1 D.e := f.2.2.2
  rw [Int.cast_smul_eq_zsmul]; exact h.zsmul n x

include hK

lemma le_sup {s : ℝ} (f : Field D) {x : E} (hx : x ∈ K s) : ‖f.1 x‖ ≤ sup K s f := by
  obtain ⟨k, hkU, hk, hcov⟩ := hK.compact s
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn (f.2.1.continuousOn.mono hkU)
  have hb : BddAbove (range fun x : K s => ‖f.1 x‖) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    obtain ⟨n, hn⟩ := hcov y.1 y.2
    have := hM _ hn
    rwa [periodic_int] at this
  exact le_ciSup hb ⟨x, hx⟩

/-- Cauchy's estimate for the derivative. -/
lemma fderiv_le {t r : ℝ} (hr : 0 < r) (f : Field D) {x : E} (hb : ball x r ⊆ K t) :
    ‖fderiv ℂ f.1 x‖ ≤ 2 * sup K t f / r := by
  have hx := hK.le_sup f (hb (mem_ball_self hr))
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball
    ((f.2.1.differentiableOn (by simp)).mono (hb.trans (hK.subset t))) (fun y hy => ?_) hr
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hK.le_sup f (hb hy)])

/-- **Periodic holomorphic vector fields form a scale.** -/
theorem scale [CompleteSpace E] : Scale (sup (D := D) K) (4 / δ) where
  nonneg := sup_nonneg K
  add s f g := sup_le (add_nonneg (sup_nonneg _ _ _) (sup_nonneg _ _ _)) fun x hx =>
    (norm_add_le _ _).trans (add_le_add (hK.le_sup f hx) (hK.le_sup g hx))
  smul s c f := by
    have h : ∀ x, ‖(c • f : Field D).1 x‖ = |c| * ‖f.1 x‖ := fun x => by
      change ‖c • f.1 x‖ = _; rw [norm_smul, Real.norm_eq_abs]
    simp only [sup, h]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
  mono f _ hst _ := sup_le (sup_nonneg _ _ _) fun x hx => hK.le_sup f (hK.mono hst hx)
  cauchy := by
    intro s t hs hst ht f g
    have hδ := hK.pos
    have hts : 0 < t - s := sub_pos.mpr hst
    have hr : 0 < δ * (t - s) := mul_pos hδ hts
    have nf := sup_nonneg K t f
    have ng := sup_nonneg K t g
    refine sup_le (by positivity) fun x hx => ?_
    have hb := hK.thick hs hst ht x hx
    have f1 := hK.le_sup f (hK.mono hst.le hx)
    have g1 := hK.le_sup g (hK.mono hst.le hx)
    rw [Field.bracket_apply]
    have a1 := (ContinuousLinearMap.le_opNorm (fderiv ℂ g.1 x) (f.1 x)).trans
      (mul_le_mul (hK.fderiv_le hr g hb) f1 (norm_nonneg _) (by positivity))
    have a2 := (ContinuousLinearMap.le_opNorm (fderiv ℂ f.1 x) (g.1 x)).trans
      (mul_le_mul (hK.fderiv_le hr f hb) g1 (norm_nonneg _) (by positivity))
    refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    field_simp; ring
  pos := by have := hK.pos; positivity

end Exhaustion

section average

variable (D : Dom E)

/-- The uniform translation along `e`, restricted to `U`. -/
noncomputable def rotation : Field D := by
  classical
  exact ⟨fun x => if x ∈ D.U then D.e else 0,
    contDiffOn_const.congr fun x hx => ite_eq_left hx, fun x hx => ite_eq_right hx,
    fun x => by simp only [D.inv_one]⟩

variable {D}

lemma rotation_apply {x : E} (hx : x ∈ D.U) : (rotation D).1 x = D.e := by
  simp [rotation, hx]

lemma bracket_rotation [CompleteSpace E] (f : Field D) {x : E} (hx : x ∈ D.U) :
    (⁅rotation D, f⁆ : Field D).1 x = fderiv ℂ f.1 x D.e := by
  have h : fderiv ℂ (rotation D).1 x = 0 := by
    have : (rotation D).1 =ᶠ[nhds x] fun _ => D.e :=
      Filter.eventually_of_mem (D.isOpen.mem_nhds hx) fun y hy => rotation_apply hy
    rw [this.fderiv_eq]; simp
  rw [Field.bracket_apply, h, rotation_apply hx]; simp

/-- Weighted average of a field. -/
noncomputable def avg (w : ℝ → ℂ) (hw : Continuous w) (f : Field D) : Field D :=
  ⟨J D.e w f.1, contDiffOn_J D.isOpen D.inv hw f.2.1, fun x hx => by
    have h (s : ℝ) : f.1 (x + (s : ℂ) • D.e) = 0 := f.2.2.1 _ fun h => hx ((D.inv_iff s).mp h)
    simp only [J, h, smul_zero, intervalIntegral.integral_zero], fun x => by
    have h (s : ℝ) : f.1 (x + D.e + (s : ℂ) • D.e) = f.1 (x + (s : ℂ) • D.e) := by
      rw [add_right_comm]; exact f.2.2.2 _
    simp only [J, h]⟩

lemma sup_avg_le {K : ℝ → Set E} {δ : ℝ} (hK : Exhaustion D K δ) {w : ℝ → ℂ} (hw : Continuous w)
    (hw1 : ∀ s ∈ Ioc (0 : ℝ) 1, ‖w s‖ ≤ 1) (s : ℝ) (f : Field D) :
    sup K s (avg w hw f) ≤ sup K s f := by
  have h0 := Exhaustion.sup_nonneg K s f
  refine Exhaustion.sup_le h0 fun x hx => ?_
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun r : ℝ => w r • f.1 (x + (r : ℂ) • D.e)) (C := sup K s f) fun r hr => by
      rw [uIoc_of_le zero_le_one] at hr
      rw [norm_smul]
      calc ‖w r‖ * ‖f.1 (x + (r : ℂ) • D.e)‖ ≤ 1 * sup K s f :=
            mul_le_mul (hw1 r hr) (hK.le_sup f (hK.inv s x hx r)) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  simpa [avg, J] using this

lemma bracket_mean [CompleteSpace E] (f : Field D) :
    ⁅rotation D, avg (fun _ => 1) continuous_const f⁆ = 0 :=
  Field.ext' fun x hx => by
    rw [bracket_rotation _ hx]; exact fderiv_mean D.isOpen D.inv f.2.1 f.2.2.2 hx

lemma bracket_primitive [CompleteSpace E] (f : Field D) :
    ⁅rotation D, avg (fun s => (s : ℂ)) Complex.continuous_ofReal f⁆
      = f - avg (fun _ => 1) continuous_const f :=
  Field.ext' fun x hx => by
    rw [bracket_rotation _ hx]; exact fderiv_primitive D.isOpen D.inv f.2.1 f.2.2.2 hx

end average

end ThreeBody.FastPhase

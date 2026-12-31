import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exceptional inner orbits cannot be avoided

At parabolic infinity of the planar three-body problem the inner binary moves on the
regularised energy surface `S³`, and its flow is the Hopf flow (Easton 1984).  The leading
term of the splitting of the parabolic manifolds is a Fourier coefficient along the Hopf
fibres.  Every such coefficient has a zero, whatever the function: this is why the scattering
maps of the planar problem cannot be defined for all shapes of the inner orbit.
-/

open Set Filter Topology Complex MeasureTheory

namespace ThreeBody.Hopf

/-- The three-sphere in `ℂ²`. -/
abbrev S3 : Type := {p : ℂ × ℂ // ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- The Hopf flow. -/
noncomputable def rot (θ : ℝ) (p : S3) : S3 :=
  ⟨(exp (θ * I) * p.1.1, exp (θ * I) * p.1.2), by
    simpa [norm_exp_ofReal_mul_I] using p.2⟩

lemma rot_rot (θ η : ℝ) (p : S3) : rot θ (rot η p) = rot (θ + η) p := by
  apply Subtype.ext
  simp only [rot, ofReal_add, add_mul, exp_add, mul_assoc]

lemma rot_two_pi (p : S3) : rot (2 * Real.pi) p = p := by
  apply Subtype.ext
  simp [rot, exp_two_pi_mul_I]

/-- A continuous function on the line with constant exponential is constant. -/
lemma eq_of_exp_eq {h : ℝ → ℂ} (hc : Continuous h) (he : ∀ x y, exp (h x) = exp (h y))
    (x y : ℝ) : h x = h y := by
  have key := isCoveringMap_exp.eq_of_comp_eq (g₁ := h) (g₂ := fun _ => h y) hc continuous_const
    (by funext t; exact Subtype.ext (he t y)) y rfl
  exact congrFun key x

/-- A disc in `S³` spanned by the Hopf fibre through `(1,0)`. -/
noncomputable def disc (x : ℝ × ℝ) : S3 :=
  ⟨(Real.cos x.1 * exp (x.2 * I), Real.sin x.1), by
    simp only [norm_mul, norm_real, norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq x.1⟩

lemma continuous_disc : Continuous disc := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- **Obstruction.**  A continuous function on `S³` that rotates `k ≠ 0` times along the Hopf
fibres has a zero. -/
theorem exists_zero {A : S3 → ℂ} (hA : Continuous A) {k : ℤ} (hk : k ≠ 0)
    (hrot : ∀ θ : ℝ, ∀ p, A (rot θ p) = exp (k * θ * I) * A p) : ∃ p, A p = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e₀, he₀⟩ : ∃ e₀, exp e₀ = A (disc (0, 0)) := ⟨_, exp_log (hcon _)⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨fun x => A (disc x), hA.comp continuous_disc⟩ : C(ℝ × ℝ, ℂ)) (a₀ := (0, 0)) he₀
    (fun a => hcon _)
  have hL' : ∀ x, exp (L x) = A (disc x) := fun x => congrFun hL x
  -- the total variation of the logarithm around the circles of the disc
  have hg : ∀ t, L (t, 2 * Real.pi) - L (t, 0) = L (Real.pi / 2, 2 * Real.pi)
      - L (Real.pi / 2, 0) := by
    intro t
    refine eq_of_exp_eq (h := fun t => L (t, 2 * Real.pi) - L (t, 0)) (by fun_prop) ?_ _ _
    have h1 : ∀ t : ℝ, exp (L (t, 2 * Real.pi) - L (t, 0)) = 1 := by
      intro t
      have h2 : disc (t, 2 * Real.pi) = disc (t, 0) := by
        apply Subtype.ext; simp [disc, exp_two_pi_mul_I]
      rw [exp_sub, hL', hL', h2, div_self (hcon _)]
    intro x y; rw [h1, h1]
  -- it vanishes on the degenerate circle
  have h0 : L (Real.pi / 2, 2 * Real.pi) = L (Real.pi / 2, 0) := by
    refine eq_of_exp_eq (h := fun θ => L (Real.pi / 2, θ)) (by fun_prop) ?_ _ _
    intro x y
    have h2 : disc (Real.pi / 2, x) = disc (Real.pi / 2, y) := by
      apply Subtype.ext; simp [disc]
    rw [hL', hL', h2]
  -- and equals `2πik` on the Hopf fibre
  have h1 : L (0, 2 * Real.pi) - k * (2 * Real.pi : ℝ) * I = L (0, 0) - k * (0 : ℝ) * I := by
    refine eq_of_exp_eq (h := fun θ => L (0, θ) - k * θ * I) (by fun_prop) ?_ _ _
    have h3 : ∀ θ : ℝ, exp (L (0, θ) - k * θ * I) = A (disc (0, 0)) := by
      intro θ
      have h4 : disc (0, θ) = rot θ (disc (0, 0)) := by
        apply Subtype.ext; simp [disc, rot]
      rw [exp_sub, hL', h4, hrot, mul_div_assoc, mul_div_cancel₀ _ (exp_ne_zero _)]
    intro x y; rw [h3, h3]
  have h2 := hg 0
  rw [h0, sub_self] at h2
  have h3 : (k : ℂ) * (2 * Real.pi : ℝ) * I = 0 := by
    have : L (0, 2 * Real.pi) - L (0, 0) = k * (2 * Real.pi : ℝ) * I := by
      have := h1; simp only [ofReal_zero, mul_zero, zero_mul, sub_zero] at this
      rw [← this]; ring
    rw [← this]; exact h2
  simp [hk, Real.pi_ne_zero, I_ne_zero] at h3

/-- The integrand of the Fourier coefficient. -/
noncomputable def integrand (G : S3 → ℂ) (k : ℤ) (p : S3) (θ : ℝ) : ℂ :=
  G (rot θ p) * exp (-(k * θ * I))

/-- The `k`-th Fourier coefficient along the Hopf fibres (up to the factor `2π`). -/
noncomputable def coeff (G : S3 → ℂ) (k : ℤ) (p : S3) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), integrand G k p θ

lemma continuous_integrand {G : S3 → ℂ} (hG : Continuous G) (k : ℤ) :
    Continuous (Function.uncurry (integrand G k)) := by
  have h1 : Continuous fun x : S3 × ℝ => rot x.2 x.1 := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h2 : Continuous fun x : S3 × ℝ => exp (-((k : ℂ) * x.2 * I)) := by fun_prop
  exact (hG.comp h1).mul h2

lemma continuous_coeff {G : S3 → ℂ} (hG : Continuous G) (k : ℤ) : Continuous (coeff G k) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_integrand hG k) 0 (2 * Real.pi)

lemma periodic_integrand (G : S3 → ℂ) (k : ℤ) (p : S3) :
    Function.Periodic (integrand G k p) (2 * Real.pi) := by
  intro θ
  have h1 : rot (θ + 2 * Real.pi) p = rot θ p := by rw [← rot_rot, rot_two_pi]
  have h2 : exp (-(k * ((θ + 2 * Real.pi : ℝ) : ℂ) * I)) = exp (-(k * θ * I)) := by
    have : -(k * ((θ + 2 * Real.pi : ℝ) : ℂ) * I)
        = -(k * θ * I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [integrand, h1, h2]

lemma integrand_rot (G : S3 → ℂ) (k : ℤ) (p : S3) (η θ : ℝ) :
    integrand G k (rot η p) θ = exp (k * η * I) * integrand G k p (θ + η) := by
  have h : exp (-(k * θ * I)) = exp (k * η * I) * exp (-(k * ((θ + η : ℝ) : ℂ) * I)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  simp only [integrand, rot_rot]
  rw [h]; ring

lemma coeff_rot (G : S3 → ℂ) (k : ℤ) (η : ℝ) (p : S3) :
    coeff G k (rot η p) = exp (k * η * I) * coeff G k p := by
  have h1 := (periodic_integrand G k p).intervalIntegral_add_eq η 0
  rw [zero_add] at h1
  calc coeff G k (rot η p)
      = ∫ θ in (0 : ℝ)..(2 * Real.pi), exp (k * η * I) * integrand G k p (θ + η) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        exact integrand_rot G k p η θ
    _ = exp (k * η * I) * ∫ θ in (0 : ℝ)..(2 * Real.pi), integrand G k p (θ + η) :=
        intervalIntegral.integral_const_mul _ _
    _ = exp (k * η * I) * ∫ θ in η..(η + 2 * Real.pi), integrand G k p θ := by
        rw [intervalIntegral.integral_comp_add_right (integrand G k p) η, zero_add,
          add_comm (2 * Real.pi) η]
    _ = exp (k * η * I) * coeff G k p := by rw [h1]; rfl

/-- **Every non-constant Fourier coefficient along the Hopf fibres vanishes somewhere.** -/
theorem coeff_vanishes {G : S3 → ℂ} (hG : Continuous G) {k : ℤ} (hk : k ≠ 0) :
    ∃ p, coeff G k p = 0 :=
  exists_zero (continuous_coeff hG k) hk fun η p => coeff_rot G k η p

end ThreeBody.Hopf

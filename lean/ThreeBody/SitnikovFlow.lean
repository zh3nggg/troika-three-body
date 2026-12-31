import ThreeBody.SecondOrder
import ThreeBody.FirstReturn
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue

/-!
# All solutions of the Sitnikov equation

`z'' = -z / (z² + c(t))^{3/2}`, where `c(t)` is the squared distance of the primaries from the
centre.  Only `0 < m ≤ c ≤ M` and a Lipschitz bound on `c` are used.  Solutions exist for all
times, are unique, and depend continuously on the time and speed of launch.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

/-- The attraction towards the plane at height `z` when the squared distance is `a`. -/
noncomputable def pull (a z : ℝ) : ℝ := z / ((z ^ 2 + a) * √(z ^ 2 + a))

lemma hasDerivAt_kernel {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => (u * √u)⁻¹) (-(3 / 2) / (u ^ 2 * √u)) u := by
  have hr : 0 < √u := sqrt_pos.mpr hu
  have h1 : HasDerivAt (fun u => u * √u) (1 * √u + u * (1 / (2 * √u))) u :=
    (hasDerivAt_id u).mul (hasDerivAt_sqrt hu.ne')
  refine (h1.inv (by positivity)).congr_deriv ?_
  have h2 : u = √u ^ 2 := (sq_sqrt hu.le).symm
  set r := √u
  rw [h2]; field_simp; ring

lemma abs_le_sqrt_add {a z : ℝ} (ha : 0 < a) : |z| ≤ √(z ^ 2 + a) :=
  abs_le_sqrt (by linarith)

lemma abs_pull_le {a z m : ℝ} (hm : 0 < m) (ha : m ≤ a) : |pull a z| ≤ 1 / m := by
  have ha0 : 0 < a := hm.trans_le ha
  have hu : 0 < z ^ 2 + a := by positivity
  have hr : 0 < √(z ^ 2 + a) := sqrt_pos.mpr hu
  rw [pull, abs_div, abs_of_pos (by positivity : 0 < (z ^ 2 + a) * √(z ^ 2 + a)),
    div_le_div_iff₀ (by positivity) hm]
  have h1 := abs_le_sqrt_add (z := z) ha0
  have h2 : m ≤ z ^ 2 + a := by nlinarith [sq_nonneg z]
  calc |z| * m ≤ √(z ^ 2 + a) * (z ^ 2 + a) := mul_le_mul h1 h2 hm.le hr.le
    _ = 1 * ((z ^ 2 + a) * √(z ^ 2 + a)) := by ring

lemma pull_sub_height {a m : ℝ} (hm : 0 < m) (ha : m ≤ a) (y z : ℝ) :
    |pull a y - pull a z| ≤ 2 / (m * √m) * |y - z| := by
  have ha0 : 0 < a := hm.trans_le ha
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (pull a)
      (1 * ((x ^ 2 + a) * √(x ^ 2 + a))⁻¹
        + x * (-(3 / 2) / ((x ^ 2 + a) ^ 2 * √(x ^ 2 + a)) * (2 * x))) univ x := fun x _ => by
    have hu : 0 < x ^ 2 + a := by positivity
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + a) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).add_const a
    have h2 : HasDerivAt (fun x : ℝ => ((x ^ 2 + a) * √(x ^ 2 + a))⁻¹)
        (-(3 / 2) / ((x ^ 2 + a) ^ 2 * √(x ^ 2 + a)) * (2 * x)) x :=
      HasDerivAt.comp (h₂ := fun u => (u * √u)⁻¹) x (hasDerivAt_kernel hu) h1
    have h3 := (hasDerivAt_id x).mul h2
    have h4 : pull a = fun x => id x * ((x ^ 2 + a) * √(x ^ 2 + a))⁻¹ := by
      funext x; simp [pull, div_eq_mul_inv]
    rw [h4]; exact h3.hasDerivWithinAt
  have hb : ∀ x ∈ (univ : Set ℝ), ‖1 * ((x ^ 2 + a) * √(x ^ 2 + a))⁻¹
        + x * (-(3 / 2) / ((x ^ 2 + a) ^ 2 * √(x ^ 2 + a)) * (2 * x))‖ ≤ 2 / (m * √m) := by
    intro x _
    have hu : 0 < x ^ 2 + a := by positivity
    have hr : 0 < √(x ^ 2 + a) := sqrt_pos.mpr hu
    have hmr : 0 < √m := sqrt_pos.mpr hm
    have h1 : 1 * ((x ^ 2 + a) * √(x ^ 2 + a))⁻¹
        + x * (-(3 / 2) / ((x ^ 2 + a) ^ 2 * √(x ^ 2 + a)) * (2 * x))
        = (1 - 3 * (x ^ 2 / (x ^ 2 + a))) * ((x ^ 2 + a) * √(x ^ 2 + a))⁻¹ := by
      field_simp; ring
    have h2 : 0 ≤ x ^ 2 / (x ^ 2 + a) := by positivity
    have h3 : x ^ 2 / (x ^ 2 + a) ≤ 1 := (div_le_one hu).mpr (by linarith)
    have h4 : m * √m ≤ (x ^ 2 + a) * √(x ^ 2 + a) :=
      mul_le_mul (by nlinarith [sq_nonneg x]) (sqrt_le_sqrt (by nlinarith [sq_nonneg x]))
        hmr.le hu.le
    have h5 : ((x ^ 2 + a) * √(x ^ 2 + a))⁻¹ ≤ (m * √m)⁻¹ := inv_anti₀ (by positivity) h4
    rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      div_eq_mul_inv (2 : ℝ)]
    refine mul_le_mul ?_ h5 (by positivity) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (mem_univ z) (mem_univ y)

lemma pull_sub_dist {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) (z : ℝ) :
    |pull a z - pull b z| ≤ 3 / 2 / m ^ 2 * |a - b| := by
  have hd : ∀ x ∈ Ici m, HasDerivWithinAt (fun a => pull a z)
      (z * (-(3 / 2) / ((z ^ 2 + x) ^ 2 * √(z ^ 2 + x)) * 1)) (Ici m) x := fun x hx => by
    have hx0 : 0 < x := hm.trans_le hx
    have hu : 0 < z ^ 2 + x := by positivity
    have h1 : HasDerivAt (fun x : ℝ => z ^ 2 + x) 1 x := (hasDerivAt_id x).const_add _
    have h2 := ((hasDerivAt_kernel hu).comp x h1).const_mul z
    have h4 : (fun a => pull a z) =
        fun x => z * ((fun u => (u * √u)⁻¹) ∘ fun x => z ^ 2 + x) x := by
      funext x; simp [pull, div_eq_mul_inv]
    rw [h4]; exact h2.hasDerivWithinAt
  have hbd : ∀ x ∈ Ici m, ‖z * (-(3 / 2) / ((z ^ 2 + x) ^ 2 * √(z ^ 2 + x)) * 1)‖
      ≤ 3 / 2 / m ^ 2 := by
    intro x hx
    have hx0 : 0 < x := hm.trans_le hx
    have hu : 0 < z ^ 2 + x := by positivity
    have hr : 0 < √(z ^ 2 + x) := sqrt_pos.mpr hu
    have h1 := abs_le_sqrt_add (z := z) hx0
    have h2 : m ≤ z ^ 2 + x := by have := sq_nonneg z; have : m ≤ x := hx; linarith
    have h3 : m ^ 2 ≤ (z ^ 2 + x) ^ 2 := pow_le_pow_left₀ hm.le h2 2
    have h5 : |-(3 / 2 : ℝ)| = 3 / 2 := by norm_num
    rw [mul_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, h5,
      abs_of_pos (by positivity : 0 < (z ^ 2 + x) ^ 2 * √(z ^ 2 + x)), ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc |z| * (3 / 2) * m ^ 2 ≤ √(z ^ 2 + x) * (3 / 2) * (z ^ 2 + x) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by norm_num)) h3 (by positivity)
            (by positivity)
      _ = 3 / 2 * ((z ^ 2 + x) ^ 2 * √(z ^ 2 + x)) := by ring
  simpa [Real.norm_eq_abs] using
    (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd hb ha

/-- The primaries: `c t` is the squared distance of each of them from the centre. -/
structure System where
  c : ℝ → ℝ
  m : ℝ
  M : ℝ
  L : ℝ
  m_pos : 0 < m
  lower : ∀ t, m ≤ c t
  upper : ∀ t, c t ≤ M
  lip : ∀ s t, |c s - c t| ≤ L * |s - t|

/-- A motion on the axis; `s` is the time elapsed since the date `t₀`. -/
structure Motion (c : ℝ → ℝ) (t₀ : ℝ) (z v : ℝ → ℝ) : Prop where
  dz : ∀ s, HasDerivAt z (v s) s
  dv : ∀ s, HasDerivAt v (-(z s) / ((z s ^ 2 + c (t₀ + s)) * √(z s ^ 2 + c (t₀ + s)))) s

/-- Dates and speeds of launch. -/
abbrev Start := {p : ℝ × ℝ // 0 < p.2}

namespace System

variable (S : System)

lemma pos (t : ℝ) : 0 < S.c t := S.m_pos.trans_le (S.lower t)

lemma L_nonneg : 0 ≤ S.L := by
  have := (abs_nonneg _).trans (S.lip 1 0); simpa using this

/-- The force on the pair (date, height). -/
noncomputable def force : Force (ℝ × ℝ) where
  G p := (0, -pull (S.c p.1) p.2)
  K := ⟨2 / (S.m * √S.m) + 3 / 2 / S.m ^ 2 * S.L, by
    have := S.m_pos; have := S.L_nonneg; positivity⟩
  B := 1 / S.m
  lip := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have hm := S.m_pos
    have hL := S.L_nonneg
    have h1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
    have h2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
    have h3 := pull_sub_height hm (S.lower p.1) p.2 q.2
    have h4 := pull_sub_dist hm (S.lower p.1) (S.lower q.1) q.2
    have h5 := S.lip p.1 q.1
    rw [Prod.dist_eq, dist_self, dist_neg_neg, Real.dist_eq, max_eq_right (abs_nonneg _)]
    calc |pull (S.c p.1) p.2 - pull (S.c q.1) q.2|
        ≤ |pull (S.c p.1) p.2 - pull (S.c p.1) q.2|
          + |pull (S.c p.1) q.2 - pull (S.c q.1) q.2| := abs_sub_le _ _ _
      _ ≤ 2 / (S.m * √S.m) * dist p q + 3 / 2 / S.m ^ 2 * (S.L * dist p q) := by
          refine add_le_add (h3.trans ?_) (h4.trans ?_)
          · exact mul_le_mul_of_nonneg_left h2 (by positivity)
          · exact mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h1 hL))
              (by positivity)
      _ = (2 / (S.m * √S.m) + 3 / 2 / S.m ^ 2 * S.L) * dist p q := by ring
  bdd p := by
    refine norm_prod_le_iff.mpr ⟨by simpa using S.m_pos.le, ?_⟩
    rw [norm_neg]; exact abs_pull_le S.m_pos (S.lower _)

variable {S}

lemma newton_of_motion {t₀ : ℝ} {z v : ℝ → ℝ} (h : Motion S.c t₀ z v) :
    Newton S.force.G (fun s => (t₀ + s, z s)) (fun s => (1, v s)) where
  dx s := ((hasDerivAt_id s).const_add t₀).prodMk (h.dz s)
  dv s := (hasDerivAt_const s (1 : ℝ)).prodMk ((h.dv s).congr_deriv (by
    simp [pull, neg_div]))

/-- Two motions with the same height and speed at one instant coincide. -/
theorem motion_unique {t₀ : ℝ} {z₁ v₁ z₂ v₂ : ℝ → ℝ} (h₁ : Motion S.c t₀ z₁ v₁)
    (h₂ : Motion S.c t₀ z₂ v₂) {r : ℝ} (hz : z₁ r = z₂ r) (hv : v₁ r = v₂ r) (s : ℝ) :
    z₁ s = z₂ s ∧ v₁ s = v₂ s := by
  have h := (newton_of_motion h₁).unique S.force.lip (newton_of_motion h₂) (t₀ := r)
    (by simp [hz]) (by simp [hv]) s
  exact ⟨congrArg Prod.snd h.1, congrArg Prod.snd h.2⟩

variable (S)

/-- Height at time `s` after the launch `p`. -/
noncomputable def Z (p : Start) (s : ℝ) : ℝ := (S.force.pos ((p.1.1, 0), (1, p.1.2)) s).2

/-- Speed at time `s` after the launch `p`. -/
noncomputable def W (p : Start) (s : ℝ) : ℝ := (S.force.vel ((p.1.1, 0), (1, p.1.2)) s).2

@[simp] lemma Z_zero (p : Start) : S.Z p 0 = 0 := by simp [Z]
@[simp] lemma W_zero (p : Start) : S.W p 0 = p.1.2 := by simp [W]

theorem motion (p : Start) : Motion S.c p.1.1 (S.Z p) (S.W p) := by
  set q : (ℝ × ℝ) × (ℝ × ℝ) := ((p.1.1, 0), (1, p.1.2))
  have hN := S.force.newton q
  have h1 : ∀ s, (S.force.vel q s).1 = 1 := fun s => by
    have hd : ∀ t, HasDerivAt (fun t => (S.force.vel q t).1) 0 t := fun t => (hN.dv t).fst
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
    simpa [q] using this
  have h2 : ∀ s, (S.force.pos q s).1 = p.1.1 + s := fun s => by
    have hd : ∀ t, HasDerivAt (fun t => (S.force.pos q t).1 - t) 0 t := fun t => by
      have h3 : HasDerivAt (fun t => (S.force.pos q t).1) (S.force.vel q t).1 t :=
        (hN.dx t).fst
      rw [h1] at h3
      exact (h3.sub (hasDerivAt_id t)).congr_deriv (by simp)
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
    simp [q] at this; linarith
  refine ⟨fun s => (hN.dx s).snd, fun s => ?_⟩
  refine HasDerivAt.congr_deriv (f' := -pull (S.c (S.force.pos q s).1) (S.force.pos q s).2)
    (hN.dv s).snd ?_
  rw [h2]; simp only [pull, neg_div]; rfl

variable {S}

/-- Every motion launched from the plane is one of the `Z p`. -/
theorem eq_Z {t₀ : ℝ} {z v : ℝ → ℝ} (h : Motion S.c t₀ z v) (hz : z 0 = 0) {p : Start}
    (h1 : p.1.1 = t₀) (h2 : p.1.2 = v 0) (s : ℝ) : z s = S.Z p s ∧ v s = S.W p s :=
  motion_unique h (h1 ▸ S.motion p) (r := 0) (by simp [hz]) (by simp [h2]) s

variable (S)

lemma motion_const_zero (t₀ : ℝ) : Motion S.c t₀ (fun _ => 0) (fun _ => 0) :=
  ⟨fun s => hasDerivAt_const s _, fun s => by simpa using hasDerivAt_const s (0 : ℝ)⟩

theorem launch : Launch S.Z S.W where
  zero := S.Z_zero
  pos p := by simpa using p.2
  deriv p := (S.motion p).dz
  contZ := continuous_snd.comp (S.force.continuous_pos.comp (by fun_prop :
    Continuous fun q : Start × ℝ => (((q.1.1.1, (0 : ℝ)), ((1 : ℝ), q.1.1.2)), q.2)))
  contW := continuous_snd.comp (S.force.continuous_vel.comp (by fun_prop :
    Continuous fun q : Start × ℝ => (((q.1.1.1, (0 : ℝ)), ((1 : ℝ), q.1.1.2)), q.2)))
  transversal p s hz hw := by
    have h := motion_unique (S.motion p) (S.motion_const_zero p.1.1) (r := s) hz hw 0
    have := p.2
    simp only [W_zero] at h
    linarith [h.2]

end System

end ThreeBody.Sitnikov

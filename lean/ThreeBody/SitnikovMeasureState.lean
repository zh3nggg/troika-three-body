import ThreeBody.SitnikovFlow

/-!
# The motion as a flow of the plane of states

`S.state d x s` is the state (height, speed) at the date `d + s` of the motion whose state at the
date `d` is `x`.  It is jointly continuous, satisfies the cocycle identity, and is Lipschitz in
`x` with an exponential constant.
-/

open Set Filter Topology Real
open scoped NNReal

namespace ThreeBody.Sitnikov

namespace System

variable (S : System)

/-- State (height, speed) at the date `d + s` of the motion whose state at the date `d` is `x`. -/
noncomputable def state (d : ℝ) (x : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  ((S.force.pos ((d, x.1), (1, x.2)) s).2, (S.force.vel ((d, x.1), (1, x.2)) s).2)

@[simp] lemma state_zero (d : ℝ) (x : ℝ × ℝ) : S.state d x 0 = x := by simp [state]

lemma Z_eq_state (p : Start) (s : ℝ) : S.Z p s = (S.state p.1.1 (0, p.1.2) s).1 := rfl

lemma W_eq_state (p : Start) (s : ℝ) : S.W p s = (S.state p.1.1 (0, p.1.2) s).2 := rfl

lemma state_start (p : Start) (s : ℝ) : S.state p.1.1 (0, p.1.2) s = (S.Z p s, S.W p s) := rfl

theorem motion_state (d : ℝ) (x : ℝ × ℝ) :
    Motion S.c d (fun s => (S.state d x s).1) (fun s => (S.state d x s).2) := by
  set q : (ℝ × ℝ) × (ℝ × ℝ) := ((d, x.1), (1, x.2)) with hq
  have hN := S.force.newton q
  have h1 : ∀ s, (S.force.vel q s).1 = 1 := fun s => by
    have hd : ∀ t, HasDerivAt (fun t => (S.force.vel q t).1) 0 t := fun t => (hN.dv t).fst
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
    simpa [q] using this
  have h2 : ∀ s, (S.force.pos q s).1 = d + s := fun s => by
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

/-- Every motion is given by the flow of states. -/
lemma state_eq_of_motion {d : ℝ} {z v : ℝ → ℝ} (h : Motion S.c d z v) (s : ℝ) :
    S.state d (z 0, v 0) s = (z s, v s) := by
  have := motion_unique (S.motion_state d (z 0, v 0)) h (r := 0) (by simp) (by simp) s
  exact Prod.ext this.1 this.2

variable (S)

/-- The motion with state `y` at the date `d + s`, seen from the date `d`. -/
lemma motion_shift {d : ℝ} {z v : ℝ → ℝ} (h : Motion S.c d z v) (s : ℝ) :
    Motion S.c (d + s) (fun t => z (s + t)) (fun t => v (s + t)) := by
  refine ⟨fun t => (h.dz (s + t)).comp_const_add s t, fun t => ?_⟩
  refine ((h.dv (s + t)).comp_const_add s t).congr_deriv ?_
  rw [add_assoc]

/-- **The cocycle identity.** -/
lemma state_add (d : ℝ) (x : ℝ × ℝ) (s t : ℝ) :
    S.state d x (s + t) = S.state (d + s) (S.state d x s) t := by
  have h := state_eq_of_motion (S.motion_shift (S.motion_state d x) s) t
  simp only [add_zero, Prod.mk.eta] at h
  exact h.symm

lemma state_neg (d : ℝ) (x : ℝ × ℝ) (s : ℝ) :
    S.state (d + s) (S.state d x s) (-s) = x := by
  rw [← state_add]; simp

lemma state_neg' (d : ℝ) (x : ℝ × ℝ) (s : ℝ) :
    S.state d (S.state (d + s) x (-s)) s = x := by
  have := S.state_add (d + s) x (-s) s
  simp only [neg_add_cancel, state_zero, add_neg_cancel_right] at this
  exact this.symm

theorem continuous_state : Continuous fun q : (ℝ × (ℝ × ℝ)) × ℝ => S.state q.1.1 q.1.2 q.2 := by
  have h : Continuous fun q : (ℝ × (ℝ × ℝ)) × ℝ =>
      ((((q.1.1, q.1.2.1), ((1 : ℝ), q.1.2.2)), q.2) : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) := by fun_prop
  exact (continuous_snd.comp (S.force.continuous_pos.comp h)).prodMk
    (continuous_snd.comp (S.force.continuous_vel.comp h))

lemma continuous_state_left (d s : ℝ) : Continuous fun x => S.state d x s :=
  S.continuous_state.comp (by fun_prop : Continuous fun x : ℝ × ℝ => ((d, x), s))

lemma continuous_state_right (d : ℝ) (x : ℝ × ℝ) : Continuous (S.state d x) :=
  S.continuous_state.comp (by fun_prop : Continuous fun s : ℝ => ((d, x), s))

/-- The growth rate of the distance of two motions. -/
noncomputable def rate : ℝ := ((max 1 S.force.K : ℝ≥0) : ℝ)

lemma rate_pos : 0 < S.rate := by
  have h : (1 : ℝ≥0) ≤ max 1 S.force.K := le_max_left _ _
  have : (1 : ℝ) ≤ S.rate := by unfold rate; exact_mod_cast h
  linarith

lemma dist_state_le (d : ℝ) (x y : ℝ × ℝ) (s : ℝ) :
    dist (S.state d x s) (S.state d y s) ≤ dist x y * exp (S.rate * |s|) := by
  have h := Newton.dist_le S.force.lip (S.force.newton ((d, x.1), (1, x.2)))
    (S.force.newton ((d, y.1), (1, y.2))) s
  simp only [Force.pos_zero, Force.vel_zero] at h
  have h1 : dist ((((d, x.1), (1, x.2)) : (ℝ × ℝ) × (ℝ × ℝ))) ((d, y.1), (1, y.2)) = dist x y := by
    simp [Prod.dist_eq]
  rw [h1] at h
  refine le_trans ?_ h
  simp only [state, Prod.dist_eq]
  exact max_le_max (le_max_right _ _) (le_max_right _ _)

end System

end ThreeBody.Sitnikov

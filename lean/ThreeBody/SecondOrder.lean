import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# Newton's equation `x'' = G x` with a bounded Lipschitz force

Existence for all times, uniqueness, and continuous dependence on the initial state.
mathlib has the local theorem; the global statement for second order equations is proved here.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace ThreeBody

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `x` solves `x'' = G x` for all times, with velocity `v`. -/
structure Newton (G : V → V) (x v : ℝ → V) : Prop where
  dx : ∀ t, HasDerivAt x (v t) t
  dv : ∀ t, HasDerivAt v (G (x t)) t

/-- The vector field on the space of states `(x, v)`. -/
def phaseField (G : V → V) (p : V × V) : V × V := (p.2, G p.1)

omit [NormedSpace ℝ V] in
lemma lipschitz_phaseField {G : V → V} {K : ℝ≥0} (hG : LipschitzWith K G) :
    LipschitzWith (max 1 K) (phaseField G) := by
  have h := (LipschitzWith.prod_snd (α := V) (β := V)).prodMk
    (hG.comp (LipschitzWith.prod_fst (α := V) (β := V)))
  rw [mul_one] at h
  exact h

namespace Newton

variable {G : V → V} {K : ℝ≥0} {x v x₁ v₁ x₂ v₂ : ℝ → V}

lemma pair (h : Newton G x v) (t : ℝ) :
    HasDerivAt (fun s => (x s, v s)) (phaseField G (x t, v t)) t :=
  (h.dx t).prodMk (h.dv t)

lemma shift (h : Newton G x v) (c : ℝ) :
    Newton G (fun t => x (c + t)) (fun t => v (c + t)) where
  dx t := (h.dx (c + t)).comp_const_add c t
  dv t := (h.dv (c + t)).comp_const_add c t

lemma reverse (h : Newton G x v) : Newton G (fun t => x (-t)) (fun t => -v (-t)) where
  dx t := ((h.dx (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
  dv t := ((h.dv (-t)).scomp t (hasDerivAt_neg t)).neg.congr_deriv (by simp)

lemma dist_le_of_nonneg (hG : LipschitzWith K G) (h₁ : Newton G x₁ v₁) (h₂ : Newton G x₂ v₂)
    {t : ℝ} (ht : 0 ≤ t) : dist (x₁ t, v₁ t) (x₂ t, v₂ t) ≤
      dist (x₁ 0, v₁ 0) (x₂ 0, v₂ 0) * Real.exp ((max 1 K : ℝ≥0) * t) := by
  have := dist_le_of_trajectories_ODE (v := fun _ => phaseField G) (K := max 1 K)
    (f := fun s => (x₁ s, v₁ s)) (g := fun s => (x₂ s, v₂ s)) (a := 0) (b := t)
    (fun _ => lipschitz_phaseField hG)
    (fun s _ => (h₁.pair s).continuousAt.continuousWithinAt)
    (fun s _ => (h₁.pair s).hasDerivWithinAt)
    (fun s _ => (h₂.pair s).continuousAt.continuousWithinAt)
    (fun s _ => (h₂.pair s).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩
  simpa using this

/-- Two solutions separate at most exponentially, in both time directions. -/
theorem dist_le (hG : LipschitzWith K G) (h₁ : Newton G x₁ v₁) (h₂ : Newton G x₂ v₂) (t : ℝ) :
    dist (x₁ t, v₁ t) (x₂ t, v₂ t) ≤
      dist (x₁ 0, v₁ 0) (x₂ 0, v₂ 0) * Real.exp ((max 1 K : ℝ≥0) * |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact dist_le_of_nonneg hG h₁ h₂ ht
  · rw [abs_of_nonpos ht]
    have := dist_le_of_nonneg hG h₁.reverse h₂.reverse (t := -t) (by linarith)
    simpa [Prod.dist_eq, dist_neg_neg] using this

/-- Uniqueness: solutions with the same state at one time coincide. -/
theorem unique (hG : LipschitzWith K G) (h₁ : Newton G x₁ v₁) (h₂ : Newton G x₂ v₂) {t₀ : ℝ}
    (hx : x₁ t₀ = x₂ t₀) (hv : v₁ t₀ = v₂ t₀) (t : ℝ) : x₁ t = x₂ t ∧ v₁ t = v₂ t := by
  have h := dist_le hG (h₁.shift t₀) (h₂.shift t₀) (t - t₀)
  simp only [add_zero, hx, hv, dist_self, zero_mul, add_sub_cancel] at h
  have h' := dist_le_zero.mp h
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

end Newton

/-- Existence on a bounded interval of any length.  Rescaling the position makes the
Picard--Lindelöf ball invariant however long the interval is. -/
lemma exists_newton_Ioo [CompleteSpace V] {G : V → V} {K : ℝ≥0} (hG : LipschitzWith K G) {B : ℝ}
    (hB : ∀ x, ‖G x‖ ≤ B) (x₀ v₀ : V) {T : ℝ} (hT : 0 < T) :
    ∃ x v : ℝ → V, x 0 = x₀ ∧ v 0 = v₀ ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt x (v t) t ∧ HasDerivAt v (G (x t)) t := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set ε : ℝ := 1 / (2 * T) with hε
  have hε0 : 0 < ε := by positivity
  set a : ℝ := max ‖v₀‖ (B * T) with ha
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (le_max_left _ _)
  set L : ℝ := max (ε * (‖v₀‖ + a)) B with hL
  have hL0 : 0 ≤ L := hB0.trans (le_max_right _ _)
  let f : V × V → V × V := fun p => (ε • p.2, G (ε⁻¹ • p.1))
  have hf : LipschitzWith (max (‖ε‖₊ * 1) (K * (‖ε⁻¹‖₊ * 1))) f :=
    ((lipschitzWith_smul ε).comp LipschitzWith.prod_snd).prodMk
      (hG.comp ((lipschitzWith_smul ε⁻¹).comp LipschitzWith.prod_fst))
  have hPL : IsPicardLindelof (fun _ => f) (tmin := -T) (tmax := T) ⟨0, by constructor <;> linarith⟩
      (ε • x₀, v₀) ⟨a, ha0⟩ 0 ⟨L, hL0⟩ (max (‖ε‖₊ * 1) (K * (‖ε⁻¹‖₊ * 1))) := by
    refine .of_time_independent (fun p hp => ?_) hf.lipschitzOnWith ?_
    · have hp2 : ‖p.2 - v₀‖ ≤ a := by
        have h1 : dist p.2 v₀ ≤ dist p (ε • x₀, v₀) := by
          rw [Prod.dist_eq]; exact le_max_right _ _
        rw [← dist_eq_norm]; exact h1.trans hp
      have hp3 : ‖p.2‖ ≤ ‖v₀‖ + a := by
        calc ‖p.2‖ = ‖v₀ + (p.2 - v₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖v₀‖ + a := (norm_add_le _ _).trans (by linarith)
      refine norm_prod_le_iff.mpr ⟨?_, (hB _).trans (le_max_right _ _)⟩
      show ‖ε • p.2‖ ≤ L
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
      exact (mul_le_mul_of_nonneg_left hp3 hε0.le).trans (le_max_left _ _)
    · have h1 : L * T ≤ a := by
        rw [hL, max_mul_of_nonneg _ _ hT.le]
        refine max_le ?_ (le_max_right _ _)
        have h2 : ε * T = 1 / 2 := by rw [hε]; field_simp
        have h3 : ‖v₀‖ ≤ a := le_max_left _ _
        calc ε * (‖v₀‖ + a) * T = (ε * T) * (‖v₀‖ + a) := by ring
          _ ≤ a := by rw [h2]; linarith
      show L * max (T - 0) (0 - -T) ≤ a - 0
      simpa using h1
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨fun t => ε⁻¹ • (α t).1, fun t => (α t).2, ?_, ?_, fun t ht => ?_⟩
  · have : α 0 = (ε • x₀, v₀) := hα0
    simp only [this, smul_smul, inv_mul_cancel₀ hε0.ne', one_smul]
  · have : α 0 = (ε • x₀, v₀) := hα0
    simp only [this]
  · have h1 : HasDerivAt α (f (α t)) t :=
      (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    refine ⟨?_, h1.snd⟩
    have h2 : HasDerivAt (fun s => (α s).1) (ε • (α t).2) t := h1.fst
    refine (h2.const_smul ε⁻¹).congr_deriv ?_
    rw [smul_smul, inv_mul_cancel₀ hε0.ne', one_smul]

/-- **Global existence** for Newton's equation with a bounded Lipschitz force. -/
theorem exists_newton [CompleteSpace V] {G : V → V} {K : ℝ≥0} (hG : LipschitzWith K G) {B : ℝ}
    (hB : ∀ x, ‖G x‖ ≤ B) (x₀ v₀ : V) :
    ∃ x v : ℝ → V, Newton G x v ∧ x 0 = x₀ ∧ v 0 = v₀ := by
  have hloc (n : ℕ) := exists_newton_Ioo hG hB x₀ v₀ (T := n + 1) (by positivity)
  choose X W hX hW hd using hloc
  have agree : ∀ n m : ℕ, ∀ t : ℝ, |t| < n + 1 → |t| < m + 1 → X n t = X m t ∧ W n t = W m t := by
    have aux : ∀ n m : ℕ, n ≤ m → ∀ t : ℝ, |t| < n + 1 → X n t = X m t ∧ W n t = W m t := by
      intro n m hnm t ht
      have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
      have key := ODE_solution_unique_of_mem_Ioo (v := fun _ => phaseField G) (K := max 1 K)
        (s := fun _ => univ) (f := fun s => (X n s, W n s)) (g := fun s => (X m s, W m s))
        (a := -((n : ℝ) + 1)) (b := n + 1) (t₀ := 0)
        (fun _ _ => (lipschitz_phaseField hG).lipschitzOnWith)
        ⟨by linarith [n.cast_nonneg (α := ℝ)], by positivity⟩
        (fun s hs => ⟨(hd n s hs).1.prodMk (hd n s hs).2, trivial⟩)
        (fun s hs => ?_) (by simp [hX, hW])
      · have h1 := key (abs_lt.mp ht)
        exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
      · have hs' : s ∈ Ioo (-((m : ℝ) + 1)) (m + 1) :=
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨(hd m s hs').1.prodMk (hd m s hs').2, trivial⟩
    intro n m t hn hm
    rcases le_total n m with h | h
    · exact aux n m h t hn
    · have := aux m n h t hm
      exact ⟨this.1.symm, this.2.symm⟩
  have hN (t : ℝ) : |t| < (⌈|t|⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil |t|]
  have hev (t : ℝ) : ∀ᶠ s in 𝓝 t, X ⌈|s|⌉₊ s = X ⌈|t|⌉₊ s ∧ W ⌈|s|⌉₊ s = W ⌈|t|⌉₊ s := by
    filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds (hN t))] with s hs
    exact agree _ _ s (hN s) hs
  refine ⟨fun t => X ⌈|t|⌉₊ t, fun t => W ⌈|t|⌉₊ t, ⟨fun t => ?_, fun t => ?_⟩, by simp [hX],
    by simp [hW]⟩
  · exact (hd _ t (abs_lt.mp (hN t))).1.congr_of_eventuallyEq ((hev t).mono fun s hs => hs.1)
  · exact (hd _ t (abs_lt.mp (hN t))).2.congr_of_eventuallyEq ((hev t).mono fun s hs => hs.2)

/-- A bounded Lipschitz force. -/
structure Force (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  G : V → V
  K : ℝ≥0
  B : ℝ
  lip : LipschitzWith K G
  bdd : ∀ x, ‖G x‖ ≤ B

namespace Force

variable [CompleteSpace V] (F : Force V)

/-- Position at time `t` of the solution with initial state `p`. -/
noncomputable def pos (p : V × V) : ℝ → V := (exists_newton F.lip F.bdd p.1 p.2).choose

/-- Velocity at time `t` of the solution with initial state `p`. -/
noncomputable def vel (p : V × V) : ℝ → V :=
  (exists_newton F.lip F.bdd p.1 p.2).choose_spec.choose

lemma newton (p : V × V) : Newton F.G (F.pos p) (F.vel p) :=
  (exists_newton F.lip F.bdd p.1 p.2).choose_spec.choose_spec.1

@[simp] lemma pos_zero (p : V × V) : F.pos p 0 = p.1 :=
  (exists_newton F.lip F.bdd p.1 p.2).choose_spec.choose_spec.2.1

@[simp] lemma vel_zero (p : V × V) : F.vel p 0 = p.2 :=
  (exists_newton F.lip F.bdd p.1 p.2).choose_spec.choose_spec.2.2

lemma eq_flow {x v : ℝ → V} (h : Newton F.G x v) (t : ℝ) :
    x t = F.pos (x 0, v 0) t ∧ v t = F.vel (x 0, v 0) t :=
  h.unique F.lip (F.newton _) (t₀ := 0) (by simp) (by simp) t

/-- The flow is jointly continuous in the initial state and in time. -/
theorem continuous_flow : Continuous fun q : (V × V) × ℝ => (F.pos q.1 q.2, F.vel q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, t⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun q : (V × V) × ℝ => dist q.1 p * Real.exp ((max 1 F.K : ℝ≥0) * |q.2|)
      + dist (F.pos p q.2, F.vel p q.2) (F.pos p t, F.vel p t)) (𝓝 (p, t)) (𝓝 0) := by
    have hc : Continuous fun s => (F.pos p s, F.vel p s) :=
      continuous_iff_continuousAt.mpr fun s => ((F.newton p).pair s).continuousAt
    have : Continuous fun q : (V × V) × ℝ =>
        dist q.1 p * Real.exp ((max 1 F.K : ℝ≥0) * |q.2|)
          + dist (F.pos p q.2, F.vel p q.2) (F.pos p t, F.vel p t) :=
      ((continuous_fst.dist continuous_const).mul (by fun_prop)).add
        ((hc.comp continuous_snd).dist continuous_const)
    simpa using this.tendsto (p, t)
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h1
  refine (dist_triangle _ (F.pos p q.2, F.vel p q.2) _).trans (add_le_add_left ?_ _)
  simpa using (F.newton q.1).dist_le F.lip (F.newton p) q.2

lemma continuous_pos : Continuous fun q : (V × V) × ℝ => F.pos q.1 q.2 :=
  continuous_fst.comp F.continuous_flow

lemma continuous_vel : Continuous fun q : (V × V) × ℝ => F.vel q.1 q.2 :=
  continuous_snd.comp F.continuous_flow

end Force

end ThreeBody

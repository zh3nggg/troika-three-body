import ThreeBody.StarVelocity.Circle
/-! The velocity of a star along the line of sight fixes the planets, one signal for each class. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity

/-- Signals of planets along one direction. `X` and `Y` are the amplitudes: the star is displaced by minus
`X (cos E - e) + Y sin E`. No two signals have the same period, eccentricity and phase, and none is zero.
For a circular orbit the phase is contained in the amplitudes, and we put `T = 0`. -/
structure Signals (ι : Type*) where
  (n e T X Y : ι → ℝ)
  E : ι → ℝ → ℝ
  hn : ∀ i, 0 < n i
  h0 : ∀ i, 0 ≤ e i
  h1 : ∀ i, e i < 1
  hT : ∀ i, e i = 0 → T i = 0
  hE : ∀ i t, E i t - e i * sin (E i t) = n i * (t - T i)
  alone : ∀ i j, Same n e T i j → i = j
  seen : ∀ i, X i ≠ 0 ∨ Y i ≠ 0

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

noncomputable def Signals.place (S : Signals ι₁) (t : ℝ) : ℝ :=
  ∑ i, (S.X i * (cos (S.E i t) - S.e i) + S.Y i * sin (S.E i t))
/-- its derivative, see `hasDeriv` -/
noncomputable def Signals.velocity (S : Signals ι₁) (t : ℝ) : ℝ :=
  ∑ i, S.n i * (-S.X i * sin (S.E i t) + S.Y i * cos (S.E i t)) / (1 - S.e i * cos (S.E i t))

lemma den_pos {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (x : ℝ) : 0 < 1 - e * cos x := by
  nlinarith [cos_le_one x]

lemma E_deriv {n e T : ℝ} (hn : 0 < n) (h0 : 0 ≤ e) (h1 : e < 1) {E : ℝ → ℝ}
    (hE : ∀ t, E t - e * sin (E t) = n * (t - T)) (t : ℝ) : HasDerivAt E (n / (1 - e * cos (E t))) t := by
  have hd := den_pos h0 h1 (E t)
  have hc : ContinuousAt E t := by
    rcases h0.eq_or_lt with q | q
    · have : E = fun t => n * (t - T) := by
        funext t; have := hE t; rw [← q] at this; linarith
      rw [this]; fun_prop
    · have := (E_analytic q h1 hn hE t).continuousAt
      have h2 := Complex.continuous_re.continuousAt.comp this
      exact h2
  have hf : HasDerivAt (fun x => (x - e * sin x) / n + T) ((1 - e * cos (E t)) / n) (E t) :=
    (((hasDerivAt_id _).sub ((hasDerivAt_sin _).const_mul e)).div_const n).add_const T
  have := HasDerivAt.of_local_left_inverse hc hf (by positivity)
    (Eventually.of_forall fun y => by rw [hE]; field_simp; ring)
  rwa [inv_div] at this

lemma Signals.hasDeriv (S : Signals ι₁) (t : ℝ) : HasDerivAt S.place (S.velocity t) t := by
  unfold Signals.place Signals.velocity
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := E_deriv (S.hn i) (S.h0 i) (S.h1 i) (S.hE i) t
  have := ((h.cos.sub_const (S.e i)).const_mul (S.X i)).add (h.sin.const_mul (S.Y i))
  refine this.congr_deriv ?_
  ring

/-- sums over classes, with circles -/
theorem class_all {ι : Type*} [Fintype ι] [DecidableEq ι] (n e T X Y : ι → ℝ) (E : ι → ℝ → ℝ)
    (hn : ∀ i, 0 < n i) (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i < 1) (hT : ∀ i, e i = 0 → T i = 0)
    (hE : ∀ i t, E i t - e i * sin (E i t) = n i * (t - T i)) [DecidableRel (Same n e T)]
    (p : Polynomial ℂ) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ((∑ i, (X i * cos (E i t) + Y i * sin (E i t)) : ℝ) : ℂ) = p.eval (t : ℂ)) (j : ι) :
    ∑ i with Same n e T i j, X i = 0 ∧ ∑ i with Same n e T i j, Y i = 0 := by
  let _ := same_setoid n e T
  set ρ : ι → ι := fun i => (⟦i⟧ : Quotient (same_setoid n e T)).out with hρ
  have hρs : ∀ i, Same n e T (ρ i) i := fun i => Quotient.mk_out i
  have hρe : ∀ i j, ρ i = ρ j ↔ Same n e T i j := fun i j => by
    constructor
    · intro q; exact Quotient.exact (Quotient.out_injective q)
    · intro q; exact congrArg Quotient.out (Quotient.sound q)
  have hmono : ∀ i, StrictMono fun x : ℝ => x - e i * sin x := fun i => by
    rcases (h0 i).eq_or_lt with q | q
    · rw [← q]; simp only [zero_mul, sub_zero]; exact strictMono_id
    · exact kmono q (h1 i)
  have hcs : ∀ i t, cos (E i t) = cos (E (ρ i) t) ∧ sin (E i t) = sin (E (ρ i) t) := by
    intro i t
    obtain ⟨q1, q2, k, q3⟩ := hρs i
    have : E (ρ i) t = E i t + k * (2 * π) := by
      apply (hmono i).injective
      simp only
      rw [sin_add_int_mul_two_pi]
      have r1 := hE (ρ i) t
      rw [q1, q2] at r1
      have r2 := hE i t
      linarith
    rw [this, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]; exact ⟨rfl, rfl⟩
  have hm : ∀ i ∈ (Finset.univ : Finset ι), ρ i ∈ Finset.univ.image ρ := fun i hi => Finset.mem_image_of_mem _ hi
  have main := independent_all (Finset.univ.image ρ) n e T (fun q => ∑ i with ρ i = q, X i)
    (fun q => ∑ i with ρ i = q, Y i) E (fun i _ => hn i) (fun i _ => h0 i) (fun i _ => h1 i) (fun i _ => hT i)
    (fun i _ => hE i) (by
      intro i hi l hl hil q1 q2 k q3
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl
      apply hil
      have t1 : Same n e T (ρ i') (ρ l') := ⟨q1, q2, k, q3⟩
      have t2 : Same n e T i' l' :=
        (same_setoid n e T).trans ((same_setoid n e T).symm (hρs i')) ((same_setoid n e T).trans t1 (hρs l'))
      exact (hρe _ _).2 t2) p hab (by
      intro t ht
      rw [← h t ht]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(hcs i t).1, (hcs i t).2, (Finset.mem_filter.1 hi).2])
  have := main (ρ j) (hm j (Finset.mem_univ j))
  have hfil : (Finset.univ.filter fun i => ρ i = ρ j) = Finset.univ.filter fun i => Same n e T i j := by
    ext i; simp [hρe]
  simpa only [hfil] using this

def Match (S₁ : Signals ι₁) (S₂ : Signals ι₂) (i : ι₁) (j : ι₂) : Prop :=
  S₁.n i = S₂.n j ∧ S₁.e i = S₂.e j ∧ (∃ k : ℤ, S₂.n j * (S₂.T j - S₁.T i) = 2 * π * k) ∧
    S₁.X i = S₂.X j ∧ S₁.Y i = S₂.Y j

lemma partner (S₁ : Signals ι₁) (S₂ : Signals ι₂) {a b : ℝ} (hab : a < b) (p : Polynomial ℂ)
    (h : ∀ t ∈ Ioo a b, ((S₁.place t - S₂.place t : ℝ) : ℂ) = p.eval (t : ℂ)) (i : ι₁) : ∃ j, Match S₁ S₂ i j := by
  classical
  set C : ℝ := ∑ i, S₁.X i * S₁.e i - ∑ i, S₂.X i * S₂.e i
  have key := class_all (ι := ι₁ ⊕ ι₂) (Sum.elim S₁.n S₂.n) (Sum.elim S₁.e S₂.e) (Sum.elim S₁.T S₂.T)
    (Sum.elim S₁.X fun j => -S₂.X j) (Sum.elim S₁.Y fun j => -S₂.Y j) (Sum.elim S₁.E S₂.E)
    (by rintro (i | i); exacts [S₁.hn i, S₂.hn i]) (by rintro (i | i); exacts [S₁.h0 i, S₂.h0 i])
    (by rintro (i | i); exacts [S₁.h1 i, S₂.h1 i]) (by rintro (i | i); exacts [S₁.hT i, S₂.hT i])
    (by rintro (i | i); exacts [S₁.hE i, S₂.hE i]) (p + Polynomial.C (C : ℂ)) hab (by
      intro t ht
      rw [Polynomial.eval_add, Polynomial.eval_C, ← h t ht, ← Complex.ofReal_add]
      congr 1
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Signals.place, C, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
      ring) (Sum.inl i)
  simp only [Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at key
  have s1 : ∀ i', Same (Sum.elim S₁.n S₂.n) (Sum.elim S₁.e S₂.e) (Sum.elim S₁.T S₂.T) (Sum.inl i') (Sum.inl i) ↔ i' = i :=
    fun i' => ⟨fun q => S₁.alone i' i q, fun q => by rw [q]; exact ⟨rfl, rfl, 0, by simp⟩⟩
  simp only [s1, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  have hex : ∃ j, Same (Sum.elim S₁.n S₂.n) (Sum.elim S₁.e S₂.e) (Sum.elim S₁.T S₂.T) (Sum.inr j) (Sum.inl i) := by
    by_contra hh
    push Not at hh
    simp only [hh, ite_false, Finset.sum_const_zero, add_zero] at key
    exact (S₁.seen i).elim (fun q => q key.1) (fun q => q key.2)
  obtain ⟨j, hj⟩ := hex
  have hs := (same_setoid _ _ _).symm hj
  have s2 : ∀ j', Same (Sum.elim S₁.n S₂.n) (Sum.elim S₁.e S₂.e) (Sum.elim S₁.T S₂.T) (Sum.inr j') (Sum.inl i) ↔ j' = j := by
    intro j'
    constructor
    · intro q
      exact S₂.alone j' j ((same_setoid (Sum.elim S₁.n S₂.n) (Sum.elim S₁.e S₂.e) (Sum.elim S₁.T S₂.T)).trans q hs)
    · intro q; rw [q]; exact hj
  simp only [s2, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  exact ⟨j, hs.1, hs.2.1, hs.2.2, by linarith [key.1], by linarith [key.2]⟩

lemma antideriv (q : Polynomial ℝ) : ∃ p : Polynomial ℝ, p.derivative = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, Polynomial.derivative_add⟩
  | monomial k a =>
    refine ⟨Polynomial.monomial (k + 1) (a / (k + 1)), ?_⟩
    rw [Polynomial.derivative_monomial]
    congr 1
    push_cast
    field_simp

/-- **The velocity fixes the planets.** If two sets of signals give the same velocity on an interval, up to a
polynomial in time, there is a bijection between them that keeps the period, the eccentricity, the time of
pericentre up to a period, and both amplitudes. -/
theorem velocity_fixes (S₁ : Signals ι₁) (S₂ : Signals ι₂) {a b : ℝ} (hab : a < b) (q : Polynomial ℝ)
    (h : ∀ t ∈ Ioo a b, S₁.velocity t = S₂.velocity t + q.eval t) :
    ∃ f : ι₁ ≃ ι₂, ∀ i, Match S₁ S₂ i (f i) := by
  obtain ⟨p, hp⟩ := antideriv q
  have hder : ∀ t, HasDerivAt (fun t => S₁.place t - S₂.place t - p.eval t)
      (S₁.velocity t - S₂.velocity t - q.eval t) t := fun t => by
    rw [← hp]; exact ((S₁.hasDeriv t).sub (S₂.hasDeriv t)).sub (p.hasDerivAt t)
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (𝕜 := ℝ) isPreconnected_Ioo
    (f := fun t => S₁.place t - S₂.place t - p.eval t) (s := Ioo a b)
    (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hder t).deriv, h t ht]; simp)
  have hev : ∀ (r : Polynomial ℝ) (t : ℝ), (r.map Complex.ofRealHom).eval (t : ℂ) = ((r.eval t : ℝ) : ℂ) :=
    fun r t => by rw [← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply]; rfl
  have e1 : ∀ t ∈ Ioo a b, ((S₁.place t - S₂.place t : ℝ) : ℂ) = ((p + Polynomial.C c).map Complex.ofRealHom).eval (t : ℂ) :=
    fun t ht => by
      rw [hev]; congr 1
      have := hc t ht
      simp only [Polynomial.eval_add, Polynomial.eval_C] at this ⊢
      linarith
  have e2 : ∀ t ∈ Ioo a b, ((S₂.place t - S₁.place t : ℝ) : ℂ) = ((-(p + Polynomial.C c)).map Complex.ofRealHom).eval (t : ℂ) :=
    fun t ht => by
      rw [hev]; congr 1
      have := hc t ht
      simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_C] at this ⊢
      linarith
  choose f hf using partner S₁ S₂ hab _ e1
  choose g hg using partner S₂ S₁ hab _ e2
  have symm : ∀ {i j}, Match S₂ S₁ j i → Match S₁ S₂ i j := by
    rintro i j ⟨q1, q2, ⟨k, q3⟩, q4, q5⟩
    refine ⟨q1.symm, q2.symm, ⟨-k, ?_⟩, q4.symm, q5.symm⟩
    rw [q1]; push_cast; linarith
  have i1 : ∀ {i i' j}, Match S₁ S₂ i j → Match S₁ S₂ i' j → i = i' := by
    rintro i i' j ⟨q1, q2, ⟨k, q3⟩, -⟩ ⟨p1, p2, ⟨l, p3⟩, -⟩
    refine S₁.alone i i' ⟨q1.trans p1.symm, q2.trans p2.symm, k - l, ?_⟩
    rw [p1]; push_cast; linarith
  have i2 : ∀ {i j j'}, Match S₁ S₂ i j → Match S₁ S₂ i j' → j = j' := by
    rintro i j j' ⟨q1, q2, ⟨k, q3⟩, -⟩ ⟨p1, p2, ⟨l, p3⟩, -⟩
    refine S₂.alone j j' ⟨q1.symm.trans p1, q2.symm.trans p2, l - k, ?_⟩
    rw [← q1, p1] at q3; push_cast; linarith
  exact ⟨⟨f, g, fun i => i1 (symm (hg (f i))) (hf i), fun j => i2 (hf (g j)) (symm (hg j))⟩, hf⟩

end ThreeBody.StarVelocity

import ThreeBody.StarVelocity.Main
/-! Uniqueness: the motion of the star fixes the planets. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity

/-- A system of planets on Kepler ellipses, no two of which have the same period, eccentricity and phase. -/
structure Sys (ι κ : Type*) [Fintype κ] where
  (μ A n e T : ι → ℝ)
  (P Q : ι → κ → ℝ)
  E : ι → ℝ → ℝ
  hμ : ∀ i, 0 < μ i
  hA : ∀ i, 0 < A i
  hn : ∀ i, 0 < n i
  kepler3 : ∀ i, n i ^ 2 * A i ^ 3 = 1
  h0 : ∀ i, 0 < e i
  h1 : ∀ i, e i < 1
  hE : ∀ i t, E i t - e i * sin (E i t) = n i * (t - T i)
  hP : ∀ i, ∑ c, P i c ^ 2 = 1
  hQ : ∀ i, ∑ c, Q i c ^ 2 = 1
  alone : ∀ i j, Same n e T i j → i = j

variable {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]

/-- place of the planet, and minus the displacement of the star to first order -/
noncomputable def Sys.place (S : Sys ι₁ κ) (i : ι₁) (t : ℝ) : κ → ℝ :=
  pos (S.A i) (S.e i) (S.P i) (S.Q i) (S.E i t)
noncomputable def Sys.star (S : Sys ι₁ κ) (t : ℝ) (c : κ) : ℝ := ∑ i, S.μ i * S.place i t c

def Rel (S₁ : Sys ι₁ κ) (S₂ : Sys ι₂ κ) (i : ι₁) (j : ι₂) : Prop :=
  S₁.n i = S₂.n j ∧ S₁.e i = S₂.e j ∧ (∃ k : ℤ, S₂.n j * (S₂.T j - S₁.T i) = 2 * π * k) ∧
    S₁.μ i = S₂.μ j ∧ S₁.P i = S₂.P j ∧ S₁.Q i = S₂.Q j

lemma scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q : κ → ℝ} (hp : ∑ c, p c ^ 2 = 1) (hq : ∑ c, q c ^ 2 = 1)
    (h : ∀ c, a * p c = b * q c) : a = b := by
  have : a ^ 2 * ∑ c, p c ^ 2 = b ^ 2 * ∑ c, q c ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_pow, ← mul_pow, h c]
  rw [hp, hq, mul_one, mul_one] at this
  exact (pow_left_inj₀ ha.le hb.le (by norm_num)).1 this

lemma half (S₁ : Sys ι₁ κ) (S₂ : Sys ι₂ κ) {a b : ℝ} (hab : a < b) (u v : κ → ℝ)
    (h : ∀ t ∈ Ioo a b, ∀ c, S₁.star t c = S₂.star t c + (u c + v c * t)) (i : ι₁) : ∃ j, Rel S₁ S₂ i j := by
  classical
  have key := class_sums (ι := ι₁ ⊕ ι₂) (κ := κ) (Sum.elim S₁.μ fun j => -S₂.μ j) (Sum.elim S₁.A S₂.A)
    (Sum.elim S₁.n S₂.n) (Sum.elim S₁.e S₂.e) (Sum.elim S₁.T S₂.T) (Sum.elim S₁.P S₂.P) (Sum.elim S₁.Q S₂.Q)
    (Sum.elim S₁.E S₂.E) (by rintro (i | i); exacts [S₁.hA i, S₂.hA i]) (by rintro (i | i); exacts [S₁.hn i, S₂.hn i])
    (by rintro (i | i); exacts [S₁.kepler3 i, S₂.kepler3 i]) (by rintro (i | i); exacts [S₁.h0 i, S₂.h0 i])
    (by rintro (i | i); exacts [S₁.h1 i, S₂.h1 i]) (by rintro (i | i); exacts [S₁.hE i, S₂.hE i])
    (G := fun c z => u c + v c * z) (fun c => by fun_prop) hab (by
      intro t ht c
      have := h t ht c
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      simp only [Sys.star, Sys.place] at this
      rw [this]; push_cast; ring) (Sum.inl i)
  simp only [Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at key
  have s1 : ∀ i', Same (Sum.elim S₁.n S₂.n) (Sum.elim S₁.e S₂.e) (Sum.elim S₁.T S₂.T) (Sum.inl i') (Sum.inl i) ↔ i' = i :=
    fun i' => ⟨fun q => S₁.alone i' i q, fun q => by rw [q]; exact ⟨rfl, rfl, 0, by simp⟩⟩
  simp only [s1, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  have hex : ∃ j, Same (Sum.elim S₁.n S₂.n) (Sum.elim S₁.e S₂.e) (Sum.elim S₁.T S₂.T) (Sum.inr j) (Sum.inl i) := by
    by_contra hh
    push Not at hh
    simp only [hh, if_false, Finset.sum_const_zero, add_zero] at key
    have : ∀ c, S₁.P i c = 0 := fun c => (mul_eq_zero.1 (key c).1).resolve_left (S₁.hμ i).ne'
    have h2 := S₁.hP i
    simp [this] at h2
  obtain ⟨j, hj⟩ := hex
  have s2 : ∀ j', Same (Sum.elim S₁.n S₂.n) (Sum.elim S₁.e S₂.e) (Sum.elim S₁.T S₂.T) (Sum.inr j') (Sum.inl i) ↔ j' = j := by
    intro j'
    constructor
    · intro q
      have := (same_setoid (Sum.elim S₁.n S₂.n) (Sum.elim S₁.e S₂.e) (Sum.elim S₁.T S₂.T)).trans q
        ((same_setoid _ _ _).symm hj)
      exact S₂.alone j' j this
    · intro q; rw [q]; exact hj
  simp only [s2, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  have hμ : S₁.μ i = S₂.μ j := scale (S₁.hμ i) (S₂.hμ j) (S₁.hP i) (S₂.hP j) fun c => by linarith [(key c).1]
  have hs := (same_setoid _ _ _).symm hj
  refine ⟨j, hs.1, hs.2.1, hs.2.2, hμ, ?_, ?_⟩
  · funext c
    have := (key c).1
    rw [hμ] at this
    exact mul_left_cancel₀ (S₂.hμ j).ne' (by linarith)
  · funext c
    have := (key c).2
    rw [hμ] at this
    exact mul_left_cancel₀ (S₂.hμ j).ne' (by linarith)

lemma rel_place {S₁ : Sys ι₁ κ} {S₂ : Sys ι₂ κ} {i : ι₁} {j : ι₂} (h : Rel S₁ S₂ i j) (t : ℝ) :
    S₁.place i t = S₂.place j t := by
  obtain ⟨q1, q2, ⟨k, q3⟩, -, q5, q6⟩ := h
  have hA : S₁.A i = S₂.A j := by
    have r1 := S₁.kepler3 i
    rw [q1] at r1
    exact (pow_left_inj₀ (S₁.hA i).le (S₂.hA j).le (by norm_num)).1
      (mul_left_cancel₀ (pow_pos (S₂.hn j) 2).ne' (r1.trans (S₂.kepler3 j).symm))
  have hEE : S₁.E i t = S₂.E j t + k * (2 * π) := by
    apply (kmono (S₂.h0 j) (S₂.h1 j)).injective
    simp only
    rw [sin_add_int_mul_two_pi]
    have r1 := S₁.hE i t
    rw [q1, q2] at r1
    have r2 := S₂.hE j t
    linarith
  unfold Sys.place pos
  rw [hA, q2, q5, q6, hEE, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- **Uniqueness.** If the star moves in the same way in two systems during some interval, apart from a uniform
motion, the systems have the same planets: a bijection keeps the mass and the place at every time. -/
theorem star_fixes_planets (S₁ : Sys ι₁ κ) (S₂ : Sys ι₂ κ) {a b : ℝ} (hab : a < b) (u v : κ → ℝ)
    (h : ∀ t ∈ Ioo a b, ∀ c, S₁.star t c = S₂.star t c + (u c + v c * t)) :
    ∃ f : ι₁ ≃ ι₂, ∀ i, S₁.μ i = S₂.μ (f i) ∧ ∀ t, S₁.place i t = S₂.place (f i) t := by
  choose f hf using half S₁ S₂ hab u v h
  choose g hg using half S₂ S₁ hab (fun c => -u c) (fun c => -v c) (fun t ht c => by rw [h t ht c]; ring)
  have symm : ∀ {i j}, Rel S₂ S₁ j i → Rel S₁ S₂ i j := by
    rintro i j ⟨q1, q2, ⟨k, q3⟩, q4, q5, q6⟩
    refine ⟨q1.symm, q2.symm, ⟨-k, ?_⟩, q4.symm, q5.symm, q6.symm⟩
    rw [q1]; push_cast; linarith
  have i1 : ∀ {i i' j}, Rel S₁ S₂ i j → Rel S₁ S₂ i' j → i = i' := by
    rintro i i' j ⟨q1, q2, ⟨k, q3⟩, -⟩ ⟨p1, p2, ⟨l, p3⟩, -⟩
    refine S₁.alone i i' ⟨q1.trans p1.symm, q2.trans p2.symm, k - l, ?_⟩
    rw [p1]; push_cast; linarith
  have i2 : ∀ {i j j'}, Rel S₁ S₂ i j → Rel S₁ S₂ i j' → j = j' := by
    rintro i j j' ⟨q1, q2, ⟨k, q3⟩, -⟩ ⟨p1, p2, ⟨l, p3⟩, -⟩
    refine S₂.alone j j' ⟨q1.symm.trans p1, q2.symm.trans p2, l - k, ?_⟩
    rw [← q1, p1] at q3; push_cast; linarith
  exact ⟨⟨f, g, fun i => i1 (symm (hg (f i))) (hf i), fun j => i2 (hf (g j)) (symm (hg j))⟩,
    fun i => ⟨(hf i).2.2.2.1, rel_place (hf i)⟩⟩

end ThreeBody.StarVelocity

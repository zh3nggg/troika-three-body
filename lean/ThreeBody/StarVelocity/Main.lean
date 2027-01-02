import ThreeBody.StarVelocity.Final
/-! Theorem 1: the motion of the star fixes every class of planets. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity

/-- Planets of different classes. No combination of their positions equals an entire function on an interval,
unless all its coefficients vanish. -/
theorem independent {ι : Type*} (s : Finset ι) (n e T α β : ι → ℝ) (E : ι → ℝ → ℝ)
    (hn : ∀ i ∈ s, 0 < n i) (h0 : ∀ i ∈ s, 0 < e i) (h1 : ∀ i ∈ s, e i < 1)
    (hE : ∀ i ∈ s, ∀ t, E i t - e i * sin (E i t) = n i * (t - T i))
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → n i = n j → e i = e j → ∀ k : ℤ, n j * (T j - T i) ≠ 2 * π * k)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ((∑ i ∈ s, (α i * cos (E i t) + β i * sin (E i t)) : ℝ) : ℂ) = G t) :
    ∀ i ∈ s, α i = 0 ∧ β i = 0 := by
  classical
  have h' : ∀ t : ℝ, ∑ i ∈ s, W (α i) (β i) (E i t) = G t := by
    refine extend s n e T α β E hn h0 h1 hE hG hab fun t ht => ?_
    rw [← h t ht]; push_cast; rfl
  clear h
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · intro i hi; simp [hs] at hi
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s (fun i => sig (e i) / n i) hs
    obtain ⟨j, hj', hmin⟩ := Finset.exists_min_image (s.filter fun i => sig (e i) / n i = sig (e m) / n m) n
      ⟨m, by simp [hm]⟩
    obtain ⟨hj, hjm⟩ := Finset.mem_filter.1 hj'
    have hz := top_vanish hn h0 h1 hE hG h' hj (fun i hi => by rw [hjm]; exact hmax i hi)
      (fun i hi q => hmin i (Finset.mem_filter.2 ⟨hi, by rw [q, hjm]⟩)) (fun i hi => hdist i hi j hj)
    have hsub : ∀ i ∈ s.erase j, i ∈ s := fun i => Finset.mem_of_mem_erase
    have hr := ih (s.erase j) (Finset.erase_ssubset hj) (fun i hi => hn i (hsub i hi)) (fun i hi => h0 i (hsub i hi))
      (fun i hi => h1 i (hsub i hi)) (fun i hi => hE i (hsub i hi))
      (fun i hi l hl => hdist i (hsub i hi) l (hsub l hl)) (fun t => by
        rw [← h' t, ← Finset.add_sum_erase s _ hj]; simp [W, hz.1, hz.2])
    intro i hi
    by_cases hij : i = j
    · rw [hij]; exact hz
    · exact hr i (Finset.mem_erase.2 ⟨hij, hi⟩)

/-- same period, same eccentricity, same time of pericentre up to a period -/
def Same {ι : Type*} (n e T : ι → ℝ) (i j : ι) : Prop :=
  n i = n j ∧ e i = e j ∧ ∃ k : ℤ, n j * (T j - T i) = 2 * π * k

def same_setoid {ι : Type*} (n e T : ι → ℝ) : Setoid ι where
  r := Same n e T
  iseqv :=
    { refl := fun i => ⟨rfl, rfl, 0, by simp⟩
      symm := by
        rintro i j ⟨a, b, k, c⟩
        refine ⟨a.symm, b.symm, -k, ?_⟩
        rw [a]; push_cast; linarith
      trans := by
        rintro i j l ⟨a, b, k, c⟩ ⟨a', b', k', c'⟩
        refine ⟨a.trans a', b.trans b', k + k', ?_⟩
        rw [a'] at c; push_cast; linarith }

/-- position of a planet: semi-major axis A, eccentricity e, axes P and Q, eccentric anomaly E -/
noncomputable def pos {κ : Type*} (A e : ℝ) (P Q : κ → ℝ) (E : ℝ) : κ → ℝ :=
  fun c => A * ((cos E - e) * P c + √(1 - e ^ 2) * sin E * Q c)

open Classical in
/-- **Theorem 1.** If the weighted sum of Kepler motions is an entire function on an interval
(for example zero, or a uniform motion), then within each class the weighted axes add up to zero. -/
theorem class_sums {ι κ : Type*} [Fintype ι] (μ A n e T : ι → ℝ) (P Q : ι → κ → ℝ) (E : ι → ℝ → ℝ)
    (hA : ∀ i, 0 < A i) (hn : ∀ i, 0 < n i) (h3 : ∀ i, n i ^ 2 * A i ^ 3 = 1)
    (h0 : ∀ i, 0 < e i) (h1 : ∀ i, e i < 1)
    (hE : ∀ i t, E i t - e i * sin (E i t) = n i * (t - T i))
    {G : κ → ℂ → ℂ} (hG : ∀ c, Differentiable ℂ (G c)) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ∀ c, ((∑ i, μ i * pos (A i) (e i) (P i) (Q i) (E i t) c : ℝ) : ℂ) = G c t)
    (j : ι) (c : κ) :
    ∑ i with Same n e T i j, μ i * P i c = 0 ∧ ∑ i with Same n e T i j, μ i * Q i c = 0 := by
  let _ := same_setoid n e T
  set ρ : ι → ι := fun i => (⟦i⟧ : Quotient (same_setoid n e T)).out with hρ
  have hρs : ∀ i, Same n e T (ρ i) i := fun i => Quotient.mk_out i
  have hρe : ∀ i j, ρ i = ρ j ↔ Same n e T i j := fun i j => by
    constructor
    · intro q; exact Quotient.exact (Quotient.out_injective q)
    · intro q; exact congrArg Quotient.out (Quotient.sound q)
  have hcs : ∀ i t, cos (E i t) = cos (E (ρ i) t) ∧ sin (E i t) = sin (E (ρ i) t) := by
    intro i t
    obtain ⟨q1, q2, k, q3⟩ := hρs i
    have : E (ρ i) t = E i t + k * (2 * π) := by
      apply (kmono (h0 i) (h1 i)).injective
      simp only
      rw [sin_add_int_mul_two_pi]
      have r1 := hE (ρ i) t
      rw [q1, q2] at r1
      have r2 := hE i t
      linarith
    rw [this, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]; exact ⟨rfl, rfl⟩
  set S := Finset.univ.image ρ
  have hm : ∀ i ∈ (Finset.univ : Finset ι), ρ i ∈ S := fun i hi => Finset.mem_image_of_mem _ hi
  set al : ι → ℝ := fun q => ∑ i with ρ i = q, μ i * A i * P i c
  set be : ι → ℝ := fun q => ∑ i with ρ i = q, μ i * A i * √(1 - e i ^ 2) * Q i c
  set C : ℝ := ∑ i, μ i * A i * e i * P i c
  have main := independent S n e T al be E (fun i _ => hn i) (fun i _ => h0 i) (fun i _ => h1 i)
    (fun i _ => hE i) (by
      intro i hi l hl hil q1 q2 k q3
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl
      apply hil
      have t1 : Same n e T (ρ i') (ρ l') := ⟨q1, q2, k, q3⟩
      have t2 : Same n e T i' l' :=
        (same_setoid n e T).trans ((same_setoid n e T).symm (hρs i')) ((same_setoid n e T).trans t1 (hρs l'))
      exact (hρe _ _).2 t2)
    (G := fun z => G c z + C) ((hG c).add_const _) hab (by
      intro t ht
      rw [← h t ht c, ← Complex.ofReal_add]
      congr 1
      have : ∑ i, μ i * pos (A i) (e i) (P i) (Q i) (E i t) c + C =
          ∑ i, (μ i * A i * P i c * cos (E (ρ i) t) + μ i * A i * √(1 - e i ^ 2) * Q i c * sin (E (ρ i) t)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pos, (hcs i t).1, (hcs i t).2]; ring
      rw [this, ← Finset.sum_fiberwise_of_maps_to hm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2])
  obtain ⟨m1, m2⟩ := main (ρ j) (hm j (Finset.mem_univ j))
  have hfil : (Finset.univ.filter fun i => ρ i = ρ j) = Finset.univ.filter fun i => Same n e T i j := by
    ext i; simp [hρe]
  have hAA : ∀ i, Same n e T i j → A i = A j := by
    intro i q
    have r1 := h3 i
    have r2 := h3 j
    rw [q.1] at r1
    have r3 : A i ^ 3 = A j ^ 3 := mul_left_cancel₀ (pow_pos (hn j) 2).ne' (r1.trans r2.symm)
    exact (pow_left_inj₀ (hA i).le (hA j).le (by norm_num)).1 r3
  have hb : 0 < √(1 - e j ^ 2) := sqrt_pos.2 (by nlinarith [h0 j, h1 j])
  simp only [al, be, hfil] at m1 m2
  constructor
  · have : A j * ∑ i with Same n e T i j, μ i * P i c = 0 := by
      rw [← m1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hAA i (Finset.mem_filter.1 hi).2]; ring
    exact (mul_eq_zero.1 this).resolve_left (hA j).ne'
  · have : (A j * √(1 - e j ^ 2)) * ∑ i with Same n e T i j, μ i * Q i c = 0 := by
      rw [← m2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have q := (Finset.mem_filter.1 hi).2
      rw [hAA i q, q.2.1]; ring
    exact (mul_eq_zero.1 this).resolve_left (mul_pos (hA j) hb).ne'

end ThreeBody.StarVelocity

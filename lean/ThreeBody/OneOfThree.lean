import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Elementary parts of "One body of three gives away the other two".
`binary_hidden`: the motion of one body of a binary never fixes the masses.
`coplanar_hidden`: in coplanar systems only `m sin³ i` can be seen along the line of sight.
`masses_equal`: the algebraic end of the three-body proof. -/

namespace ThreeBody.OneOfThree
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Newton's force law. -/
noncomputable def F (r : V) : V := (‖r‖ ^ 3)⁻¹ • r

theorem F_smul {l : ℝ} (hl : 0 < l) (r : V) : F (l • r) = (l ^ 2)⁻¹ • F r := by
  unfold F
  rw [norm_smul, Real.norm_of_nonneg hl.le, smul_smul, smul_smul]
  congr 1
  by_cases h : ‖r‖ = 0
  · simp [h]
  · field_simp

/-- A binary in Newton's equations: `x₀, x₁` with velocities `v₀, v₁`. -/
structure Binary (m₀ m₁ : ℝ) (x₀ x₁ v₀ v₁ : ℝ → V) : Prop where
  apart : ∀ t, x₀ t ≠ x₁ t
  pos₀ : ∀ t, HasDerivAt x₀ (v₀ t) t
  pos₁ : ∀ t, HasDerivAt x₁ (v₁ t) t
  vel₀ : ∀ t, HasDerivAt v₀ (m₁ • F (x₁ t - x₀ t)) t
  vel₁ : ∀ t, HasDerivAt v₁ (m₀ • F (x₀ t - x₁ t)) t

theorem F_neg (r : V) : F (-r) = -F r := by simp [F]

/-- Every binary has a one-parameter family of others in which body `0` moves in exactly the same way. -/
theorem binary_hidden {m₀ m₁ : ℝ} {x₀ x₁ v₀ v₁ : ℝ → V} (h : Binary m₀ m₁ x₀ x₁ v₀ v₁)
    {l : ℝ} (hl : 0 < l) :
    Binary (l ^ 3 * (m₀ + m₁) - l ^ 2 * m₁) (l ^ 2 * m₁) x₀ (fun t => x₀ t + l • (x₁ t - x₀ t))
      v₀ (fun t => v₀ t + l • (v₁ t - v₀ t)) := by
  have hF : ∀ r : V, (l ^ 2 * m₁) • F (l • r) = m₁ • F r := fun r => by
    rw [F_smul hl, smul_smul]; congr 1; field_simp
  refine ⟨fun t e => ?_, h.pos₀, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have : l • (x₁ t - x₀ t) = 0 := by simpa using e.symm
    rcases smul_eq_zero.1 this with h0 | h0
    · exact hl.ne' h0
    · exact h.apart t (sub_eq_zero.1 h0).symm
  · exact (h.pos₀ t).add (((h.pos₁ t).sub (h.pos₀ t)).const_smul l)
  · have := h.vel₀ t
    rwa [add_sub_cancel_left, hF]
  · have := (h.vel₀ t).add (((h.vel₁ t).sub (h.vel₀ t)).const_smul l)
    convert this using 1
    have e : x₀ t - (x₀ t + l • (x₁ t - x₀ t)) = -(l • (x₁ t - x₀ t)) := by abel
    have e' : x₀ t - x₁ t = -(x₁ t - x₀ t) := by abel
    rw [e, e', F_neg, F_neg, F_smul hl]
    simp only [smul_neg, smul_smul, smul_sub]
    rw [← sub_eq_zero]
    have : ∀ u : V, -(((l ^ 3 * (m₀ + m₁) - l ^ 2 * m₁) * (l ^ 2)⁻¹) • u)
        - (m₁ • u + (-((l * m₀) • u) - (l * m₁) • u)) = 0 := fun u => by
      have : (l ^ 3 * (m₀ + m₁) - l ^ 2 * m₁) * (l ^ 2)⁻¹ = l * (m₀ + m₁) - m₁ := by field_simp
      rw [this]; module
    exact this _

/-- Relations (6), (8), (9) of the note force equal masses. -/
theorem masses_equal {m₀ m₁ m₂ m₀' m₁' m₂' k a : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (h₁' : 0 < m₁') (h₂' : 0 < m₂') (hk : 0 < k)
    (e6 : a ^ 2 = m₁' / m₁ ∨ a ^ 2 = -(m₁' / m₁)) (e8 : m₁' * a = k * m₁)
    (e8' : m₂' ^ 3 = k ^ 2 * m₂ ^ 3) (e9 : k * m₂ / m₂' = 1)
    (e9' : a * (m₀ + m₁) = (m₀' + m₁') * (m₁ / m₁')) :
    m₀' = m₀ ∧ m₁' = m₁ ∧ m₂' = m₂ ∧ a = 1 := by
  have h2 : m₂' = k * m₂ := by field_simp at e9; linarith
  have hk1 : k = 1 := by
    rw [h2] at e8'
    have : k ^ 2 * m₂ ^ 3 * (k - 1) = 0 := by ring_nf; ring_nf at e8'; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  subst hk1
  have ha : a = m₁ / m₁' := by field_simp; linarith
  have h1 : m₁' = m₁ := by
    rcases e6 with h | h
    · rw [ha] at h
      have : m₁ ^ 3 = m₁' ^ 3 := by field_simp at h; linarith
      exact ((pow_left_inj₀ h₁.le h₁'.le (by norm_num)).1 this).symm
    · have : 0 < m₁' / m₁ := by positivity
      nlinarith [sq_nonneg a]
  subst h1
  have ha1 : a = 1 := by rw [ha]; field_simp
  subst ha1
  refine ⟨?_, rfl, by linarith, rfl⟩
  have : m₁' / m₁' = 1 := by field_simp
  rw [this] at e9'; linarith

open scoped BigOperators

/-- Newton's equations for finitely many bodies in a normed space. -/
structure NBody {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ι → ℝ) (x v : ι → ℝ → V) : Prop where
  apart : ∀ i j, i ≠ j → ∀ t, x i t ≠ x j t
  pos : ∀ i t, HasDerivAt (x i) (v i t) t
  vel : ∀ i t, HasDerivAt (v i)
    (∑ j ∈ Finset.univ.erase i, (m j * (‖x j t - x i t‖ ^ 3)⁻¹) • (x j t - x i t)) t

theorem NBody.scale {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {m : ι → ℝ} {x v : ι → ℝ → V} (h : NBody m x v) {l : ℝ} (hl : 0 < l) :
    NBody (fun i => l ^ 3 * m i) (fun i t => l • x i t) (fun i t => l • v i t) := by
  refine ⟨fun i j hij t e => h.apart i j hij t (smul_right_injective V hl.ne' e),
    fun i t => (h.pos i t).const_smul l, fun i t => ?_⟩
  convert (h.vel i t).const_smul l using 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl.le, smul_smul, smul_smul]
  congr 1
  rw [mul_pow, mul_inv]
  field_simp

/-- Height along the line of sight of a point of an orbital plane with inclination `i`. -/
noncomputable def sight (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ := s * p 1

/-- For coplanar motion only `m sin³ i` can be seen: for every smaller value of `sin i` there are heavier
bodies on wider orbits, and all bodies have the same height and velocity along the line of sight. -/
theorem coplanar_hidden {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ}
    {x v : ι → ℝ → EuclideanSpace ℝ (Fin 2)} (h : NBody m x v) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    ∃ (m' : ι → ℝ) (x' v' : ι → ℝ → EuclideanSpace ℝ (Fin 2)), NBody m' x' v' ∧
      (∀ i, m' i * s' ^ 3 = m i * s ^ 3) ∧
      ∀ i t, sight s' (x' i t) = sight s (x i t) ∧ sight s' (v' i t) = sight s (v i t) := by
  refine ⟨_, _, _, h.scale (div_pos hs hs'), fun i => ?_, fun i t => ⟨?_, ?_⟩⟩
  · field_simp
  · simp only [sight, PiLp.smul_apply, smul_eq_mul]; field_simp
  · simp only [sight, PiLp.smul_apply, smul_eq_mul]; field_simp

end ThreeBody.OneOfThree

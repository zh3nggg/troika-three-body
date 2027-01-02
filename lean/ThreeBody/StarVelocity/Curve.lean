import Mathlib
/-! Level curves of Re (z - e sin z) in the half strip 0 < Re z < π, Im z > 0. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity

noncomputable def ht (e X x : ℝ) : ℝ := arcosh ((x - X) / (e * sin x))
noncomputable def lev (e X x : ℝ) : ℝ := ht e X x - e * cos x * sinh (ht e X x)
def dom (e X : ℝ) : Set ℝ := {x | 0 < x ∧ x < π ∧ X < x - e * sin x}

variable {e : ℝ}

lemma kmono (h0 : 0 < e) (h1 : e < 1) : StrictMono (fun x : ℝ => x - e * sin x) := by
  apply strictMono_of_deriv_pos
  intro x
  have : HasDerivAt (fun x : ℝ => x - e * sin x) (1 - e * cos x) x :=
    (hasDerivAt_id x).sub ((hasDerivAt_sin x).const_mul e)
  rw [this.deriv]
  nlinarith [cos_le_one x]

lemma dom_one {X x : ℝ} (h0 : 0 < e) (hx : x ∈ dom e X) : 1 < (x - X) / (e * sin x) := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2.1
  rw [lt_div_iff₀ (by positivity)]
  linarith [hx.2.2]

lemma dom_convex (h0 : 0 < e) (h1 : e < 1) (X : ℝ) : Convex ℝ (dom e X) := by
  have : OrdConnected (dom e X) := by
    constructor
    intro a ha b hb c hc
    exact ⟨ha.1.trans_le hc.1, hc.2.trans_lt hb.2.1, ha.2.2.trans_le ((kmono h0 h1).monotone hc.1)⟩
  exact this.convex

lemma dom_open (X : ℝ) : IsOpen (dom e X) := by
  have h1 : IsOpen {x : ℝ | 0 < x} := isOpen_lt continuous_const continuous_id
  have h2 : IsOpen {x : ℝ | x < π} := isOpen_lt continuous_id continuous_const
  have h3 : IsOpen {x : ℝ | X < x - e * sin x} :=
    isOpen_lt continuous_const (continuous_id.sub (continuous_const.mul continuous_sin))
  exact h1.inter (h2.inter h3)

lemma ht_pos {X x : ℝ} (h0 : 0 < e) (hx : x ∈ dom e X) : 0 < ht e X x := arcosh_pos (dom_one h0 hx)

lemma cosh_ht {X x : ℝ} (h0 : 0 < e) (hx : x ∈ dom e X) : cosh (ht e X x) = (x - X) / (e * sin x) :=
  cosh_arcosh (dom_one h0 hx).le

lemma ht_eq {X x y : ℝ} (h0 : 0 < e) (hx0 : 0 < x) (hx1 : x < π) (hy : 0 < y)
    (h : x - e * (sin x * cosh y) = X) : x ∈ dom e X ∧ ht e X x = y := by
  have hs := sin_pos_of_pos_of_lt_pi hx0 hx1
  have hc : 1 < cosh y := one_lt_cosh.2 hy.ne'
  refine ⟨⟨hx0, hx1, ?_⟩, ?_⟩
  · have : e * sin x * 1 < e * sin x * cosh y := by gcongr
    nlinarith
  · have : (x - X) / (e * sin x) = cosh y := by field_simp; linarith
    rw [ht, this, arcosh_cosh hy.le]

lemma lev_deriv {X x : ℝ} (h0 : 0 < e) (hx : x ∈ dom e X) :
    HasDerivAt (lev e X) ((1 - e * cos x * cosh (ht e X x)) ^ 2 / (e * sin x * sinh (ht e X x))
      + e * sin x * sinh (ht e X x)) x := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2.1
  have h1 := dom_one h0 hx
  have hy := ht_pos h0 hx
  have hsh : 0 < sinh (ht e X x) := sinh_pos_iff.2 hy
  have hc : HasDerivAt (fun x => (x - X) / (e * sin x))
      ((1 * (e * sin x) - (x - X) * (e * cos x)) / (e * sin x) ^ 2) x :=
    ((hasDerivAt_id x).sub_const X).div ((hasDerivAt_sin x).const_mul e) (by positivity)
  have hh : HasDerivAt (ht e X) ((1 - e * cos x * cosh (ht e X x)) / (e * sin x * sinh (ht e X x))) x := by
    have h1' : (x - X) / (e * sin x) ∈ Ioi 1 := h1
    have hA := hasDerivAt_arcosh h1'
    have : HasDerivAt (ht e X) ((√(((x - X) / (e * sin x)) ^ 2 - 1))⁻¹ *
        ((1 * (e * sin x) - (x - X) * (e * cos x)) / (e * sin x) ^ 2)) x := by
      unfold ht
      exact HasDerivAt.comp (h₂ := arcosh) (h := fun x => (x - X) / (e * sin x)) x hA hc
    refine this.congr_deriv ?_
    rw [cosh_ht h0 hx, show sinh (ht e X x) = √(((x - X) / (e * sin x)) ^ 2 - 1) from sinh_arcosh h1.le]
    have h3 : 0 < √(((x - X) / (e * sin x)) ^ 2 - 1) := by
      rw [← sinh_arcosh h1.le]; exact hsh
    generalize √(((x - X) / (e * sin x)) ^ 2 - 1) = R at *
    field_simp
  have := hh.sub (((hasDerivAt_cos x).const_mul e).mul hh.sinh)
  refine this.congr_deriv ?_
  generalize sinh (ht e X x) = S at *
  generalize cosh (ht e X x) = C at *
  have : sin x ≠ 0 := hs.ne'
  have : S ≠ 0 := hsh.ne'
  field_simp
  ring

lemma lev_mono (h0 : 0 < e) (h1 : e < 1) (X : ℝ) : StrictMonoOn (lev e X) (dom e X) := by
  apply strictMonoOn_of_deriv_pos (dom_convex h0 h1 X)
  · exact fun x hx => (lev_deriv h0 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [(dom_open X).interior_eq] at hx
    rw [(lev_deriv h0 hx).deriv]
    have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2.1
    have hsh : 0 < sinh (ht e X x) := sinh_pos_iff.2 (ht_pos h0 hx)
    positivity

end ThreeBody.StarVelocity

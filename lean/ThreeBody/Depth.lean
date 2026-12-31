import ThreeBody.Containment
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The power `5/2`

With asymptotic phases the phase advance is an explicit function `τ₀ d` of the depth `d`
(Kepler's third law), of size `d^{-3/2}`.  Pinning of the phase advance then pins the depth
up to `O(d^{5/2})`; no derivative of the return map is needed.
-/

open Set Real

namespace ThreeBody

/-- Elementary form: if `a^{-3/2}` and `b^{-3/2}` differ by at most `κ`, then `a` and `b`
differ by at most `2 κ a^{5/2}`, for small `a`. -/
lemma depth_close {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 0 ≤ κ)
    (h : |1 / (a * √a) - 1 / (b * √b)| ≤ κ) (hs : κ * (a * √a) ≤ 1 / 2) :
    |b - a| ≤ 2 * κ * (a ^ 2 * √a) := by
  have hu : 0 < √a := sqrt_pos.mpr ha
  have hv : 0 < √b := sqrt_pos.mpr hb
  have ha2 : a = √a ^ 2 := (sq_sqrt ha.le).symm
  have hb2 : b = √b ^ 2 := (sq_sqrt hb.le).symm
  set u := √a
  set v := √b
  have e1 : a * u = u ^ 3 := by rw [ha2]; ring
  have e2 : b * v = v ^ 3 := by rw [hb2]; ring
  have e3 : a ^ 2 * u = u ^ 5 := by rw [ha2]; ring
  rw [e1, e2] at h
  rw [e1] at hs
  rw [e3, ha2, hb2]
  have hu3 : 0 < u ^ 3 := by positivity
  have hv3 : 0 < v ^ 3 := by positivity
  have h1 : |v ^ 3 - u ^ 3| ≤ κ * (u ^ 3 * v ^ 3) := by
    have h2 : 1 / u ^ 3 - 1 / v ^ 3 = (v ^ 3 - u ^ 3) / (u ^ 3 * v ^ 3) := by
      field_simp
    rw [h2, abs_div, abs_of_pos (mul_pos hu3 hv3), div_le_iff₀ (mul_pos hu3 hv3)] at h
    exact h
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  -- `v^3 ≤ 2 u^3`
  have h5 : v ^ 3 ≤ 2 * u ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hs hv3.le]
  have h6 : v ≤ 4 / 3 * u := by
    by_contra hcon
    push Not at hcon
    have := pow_lt_pow_left₀ hcon (by positivity) three_ne_zero
    nlinarith
  -- `|v - u| u^2 ≤ |v^3 - u^3|` up to the positive factor `v^2 + u v + u^2`
  have h7 : |v ^ 2 - u ^ 2| * (v ^ 2 + u * v + u ^ 2) = |v ^ 3 - u ^ 3| * (v + u) := by
    have p1 : 0 < v ^ 2 + u * v + u ^ 2 := by positivity
    have p2 : 0 < v + u := by positivity
    rw [← abs_of_pos p1, ← abs_of_pos p2, ← abs_mul, ← abs_mul]
    congr 1; ring
  have p1 : 0 < v ^ 2 + u * v + u ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ p1
  rw [h7]
  calc |v ^ 3 - u ^ 3| * (v + u) ≤ κ * (u ^ 3 * v ^ 3) * (v + u) := by gcongr
    _ ≤ 2 * κ * u ^ 5 * (v ^ 2 + u * v + u ^ 2) := by
        have h8 : v ^ 3 * (v + u) ≤ 2 * u ^ 2 * (v ^ 2 + u * v + u ^ 2) := by
          have h9 : v ^ 2 ≤ 16 / 9 * u ^ 2 := by nlinarith
          nlinarith [mul_pos hu hv, mul_nonneg hu.le hv.le, sq_nonneg (v - u),
            mul_le_mul_of_nonneg_right h9 (by positivity : (0 : ℝ) ≤ v ^ 2),
            mul_le_mul_of_nonneg_right h9 (by positivity : (0 : ℝ) ≤ v * u)]
        have h10 : 0 ≤ κ * u ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h8 h10]

variable {X : Type*} [TopologicalSpace X] {S : OpenPartialHomeomorph X X}

/-- **Depth is pinned up to `O(d^{5/2})`.**  Here `d` is the depth and `τ = τ₀ ∘ d` on the
collar, where `τ₀` decreases at least as fast as `c · d^{-3/2}`. -/
theorem depth_pinned (c : Collar S) {U V : Set X} (L : PhaseLift c U V) {j : ℕ}
    (hU : Disjoint U (orbitIn S.symm (j + 1))) (hV : Disjoint V (neverEscape S))
    {d : X → ℝ} {τ₀ : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hd : ∀ x ∈ c.C, 0 < d x)
    (hτ : ∀ x ∈ c.C, c.τ x = τ₀ (d x))
    (hτ₀ : ∀ x ∈ c.C, ∀ y ∈ c.C, d x ≤ d y →
      k * (1 / (d x * √(d x)) - 1 / (d y * √(d y))) ≤ τ₀ (d x) - τ₀ (d y))
    {K : Set X} (hK : IsPreconnected K) (hKN : K ⊆ neverEscape S) {n : ℕ} (hn : j < n)
    {x : X} (hx : x ∈ K) (hxC : S^[n] x ∈ c.C) (hT : c.T₀ + 2 * L.M ≤ c.τ (S^[n] x))
    (hsmall : 2 * L.M / k * (d (S^[n] x) * √(d (S^[n] x))) ≤ 1 / 2) :
    ∀ y ∈ K, |d (S^[n] y) - d (S^[n] x)| ≤
      2 * (2 * L.M / k) * (d (S^[n] x) ^ 2 * √(d (S^[n] x))) := by
  obtain ⟨h1, h2⟩ := containment c L hU hV hK hKN hn hx hxC hT
  intro y hy
  have hyC := h1 (mem_image_of_mem _ hy)
  have h3 := h2 y hy
  rw [hτ _ hyC, hτ _ hxC] at h3
  have hM : 0 ≤ 2 * L.M := (abs_nonneg _).trans h3
  refine depth_close (hd _ hxC) (hd _ hyC) (by positivity) ?_ hsmall
  rw [le_div_iff₀ hk]
  obtain ⟨h4, h5⟩ := abs_le.mp h3
  rcases le_total (d (S^[n] x)) (d (S^[n] y)) with h | h
  · have h6 := hτ₀ _ hxC _ hyC h
    have h7 : 0 ≤ 1 / (d (S^[n] x) * √(d (S^[n] x))) - 1 / (d (S^[n] y) * √(d (S^[n] y))) := by
      have hp := hd _ hxC
      refine sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hp (sqrt_pos.mpr hp)) ?_)
      exact mul_le_mul h (sqrt_le_sqrt h) (sqrt_nonneg _) (hd _ hyC).le
    rw [abs_of_nonneg h7]; linarith
  · have h6 := hτ₀ _ hyC _ hxC h
    have h7 : 1 / (d (S^[n] x) * √(d (S^[n] x))) - 1 / (d (S^[n] y) * √(d (S^[n] y))) ≤ 0 := by
      have hp := hd _ hyC
      refine sub_nonpos.mpr (one_div_le_one_div_of_le (mul_pos hp (sqrt_pos.mpr hp)) ?_)
      exact mul_le_mul h (sqrt_le_sqrt h) (sqrt_nonneg _) (hd _ hxC).le
    rw [abs_of_nonpos h7]; linarith

end ThreeBody

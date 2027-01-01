import ThreeBody.NewtonThreeBody
import ThreeBody.HillDistance

/-!
# No exchange of partners in the spatial three-body problem

`NBody.closest_pair`: three bodies of arbitrary positive masses in `ℝ³` obey Newton's equations
without collisions, and the centre of mass rests at the origin.  If the energy `h` is negative and
`‖J‖² |h| > 2 P³ / M`, where `J` is the angular momentum, `M` the total mass and `P` the sum of the
products of two masses, then a pair that is strictly closest at one time is strictly closest at
all times.  No mass, eccentricity or inclination needs to be small.
-/

open Set Filter Topology Real

open scoped RealInnerProductSpace

namespace ThreeBody

/-- The cross product in space. -/
noncomputable def cross (x y : Space) : Space :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

lemma inner_space (x y : Space) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

lemma norm_sq_space (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_space]; ring

/-- The cross product with a fixed vector, as a continuous linear map. -/
noncomputable def crossL (u : Space) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := cross u
      map_add' := fun x y => by ext i; fin_cases i <;> simp [cross] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [cross] <;> ring }

lemma crossL_apply (u x : Space) : crossL u x = cross u x := rfl

lemma inner_crossL_self (u x : Space) : ⟪crossL u x, x⟫ = 0 := by
  rw [crossL_apply, inner_space]; simp [cross]; ring

lemma norm_crossL_le {u : Space} (hu : ‖u‖ ≤ 1) (x : Space) : ‖crossL u x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  have h1 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
  have h3 : ‖crossL u x‖ ^ 2 = ‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2 := by
    rw [crossL_apply, norm_sq_space, norm_sq_space, norm_sq_space, inner_space]; simp [cross]; ring
  rw [h3]; nlinarith [sq_nonneg ⟪u, x⟫]

lemma inner_crossL (u x y : Space) : ⟪crossL u x, y⟫ = ⟪u, cross x y⟫ := by
  rw [crossL_apply, inner_space, inner_space]; simp [cross]; ring
/-- The total energy of `N` bodies (gravitational constant `1`). -/
noncomputable def totalEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℝ)
    (q v : ι → ℝ → Space) (t : ℝ) : ℝ :=
  (∑ i, m i * ‖v i t‖ ^ 2) / 2
    - (∑ i, ∑ j ∈ Finset.univ.erase i, m i * m j / ‖q j t - q i t‖) / 2

/-- The total angular momentum. -/
noncomputable def angularMomentum {ι : Type*} [Fintype ι] (m : ι → ℝ) (q v : ι → ℝ → Space)
    (t : ℝ) : Space := ∑ i, m i • cross (q i t) (v i t)

section

variable {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
include hij hik hjk

lemma sum_three {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) : ∑ l, f l = f i + f j + f k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by decide +revert
  rw [h, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton, add_assoc]

lemma sum_erase {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ∑ l ∈ Finset.univ.erase i, f l = f j + f k := by
  have h : (Finset.univ : Finset (Fin 3)).erase i = {j, k} := by decide +revert
  rw [h, Finset.sum_insert (by simp [hjk]), Finset.sum_singleton]

variable {m : Fin 3 → ℝ} {q v : Fin 3 → ℝ → Space}

/-- A solution of Newton's equations whose centre of mass is at rest at the origin at one time. -/
lemma NBody.motion (H : NBody m q v) {t₀ : ℝ} (hq : ∑ l, m l • q l t₀ = 0)
    (hv : ∑ l, m l • v l t₀ = 0) :
    Hill.Motion (m i) (m j) (m k) (q i) (q j) (q k) (v i) (v j) (v k) := by
  have a0 (t : ℝ) := H.newton i t
  have a1 (t : ℝ) := H.newton j t
  have a2 (t : ℝ) := H.newton k t
  simp only [sum_erase hij hik hjk, sum_erase hij.symm hjk hik, sum_erase hik.symm hjk.symm hij]
    at a0 a1 a2
  have b1 (t : ℝ) : HasDerivAt (v j) ((m i / ‖q j t - q i t‖ ^ 3) • (q i t - q j t)
      + (m k / ‖q k t - q j t‖ ^ 3) • (q k t - q j t)) t := by
    rw [norm_sub_rev (q j t) (q i t)]; exact a1 t
  have b2 (t : ℝ) : HasDerivAt (v k) ((m i / ‖q k t - q i t‖ ^ 3) • (q i t - q k t)
      + (m j / ‖q k t - q j t‖ ^ 3) • (q j t - q k t)) t := by
    rw [norm_sub_rev (q k t) (q i t), norm_sub_rev (q k t) (q j t)]; exact a2 t
  rw [sum_three hij hik hjk] at hq hv
  have p0 (t : ℝ) : m i • v i t + m j • v j t + m k • v k t = 0 := by
    have d (t : ℝ) : HasDerivAt (fun t => m i • v i t + m j • v j t + m k • v k t) 0 t := by
      refine ((((a0 t).const_smul (m i)).add ((b1 t).const_smul (m j))).add
        ((b2 t).const_smul (m k))).congr_deriv ?_
      simp only [smul_add, smul_smul, smul_sub]
      module
    rw [← hv]
    exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t t₀
  refine ⟨H.velocity i, H.velocity j, H.velocity k, a0, b1, b2,
    fun t => sub_ne_zero.mpr (H.apart _ _ t hij.symm), fun t => sub_ne_zero.mpr (H.apart _ _ t hik.symm),
    fun t => sub_ne_zero.mpr (H.apart _ _ t hjk.symm), fun t => ?_⟩
  have d (t : ℝ) : HasDerivAt (fun t => m i • q i t + m j • q j t + m k • q k t) 0 t := by
    rw [← p0 t]
    exact (((H.velocity i t).const_smul (m i)).add ((H.velocity j t).const_smul (m j))).add
      ((H.velocity k t).const_smul (m k))
  rw [← hq]
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t t₀

lemma totalEnergy_eq (t : ℝ) : totalEnergy m q v t
    = Hill.energy (m i) (m j) (m k) (q i) (q j) (q k) (v i) (v j) (v k) t := by
  unfold totalEnergy Hill.energy
  rw [sum_three hij hik hjk, sum_three hij hik hjk, sum_erase hij hik hjk,
    sum_erase hij.symm hjk hik, sum_erase hik.symm hjk.symm hij,
    norm_sub_rev (q i t) (q j t), norm_sub_rev (q i t) (q k t), norm_sub_rev (q j t) (q k t)]
  ring

lemma spin_eq (t : ℝ) : Hill.spin (crossL (‖angularMomentum m q v t‖⁻¹ • angularMomentum m q v t))
    (m i) (m j) (m k) (q i) (q j) (q k) (v i) (v j) (v k) t = ‖angularMomentum m q v t‖ := by
  set L := angularMomentum m q v t with hL
  have h3 : Hill.spin (crossL (‖L‖⁻¹ • L)) (m i) (m j) (m k) (q i) (q j) (q k) (v i) (v j) (v k) t
      = ⟪(‖L‖⁻¹ • L : Space), L⟫ := by
    rw [hL, angularMomentum, sum_three hij hik hjk]
    unfold Hill.spin
    simp only [inner_crossL, inner_add_right, real_inner_smul_right]
  rw [h3, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖L‖ 0 with h0 | h0
  · simp [h0]
  · field_simp

omit hij hik hjk in
lemma norm_unit_le (L : Space) : ‖(‖L‖⁻¹ • L : Space)‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one

/-- **No exchange, ever.**  Arbitrary positive masses in space, any pair `i, j`. -/
theorem NBody.closest_pair (H : NBody m q v) (hm : ∀ l, 0 < m l) {t₀ : ℝ}
    (hq : ∑ l, m l • q l t₀ = 0) (hv : ∑ l, m l • v l t₀ = 0) (hh : totalEnergy m q v t₀ < 0)
    (hJ : 2 * (m i * m j + m i * m k + m j * m k) ^ 3 / (m i + m j + m k)
      < ‖angularMomentum m q v t₀‖ ^ 2 * |totalEnergy m q v t₀|)
    (h1 : ‖q j t₀ - q i t₀‖ < ‖q k t₀ - q i t₀‖) (h2 : ‖q j t₀ - q i t₀‖ < ‖q k t₀ - q j t₀‖)
    (t : ℝ) : ‖q j t - q i t‖ < ‖q k t - q i t‖ ∧ ‖q j t - q i t‖ < ‖q k t - q j t‖ :=
  (H.motion hij hik hjk hq hv).closest_pair (inner_crossL_self _)
    (norm_crossL_le (norm_unit_le (angularMomentum m q v t₀))) (hm i) (hm j) (hm k)
    (totalEnergy_eq (m := m) (q := q) (v := v) hij hik hjk t₀ ▸ hh)
    (by rw [spin_eq hij hik hjk, ← totalEnergy_eq hij hik hjk]; exact hJ) h1 h2 t

/-- **The third body stays far away.**  At every time at which the osculating energy `E₁` of the
closest pair satisfies `h ≤ E₁ ≤ -e`, the distance of the third body from either member of the pair
is at least `(‖J‖ - k √(μ₁ / (2 e)))² / (8 μ₂ k₂)`. -/
theorem NBody.third_body_far (H : NBody m q v) (hm : ∀ l, 0 < m l) {t₀ : ℝ}
    (hq : ∑ l, m l • q l t₀ = 0) (hv : ∑ l, m l • v l t₀ = 0) (hh : totalEnergy m q v t₀ < 0)
    (hJ : 2 * (m i * m j + m i * m k + m j * m k) ^ 3 / (m i + m j + m k)
      < ‖angularMomentum m q v t₀‖ ^ 2 * |totalEnergy m q v t₀|)
    (h1 : ‖q j t₀ - q i t₀‖ < ‖q k t₀ - q i t₀‖) (h2 : ‖q j t₀ - q i t₀‖ < ‖q k t₀ - q j t₀‖)
    {e : ℝ} (he : 0 < e)
    (hG : m i * m j * √(m i * m j / (m i + m j) / (2 * e)) ≤ ‖angularMomentum m q v t₀‖) {t : ℝ}
    (hi : Hill.innerEnergy (m i) (m j) (q i) (q j) (v i) (v j) t ≤ -e)
    (ho : totalEnergy m q v t₀ ≤ Hill.innerEnergy (m i) (m j) (q i) (q j) (v i) (v j) t) :
    (‖angularMomentum m q v t₀‖ - m i * m j * √(m i * m j / (m i + m j) / (2 * e))) ^ 2
      / (8 * (m k * (m i + m j) / (m i + m j + m k)) * (m k * (m i + m j)))
      ≤ min ‖q k t - q i t‖ ‖q k t - q j t‖ := by
  have hc := H.closest_pair hij hik hjk hm hq hv hh hJ h1 h2 t
  have HM := H.motion hij hik hjk hq hv
  have mi := hm i
  have mj := hm j
  have mk := hm k
  have hs : Hill.spin (crossL (‖angularMomentum m q v t₀‖⁻¹ • angularMomentum m q v t₀)) (m i) (m j)
      (m k) (q i) (q j) (q k) (v i) (v j) (v k) t = ‖angularMomentum m q v t₀‖ := by
    rw [HM.spin_const (inner_crossL_self _) t t₀, spin_eq hij hik hjk]
  have hE : Hill.energy (m i) (m j) (m k) (q i) (q j) (q k) (v i) (v j) (v k) t
      = totalEnergy m q v t₀ := by
    rw [HM.energy_const t t₀, totalEnergy_eq hij hik hjk]
  have t1 : ‖q k t - q i t‖ ≤ ‖q k t - q j t‖ + ‖q j t - q i t‖ := by
    simpa using norm_add_le (q k t - q j t) (q j t - q i t)
  have t2 : ‖q k t - q j t‖ ≤ ‖q k t - q i t‖ + ‖q j t - q i t‖ := by
    simpa using norm_sub_le (q k t - q i t) (q j t - q i t)
  have hx := norm_pos_iff.mpr (HM.ne₀₁ t)
  set d := min ‖q k t - q i t‖ ‖q k t - q j t‖ with hd
  have hxd : ‖q j t - q i t‖ < d := lt_min hc.1 hc.2
  have u : ‖q k t - q i t‖ ≤ 2 * d ∧ ‖q k t - q j t‖ ≤ 2 * d := by
    rcases min_choice ‖q k t - q i t‖ ‖q k t - q j t‖ with h | h <;> rw [← hd] at h <;>
      constructor <;> linarith
  have key := HM.distance (norm_crossL_le (norm_unit_le (angularMomentum m q v t₀))) mi mj mk he
    (hx.trans hxd) (min_le_left _ _) (min_le_right _ _) u.1 u.2 hi (hE ▸ ho)
    (by rw [hs, abs_of_nonneg (norm_nonneg _)]; exact hG)
  rw [hs, abs_of_nonneg (norm_nonneg _)] at key
  rw [div_le_iff₀ (by positivity)]
  linarith

end

end ThreeBody

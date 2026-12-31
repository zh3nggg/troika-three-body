import ThreeBody.SitnikovGates

/-!
# Oscillatory motions of the Sitnikov problem for every eccentricity

From the prescribed returns to a motion defined for all times that is unbounded but keeps coming
back to the centre of mass, for every eccentricity `0 < e < 1`.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

namespace System

variable {S : System}

/-- **A long flight goes high.**  A flight that stays below `R` is short (Sturm comparison). -/
theorem returnTime_le_of_bounded {p : Start} (h : Returns S.Z p) {R : ℝ}
    (hR : ∀ s ∈ Ioo 0 (returnTime S.Z p), S.Z p s ≤ R) :
    returnTime S.Z p ≤ π * √((R ^ 2 + S.M) * √(R ^ 2 + S.M)) := by
  obtain ⟨hτ, -, hpos, -⟩ := S.launch.spec h
  have hM := S.motion p
  have hM0 := S.M_pos
  set τ := returnTime S.Z p
  set D := (R ^ 2 + S.M) * √(R ^ 2 + S.M) with hD
  have hD0 : 0 < D := by positivity
  set ω := (√D)⁻¹ with hω
  have hω0 : 0 < ω := by positivity
  have hω2 : ω ^ 2 = 1 / D := by rw [hω, inv_pow, sq_sqrt hD0.le, one_div]
  by_contra hcon
  push Not at hcon
  have hT : π / ω = π * √D := by rw [hω, div_inv_eq_mul]
  rw [← hT] at hcon
  have hT0 : 0 < π / ω := by positivity
  have key := mono_of_deriv (f := fun s => S.Z p s * (ω * cos (ω * s)) - S.W p s * sin (ω * s))
    (f' := fun s => sin (ω * s) * (pull (S.c (p.1.1 + s)) (S.Z p s) - 1 / D * S.Z p s)) hT0.le
    (fun s _ => ((hM.continuous_z.mul (by fun_prop)).sub
      (hM.continuous_v.mul (by fun_prop))).continuousAt.continuousWithinAt)
    (fun s _ => by
      have h1 : HasDerivAt (fun s => ω * s) ω s := by simpa using (hasDerivAt_id s).const_mul ω
      refine (((hM.dz s).mul (h1.cos.const_mul ω)).sub ((hM.dv s).mul h1.sin)).congr_deriv ?_
      rw [← hω2]; simp only [pull]; ring)
    fun s hs => ?_
  · have h1 : ω * (π / ω) = π := by field_simp
    simp only [Z_zero, mul_zero, sin_zero, zero_mul, sub_zero, h1, cos_pi, sin_pi] at key
    have := hpos _ ⟨hT0, hcon⟩
    nlinarith
  · have hs' : s ∈ Ioo 0 τ := ⟨hs.1, hs.2.trans hcon⟩
    refine mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_pos hω0 hs.1).le ?_) ?_
    · have := mul_le_mul_of_nonneg_left hs.2.le hω0.le
      rwa [mul_div_cancel₀ _ hω0.ne'] at this
    · have := pull_ge (S.pos (p.1.1 + s)) (S.upper _) (hpos s hs') le_rfl (hR s hs')
      rw [div_eq_inv_mul, ← one_div] at this
      linarith

/-- The motion between the `n`-th and the next crossing is the `n`-th launch, up to a sign. -/
lemma Z_iterate {p : Start} (h : ∀ n, Returns S.Z (S.land^[n] p)) (n : ℕ) (s : ℝ) :
    S.Z p ((S.land^[n] p).1.1 - p.1.1 + s) = (-1) ^ n * S.Z (S.land^[n] p) s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have h1 : (S.land^[n + 1] p).1.1 = (S.land^[n] p).1.1 + returnTime S.Z (S.land^[n] p) := by
      rw [Function.iterate_succ', Function.comp_apply, land_date (h n)]
    have h2 : (S.land^[n + 1] p).1.1 - p.1.1 + s
        = (S.land^[n] p).1.1 - p.1.1 + (returnTime S.Z (S.land^[n] p) + s) := by rw [h1]; ring
    rw [h2, ih, (Z_after (h n) s).1, Function.iterate_succ', Function.comp_apply, pow_succ]
    ring

/-- The motion launched at `p` as a function of the date. -/
lemma motion_date (p : Start) :
    Motion S.c 0 (fun t => S.Z p (t - p.1.1)) (fun t => S.W p (t - p.1.1)) := by
  have hM := S.motion p
  refine ⟨fun t => (hM.dz _).comp_sub_const t p.1.1, fun t => ?_⟩
  refine ((hM.dv _).comp_sub_const t p.1.1).congr_deriv ?_
  rw [zero_add, add_sub_cancel]

namespace Gates

variable (g : S.Gates)

/-- **Prescribed crossings.**  For every sequence of years with gaps at least `K` there is a
motion, defined for all times, whose consecutive crossings of the plane lie in these years. -/
theorem prescribed_crossings (H : S.Symmetric) : ∃ K : ℕ, ∀ k : ℕ → ℤ,
    (∀ n, k n + K ≤ k (n + 1)) → ∃ (z v : ℝ → ℝ) (t : ℕ → ℝ), Motion S.c 0 z v ∧
      ∀ n, t n < t (n + 1) ∧ t n ∈ Icc (g.α + 2 * π * k n) (g.β + 2 * π * k n) ∧ z (t n) = 0 ∧
        (∀ s ∈ Ioo (t n) (t (n + 1)), z s ≠ 0) ∧
        (∀ R, (∀ s ∈ Ioo (t n) (t (n + 1)), |z s| ≤ R) →
          t (n + 1) - t n ≤ π * √((R ^ 2 + S.M) * √(R ^ 2 + S.M))) := by
  obtain ⟨K, hK⟩ := g.prescribed_returns H
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨p, hp⟩ := hK k hk
  have hret := fun n => (hp n).1
  have hdate (n : ℕ) : (S.land^[n + 1] p).1.1
      = (S.land^[n] p).1.1 + returnTime S.Z (S.land^[n] p) := by
    rw [Function.iterate_succ', Function.comp_apply, land_date (hret n)]
  have hz (n : ℕ) (s : ℝ) : S.Z p ((S.land^[n] p).1.1 + s - p.1.1)
      = (-1) ^ n * S.Z (S.land^[n] p) s := by
    rw [← Z_iterate hret n s]; congr 1; ring
  refine ⟨fun t => S.Z p (t - p.1.1), fun t => S.W p (t - p.1.1), fun n => (S.land^[n] p).1.1,
    motion_date p, fun n => ?_⟩
  obtain ⟨hτ, -, hpos, -⟩ := S.launch.spec (hret n)
  have hin : ∀ s ∈ Ioo ((S.land^[n] p).1.1) ((S.land^[n + 1] p).1.1),
      s - (S.land^[n] p).1.1 ∈ Ioo 0 (returnTime S.Z (S.land^[n] p)) := fun s hs => by
    have h1 := hdate n
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨by simp only [hdate n]; linarith, (hp n).2, ?_, fun s hs => ?_, fun R hR => ?_⟩
  · have := hz n 0
    simpa using this
  · have h1 := hz n (s - (S.land^[n] p).1.1)
    rw [add_sub_cancel] at h1
    have h2 := hpos _ (hin s hs)
    simp only [h1]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h2.ne'
  · have h1 := returnTime_le_of_bounded (hret n) (R := R) fun s hs => by
      have h2 := hR ((S.land^[n] p).1.1 + s) ⟨by linarith [hs.1], by
        show _ < (S.land^[n + 1] p).1.1
        rw [hdate n]; linarith [hs.2]⟩
      simp only [hz n s, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h2
      exact (le_abs_self _).trans h2
    simp only [hdate n]; linarith

include g in
/-- **Oscillatory motions exist.** -/
theorem exists_oscillatory (H : S.Symmetric) : ∃ z v : ℝ → ℝ, Motion S.c 0 z v ∧
    (∀ R T, ∃ t, T ≤ t ∧ R < |z t|) ∧ ∀ T, ∃ t, T ≤ t ∧ z t = 0 := by
  obtain ⟨K, hK⟩ := g.prescribed_crossings H
  -- the gaps grow without bound
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℕ → ℤ, k 0 = 0 ∧ ∀ n, k (n + 1) = k n + (K + n + 1) :=
    ⟨fun n => Nat.rec 0 (fun n x => x + (K + n + 1)) n, rfl, fun _ => rfl⟩
  obtain ⟨z, v, t, hM, ht⟩ := hK k fun n => by rw [hk]; omega
  have hπ := pi_pos
  have hkn (n : ℕ) : (n : ℝ) ≤ k n := by
    induction n with
    | zero => simp [hk0]
    | succ n ih =>
      rw [hk]; push_cast
      have : (0 : ℝ) ≤ K := K.cast_nonneg
      linarith [n.cast_nonneg (α := ℝ)]
  have hlate (T : ℝ) : ∃ N : ℕ, ∀ n ≥ N, T ≤ t n := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((T - g.α) / (2 * π))
    refine ⟨N, fun n hn => ?_⟩
    rw [div_le_iff₀ (by positivity)] at hN
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := (ht n).2.1.1
    have h3 := hkn n
    nlinarith
  refine ⟨z, v, hM, fun R T => ?_, fun T => ?_⟩
  · obtain ⟨N, hN⟩ := hlate T
    obtain ⟨N', hN'⟩ := exists_nat_gt
      ((π * √((R ^ 2 + S.M) * √(R ^ 2 + S.M)) + (g.β - g.α)) / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at hN'
    set n := max N N'
    by_contra hcon
    push Not at hcon
    have h1 := (ht n).2.2.2.2 R fun s hs => hcon s ((hN n (le_max_left _ _)).trans hs.1.le)
    have h2 := (ht n).2.1.2
    have h3 := (ht (n + 1)).2.1.1
    rw [hk] at h3; push_cast at h3
    have h4 : (N' : ℝ) ≤ n := by exact_mod_cast le_max_right N N'
    have h5 : (0 : ℝ) ≤ K := K.cast_nonneg
    nlinarith
  · obtain ⟨N, hN⟩ := hlate T
    exact ⟨t N, hN N le_rfl, (ht N).2.2.1⟩

end Gates

end System

namespace Kepler

variable {e : ℝ} {E : ℝ → ℝ}

/-- The Sitnikov problem with eccentricity `e`. -/
noncomputable def system (K : Kepler e E) : System where
  c := dist2 e E
  m := ((1 - e) / 2) ^ 2
  M := ((1 + e) / 2) ^ 2
  L := 1 / 2
  m_pos := by have : 0 < 1 - e := sub_pos.mpr K.lt_one
              positivity
  lower := K.le_dist2
  upper := K.dist2_le
  lip s t := by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := dist2 e E)
      (f' := fun t => e / 2 * sin (E t)) (C := 1 / 2) (s := univ) (x := t) (y := s)
      (fun x _ => (K.hasDerivAt_dist2 x).hasDerivWithinAt) (fun x _ => by
        have h0 := K.pos
        have h1 := K.lt_one
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < e / 2)]
        have := abs_sin_le_one (E x)
        nlinarith [abs_nonneg (sin (E x))]) (mem_univ _) (mem_univ _)
    simpa [Real.norm_eq_abs] using h

lemma apply_add_two_pi (K : Kepler e E) (t : ℝ) : E (t + 2 * π) = E t + 2 * π :=
  K.apply_eq (by rw [sin_add_two_pi]; linarith [K.eq t])

lemma symmetric (K : Kepler e E) : K.system.Symmetric where
  even := K.dist2_neg
  periodic t := by show dist2 e E _ = dist2 e E _; simp only [dist2, K.apply_add_two_pi,
    cos_add_two_pi]

/-- The gates of the Sitnikov problem are a quarter of a year before and after pericentre. -/
theorem exists_gates (K : Kepler e E) :
    ∃ g : K.system.Gates, g.α = -(π / 2) ∧ g.β = π / 2 := by
  obtain ⟨p, hp1, hp2, -, hp4⟩ := System.exists_critical (S := K.system) (π / 2)
  obtain ⟨q, hq1, -, hq3, hq4⟩ := System.exists_critical (S := K.system) (-(π / 2))
  have hlt : p.1.2 < q.1.2 := by simpa using launch_speed_lt K hp4 hq4
  have hw : 0 < (p.1.2 + q.1.2) / 2 := by linarith [p.2, q.2]
  refine ⟨⟨-(π / 2), π / 2, (p.1.2 + q.1.2) / 2, hw, by linarith [pi_pos], 0, by simp,
    hq3 _ rfl (by show (p.1.2 + q.1.2) / 2 < q.1.2; linarith), fun hr => hp2 ?_⟩, rfl, rfl⟩
  exact (System.returns_of_slower (S := K.system) (p := p) hp1
    (by show p.1.2 ≤ (p.1.2 + q.1.2) / 2; linarith) hr).1

end Kepler

/-- **Oscillatory motions of the Sitnikov problem exist for every eccentricity.** -/
theorem exists_oscillatory {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∃ E z v : ℝ → ℝ, Kepler e E ∧ Motion (dist2 e E) 0 z v ∧
      (∀ R T, ∃ t, T ≤ t ∧ R < |z t|) ∧ ∀ T, ∃ t, T ≤ t ∧ z t = 0 := by
  obtain ⟨E, K⟩ := exists_kepler h0 h1
  obtain ⟨g, -, -⟩ := K.exists_gates
  obtain ⟨z, v, h⟩ := g.exists_oscillatory K.symmetric
  exact ⟨E, z, v, K, h⟩

/-- **Symbolic dynamics of the Sitnikov problem for every eccentricity.**  Every sequence of
years with gaps at least `K` is realised by a motion that crosses the plane of the primaries
within a quarter of a year of the pericentre passages `2π k 0, 2π k 1, …`, and at no other time
after the first crossing. -/
theorem exists_prescribed_crossings {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∃ E : ℝ → ℝ, Kepler e E ∧ ∃ K : ℕ, ∀ k : ℕ → ℤ, (∀ n, k n + K ≤ k (n + 1)) →
      ∃ (z v : ℝ → ℝ) (t : ℕ → ℝ), Motion (dist2 e E) 0 z v ∧
        ∀ n, t n < t (n + 1) ∧ |t n - 2 * π * k n| ≤ π / 2 ∧ z (t n) = 0 ∧
          ∀ s ∈ Ioo (t n) (t (n + 1)), z s ≠ 0 := by
  obtain ⟨E, K⟩ := exists_kepler h0 h1
  obtain ⟨g, hα, hβ⟩ := K.exists_gates
  obtain ⟨N, hN⟩ := g.prescribed_crossings K.symmetric
  refine ⟨E, K, N, fun k hk => ?_⟩
  obtain ⟨z, v, t, hM, ht⟩ := hN k hk
  refine ⟨z, v, t, hM, fun n => ?_⟩
  obtain ⟨h2, h3, h4, h5, -⟩ := ht n
  rw [hα, hβ] at h3
  exact ⟨h2, abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩, h4, h5⟩

end ThreeBody.Sitnikov

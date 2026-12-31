import ThreeBody.SitnikovSize.Clock
import ThreeBody.SitnikovOscillation

/-! Geometry of a positive excursion. No differentiability of the prescribed forcing is used. -/
noncomputable section
open Real Set ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System
namespace ThreeBody.SitnikovSize

variable {S : System} {d : ℝ} {z v : ℝ → ℝ}

def ceiling (S : System) := cut S + 1
def slabTime (S : System) :=
  π * √((ceiling S ^ 2 + S.M) * √(ceiling S ^ 2 + S.M))

lemma slabTime_pos (S : System) : 0 < slabTime S := by
  have := S.M_pos
  unfold slabTime
  positivity

/-- Sturm comparison with an arbitrary nonnegative initial height. -/
lemma in_slab (h : Motion S.c d z v) {a b : ℝ} (ha : 0 ≤ z a)
    (hz : ∀ s ∈ Ioo a b, 0 < z s ∧ z s ≤ ceiling S) :
    b - a ≤ slabTime S := by
  have hm := S.M_pos
  let D := (ceiling S ^ 2 + S.M) * √(ceiling S ^ 2 + S.M)
  have hD : 0 < D := by unfold D; positivity
  let ω := (√D)⁻¹
  have hω : 0 < ω := by unfold ω; positivity
  have hω2 : ω ^ 2 = 1 / D := by unfold ω; rw [inv_pow, sq_sqrt hD.le, one_div]
  have hT : slabTime S = π / ω := by unfold slabTime ω D; rw [div_inv_eq_mul]
  rw [hT]
  by_contra! hcon
  have hT0 : 0 < π / ω := by positivity
  have hh (s) (hs : s ∈ Ioc a (a + π / ω)) := hz s ⟨hs.1, by linarith [hs.2]⟩
  have key := mono_of_deriv
    (f := fun s => z s * (ω * cos (ω * (s - a))) - v s * sin (ω * (s - a)))
    (f' := fun s => sin (ω * (s - a)) * (pull (S.c (d + s)) (z s) - 1 / D * z s))
    (show a ≤ a + π / ω by linarith)
    (fun s _ => ((h.continuous_z.mul (by fun_prop)).sub
      (h.continuous_v.mul (by fun_prop))).continuousAt.continuousWithinAt)
    (fun s _ => by
      have hh1 : HasDerivAt (fun s => ω * (s - a)) ω s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul ω
      refine (((h.dz s).mul (hh1.cos.const_mul ω)).sub ((h.dv' s).mul hh1.sin)).congr_deriv ?_
      rw [← hω2]
      ring)
    (fun s hs => by
      have hh1 := hh s ⟨hs.1, hs.2.le⟩
      have h1 := mul_le_mul_of_nonneg_left (show s - a ≤ π / ω by linarith [hs.2]) hω.le
      rw [mul_div_cancel₀ _ hω.ne'] at h1
      refine mul_nonneg (sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg hω.le (sub_nonneg.mpr hs.1.le)) h1) (sub_nonneg.mpr ?_)
      rw [one_div, inv_mul_eq_div]
      exact pull_ge (S.pos (d + s)) (S.upper _) hh1.1 le_rfl hh1.2)
  have h1 : ω * (π / ω) = π := by field_simp
  simp only [sub_self, mul_zero, sin_zero, cos_zero, mul_one, sub_zero, add_sub_cancel_left,
    h1, cos_pi, sin_pi] at key
  have h2 := (hh _ ⟨by linarith, le_rfl⟩).1
  nlinarith [mul_pos h2 hω, mul_nonneg ha hω.le]

/-- At every time during a returning flight, including descent. -/
lemma energy_upTo {a m t : ℝ} (h : Motion S.c d z v)
    (ham : a ≤ m) (hmt : m ≤ t) (hn : ∀ s ∈ Icc a t, 0 ≤ z s) (hm : v m = 0)
    {i : ℝ} (hi : i ∈ Icc a t) : energy z v S.m i ≤ 0 := by
  have h0 : energy z v S.m m ≤ 0 := by
    have := S.m_pos
    rw [energy, hm, zero_pow (by decide : 2 ≠ 0), zero_div, zero_sub]
    exact neg_nonpos.mpr (by positivity)
  have hv : AntitoneOn v (Icc a t) := fun x hx y hy hxy =>
    h.slowing hxy fun s hs => hn s ⟨hx.1.trans hs.1.le, hs.2.le.trans hy.2⟩
  have hmm : m ∈ Icc a t := ⟨ham, hmt⟩
  apply le_trans _ h0
  rcases le_total i m with him | hmi
  · have hh (s) (hs : s ∈ Ioo i m) : s ∈ Icc a t := ⟨hi.1.trans hs.1.le, hs.2.le.trans hmt⟩
    exact h.energy_mono him (fun s hs => hn _ (hh s hs))
      (fun s hs => hm ▸ hv (hh s hs) hmm hs.2.le)
  · have hh (s) (hs : s ∈ Ioo m i) : s ∈ Icc a t := ⟨ham.trans hs.1.le, hs.2.le.trans hi.2⟩
    have h1 := mono_of_deriv (f := fun s => -energy z v S.m s)
      (f' := fun s => -(z s * v s * (1 / ((z s ^ 2 + S.m) * √(z s ^ 2 + S.m))
        - 1 / ((z s ^ 2 + S.c (d + s)) * √(z s ^ 2 + S.c (d + s)))))) hmi
      (fun s _ => (h.dEnergy S.m_pos s).neg.continuousAt.continuousWithinAt)
      (fun s _ => (h.dEnergy S.m_pos s).neg)
      (fun s hs => by
        have hvs : v s ≤ 0 := by rw [← hm]; exact hv hmm (hh s hs) hs.1.le
        have hc := S.m_pos
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hn _ (hh s hs)) hvs)
          (sub_nonneg.mpr (inv_mono (by positivity) (by linarith [S.lower (d + s)])))))
    exact neg_le_neg_iff.mp h1

lemma speed_height {i : ℝ} (h : energy z v S.m i ≤ 0) : z i * v i ^ 2 ≤ 2 := by
  have hm := S.m_pos
  have hs : 0 < √(z i ^ 2 + S.m) := by positivity
  have h1 := (le_div_iff₀ hs).mp (sub_nonpos.mp h)
  have h2 := (le_abs_self (z i)).trans (abs_le_sqrt_add hm)
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (v i))]

lemma speed_scaled {r z v : ℝ} (hr : 0 < r) (hrz : r ≤ z) (h : z * v ^ 2 ≤ 2) :
    |b r * v| ≤ 1 := by
  have h1 : (b r * v) ^ 2 ≤ 1 := by
    rw [mul_pow, b_sq hr]
    nlinarith [mul_le_mul_of_nonneg_right hrz (sq_nonneg v)]
  exact abs_le_of_sq_le_sq (by rw [one_pow]; exact h1) (by norm_num)

/-- A convenient form of the Kepler upper bound on the apex. -/
lemma peak_bound (h : Motion S.c d z v) (hz : z 0 = 0) {m : ℝ} (hm : 0 ≤ m)
    (hn : ∀ i ∈ Ioc 0 m, 0 < z i) (hs : ∀ i ∈ Icc 0 m, z i * v i ^ 2 ≤ 2) :
    z m ^ 3 ≤ (3 * m) ^ 2 := by
  have hh (t) (ht : t ∈ Ioo 0 m) : HasDerivAt (fun s => z s * √(z s))
      (3 / 2 * √(z t) * v t) t := by
    have hp := hn t ⟨ht.1, ht.2.le⟩
    refine ((h.dz t).mul ((h.dz t).sqrt hp.ne')).congr_deriv ?_
    have hr := sqrt_pos.mpr hp
    field_simp
    nlinarith only [congrArg (fun x => x * v t) (sq_sqrt hp.le)]
  have key := mono_of_deriv (f := fun i => 3 * i - z i * √(z i))
    (f' := fun i => 3 * 1 - 3 / 2 * √(z i) * v i) hm
    (fun i _ => ((continuous_const.mul continuous_id).sub
      (h.continuous_z.mul h.continuous_z.sqrt)).continuousAt.continuousWithinAt)
    (fun i hi => ((hasDerivAt_id i).const_mul 3).sub (hh i hi))
    (fun i hi => by
      have hi' := Ioo_subset_Icc_self hi
      have h2 : (√(z i) * v i) ^ 2 ≤ 2 := by rw [mul_pow, sq_sqrt (hn i ⟨hi.1, hi.2.le⟩).le]; exact hs i hi'
      nlinarith [sq_nonneg (√(z i) * v i - 2)])
  simp only [hz, mul_zero, zero_mul, sub_zero] at key
  have hnm : 0 ≤ z m := by
    rcases hm.eq_or_lt with he | he
    · rw [← he, hz]
    · exact (hn m ⟨he, le_rfl⟩).le
  rw [← cube_eq hnm]
  exact pow_le_pow_left₀ (by positivity) (sub_nonneg.mp key) 2

end ThreeBody.SitnikovSize

import ThreeBody.ShiftMotions
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Summary: tilted distance functions, homographic polygons

* `System.Symmetric.main`: `c` even, `2π`-periodic, `c s ≤ c (π - s)` on `[0, π/2]`, not always
  with equality, and `c ≤ 7`.  Then all conclusions hold.
* `homographic`: `c = a² (1 - e cos E)²`, every `0 < e < 1` with `a² (1 + e)² ≤ 7`.
* `polygon`: `N` equal primaries on homographic ellipses, `2 ≤ N ≤ 2900`, every `0 < e < 1`.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

/-- What is proved about the motions on the axis when the squared distance of the primaries is
`c`: crossings of the plane prescribed in the past and in the future; the sixteen combinations of
final motions; oscillatory initial states are nonempty, nowhere dense and contained in the closure
of the escaping ones, at every date. -/
structure Rich (c : ℝ → ℝ) : Prop where
  crossings : ∃ φ ∈ Ioo 0 π, ∃ K : ℕ, ∀ k : ℤ → ℤ, (∀ n, k n + K ≤ k (n + 1)) →
    ∃ (z v : ℝ → ℝ) (t : ℤ → ℝ), Motion c 0 z v ∧
      ∀ n, t n < t (n + 1) ∧ |t n - 2 * π * k n| ≤ φ ∧ z (t n) = 0 ∧
        ∀ s ∈ Ioo (t n) (t (n + 1)), z s ≠ 0
  final : ∀ F G : Final, ∃ z v, Motion c 0 z v ∧ F.Holds z v ∧
    G.Holds (fun t => z (-t)) (fun t => v (-t))
  constraint : ∀ d, (Oscillatory c d).Nonempty ∧ Oscillatory c d ⊆ closure (Escaping c d) ∧
    interior (closure (Oscillatory c d)) = ∅

namespace System

variable {S : System}

/-- **Main theorem.** -/
theorem Symmetric.main (H : S.Symmetric) (hS : S.Tilted) (hM : S.M ≤ 7) :
    Rich S.c ∧ 1 ≤ dimH S.oscillatorySet := by
  obtain ⟨φ, hφ, h⟩ := H.speed_lt hS hM
  obtain ⟨g, hα, hβ⟩ := gates_of_speed_lt hφ h
  refine ⟨⟨⟨φ, hφ, ?_⟩, g.exists_final_motions H, g.constraint_plane H⟩, g.one_le_dimH H⟩
  obtain ⟨N, hN⟩ := g.prescribed_two_sided H
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨x, hx⟩ := hN k hk
  have hx' := fun n => (⟨(hx n).1, (hx n).2.1⟩ : _ ∧ _)
  refine ⟨_, _, fun n => (x n).1.1, motion_date (S := S) (x 0), fun n => ?_⟩
  obtain ⟨hret, hland, hyear⟩ := hx n
  obtain ⟨c, hc, hZ⟩ := Z_two_sided hx' n
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨hτ, -, hpos, -⟩ := S.launch.spec hret
  have hd := land_date hret
  rw [hland] at hd
  rw [Gates.year, hα, hβ] at hyear
  refine ⟨by linarith, abs_le.mpr ⟨by linarith [hyear.1], by linarith [hyear.2]⟩, ?_,
    fun s hs => ?_⟩
  · have := hZ 0
    simpa using this
  · have h2 := hZ (s - (x n).1.1)
    have h3 : (x n).1.1 - (x 0).1.1 + (s - (x n).1.1) = s - (x 0).1.1 := by ring
    rw [h3] at h2
    simp only [h2]
    exact mul_ne_zero hc0 (hpos _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).ne'

end System

/-- **Theorem without auxiliary structures.**  Let `c` be Lipschitz, even, `2π`-periodic,
`0 < c ≤ 7`, nondecreasing on `[0, π]` and not constant. -/
theorem rich_of_monotone {c : ℝ → ℝ} {L : ℝ} (hlip : ∀ s t, |c s - c t| ≤ L * |s - t|)
    (hpos : ∀ t, 0 < c t) (hle : ∀ t, c t ≤ 7) (heven : ∀ t, c (-t) = c t)
    (hper : ∀ t, c (t + 2 * π) = c t) (hmono : MonotoneOn c (Icc 0 π))
    (hne : ∃ s t, c s ≠ c t) : Rich c := by
  -- the smallest value is `c 0`
  have hmin : ∀ t, c 0 ≤ c t := fun t => by
    have hπ := pi_pos
    have hP : Function.Periodic c (2 * π) := hper
    obtain ⟨s, hs, hst⟩ := hP.exists_mem_Ico two_pi_pos t (-π)
    rw [hst]
    rcases le_total 0 s with h | h
    · exact hmono ⟨le_rfl, hπ.le⟩ ⟨h, by linarith [hs.2]⟩ h
    · rw [← heven s]
      exact hmono ⟨le_rfl, hπ.le⟩ ⟨by linarith, by linarith [hs.1]⟩ (by linarith)
  let S : System := ⟨c, c 0, 7, L, hpos 0, hmin, hle, hlip⟩
  have H : S.Symmetric := ⟨heven, hper⟩
  exact (H.main (H.tilted hmono hne) le_rfl).1

/-! ### Homographic primaries -/

namespace Kepler

variable {e : ℝ} {E : ℝ → ℝ}

/-- Primaries on ellipses of eccentricity `e` and semi-major axis `a`. -/
noncomputable def scaled (K : Kepler e E) {a : ℝ} (ha : 0 < a) : System where
  c := fun t => (a * (1 - e * cos (E t))) ^ 2
  m := (a * (1 - e)) ^ 2
  M := (a * (1 + e)) ^ 2
  L := (2 * a) ^ 2 * (1 / 2)
  m_pos := by have : 0 < 1 - e := sub_pos.mpr K.lt_one
              positivity
  lower t := by
    have h := K.le_dist2 t
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg (2 * a))
    unfold dist2 at h1; linarith
  upper t := by
    have h := K.dist2_le t
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg (2 * a))
    unfold dist2 at h1; linarith
  lip s t := by
    have h : |dist2 e E s - dist2 e E t| ≤ 1 / 2 * |s - t| := K.system.lip s t
    have h2 : (a * (1 - e * cos (E s))) ^ 2 - (a * (1 - e * cos (E t))) ^ 2
        = (2 * a) ^ 2 * (dist2 e E s - dist2 e E t) := by unfold dist2; ring
    rw [h2, abs_mul, abs_of_nonneg (sq_nonneg (2 * a)), mul_assoc]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg (2 * a))

lemma scaled_c (K : Kepler e E) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (K.scaled ha).c t = (2 * a) ^ 2 * dist2 e E t := by
  show (a * (1 - e * cos (E t))) ^ 2 = _
  unfold dist2; ring

lemma scaled_symmetric (K : Kepler e E) {a : ℝ} (ha : 0 < a) : (K.scaled ha).Symmetric where
  even t := by rw [scaled_c, scaled_c, K.dist2_neg]
  periodic t := by
    have h : dist2 e E (t + 2 * π) = dist2 e E t := K.symmetric.periodic t
    rw [scaled_c, scaled_c, h]

lemma scaled_tilted (K : Kepler e E) {a : ℝ} (ha : 0 < a) : (K.scaled ha).Tilted := by
  have hπ := pi_pos
  refine (K.scaled_symmetric ha).tilted (fun s hs t ht hst => ?_) ⟨0, π, ?_⟩
  · rw [scaled_c, scaled_c]
    exact mul_le_mul_of_nonneg_left (K.dist2_mono hs.1 hst ht.2) (sq_nonneg _)
  · rw [scaled_c, scaled_c]
    have h0 := K.pos
    have h1 := K.lt_one
    have h2 : dist2 e E 0 < dist2 e E π := by
      simp only [dist2, K.apply_zero, K.apply_pi, cos_zero, cos_pi]
      refine pow_lt_pow_left₀ ?_ ?_ two_ne_zero <;> linarith
    exact (mul_lt_mul_of_pos_left h2 (by positivity)).ne

end Kepler

/-- **Homographic primaries.**  Every eccentricity `0 < e < 1` and every semi-major axis `a` with
`a² (1 + e)² ≤ 7`; units: period `2π`, attraction `1/r²` at large distance `r`. -/
theorem homographic {e a : ℝ} (h0 : 0 < e) (h1 : e < 1) (ha : 0 < a)
    (h : (a * (1 + e)) ^ 2 ≤ 7) :
    ∃ E : ℝ → ℝ, Kepler e E ∧ Rich fun t => (a * (1 - e * cos (E t))) ^ 2 := by
  obtain ⟨E, K⟩ := exists_kepler h0 h1
  exact ⟨E, K, ((K.scaled_symmetric ha).main (K.scaled_tilted ha) h).1⟩

/-- The sum of the attractions in a regular polygon, bounded by a harmonic number. -/
lemma sum_inv_sin_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Ico 1 N, 1 / sin (π * k / N) ≤ N * (1 + log N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hπ := pi_pos
  have key : ∀ k ∈ Finset.Ico 1 N, 1 / sin (π * k / N) ≤ N / 2 * (1 / k) + N / 2 * (1 / (N - k)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk.2
    have hk0 : (0 : ℝ) < k := by linarith
    have hNk : (0 : ℝ) < N - k := by linarith
    -- Jordan's inequality on either half
    have hj : ∀ x : ℝ, 0 < x → 2 * x ≤ N → 1 / sin (π * x / N) ≤ N / 2 * (1 / x) := by
      intro x hx hxN
      have h1 : 2 / π * (π * x / N) ≤ sin (π * x / N) := by
        refine mul_le_sin (by positivity) ?_
        rw [div_le_div_iff₀ hN0 two_pos]; nlinarith
      have h2 : 2 / π * (π * x / N) = 2 * x / N := by field_simp
      rw [h2] at h1
      refine (one_div_le_one_div_of_le (by positivity) h1).trans_eq ?_
      field_simp
    rcases le_total (2 * (k : ℝ)) N with h | h
    · have h1 := hj k hk0 h
      have : 0 ≤ (N : ℝ) / 2 * (1 / (N - k)) := by positivity
      linarith
    · have h1 := hj (N - k) hNk (by linarith)
      have h2 : sin (π * (N - k) / N) = sin (π * k / N) := by
        rw [← sin_pi_sub]; congr 1; field_simp; ring
      rw [h2] at h1
      have : 0 ≤ (N : ℝ) / 2 * (1 / k) := by positivity
      linarith
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / k ≤ 1 + log N := by
    have h2 := harmonic_le_one_add_log N
    refine le_trans ?_ h2
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico 1 N) (t := Finset.Icc 1 N)
      (f := fun k : ℕ => (1 : ℝ) / k) (fun k hk => ?_) (fun k _ _ => by positivity) |>.trans ?_
    · rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
    · simp
  have h3 : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (N - k) = ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / k := by
    have h4 := Finset.sum_Ico_reflect (fun k : ℕ => (1 : ℝ) / k) 1 (n := N) (m := N) (by omega)
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [Nat.cast_sub hk.2.le]
  rw [h3]
  nlinarith

/-- **Regular polygons.**  `N` bodies of mass `1/N` on homographic ellipses of eccentricity `e` and
period `2π` have the semi-major axis `a` with `a³ = (4N)⁻¹ ∑ 1/sin(πk/N)`.  For `2 ≤ N ≤ 2900` and
every `0 < e < 1` the motions of a massless body on the axis are rich. -/
theorem polygon {N : ℕ} (hN : 2 ≤ N) (hN' : N ≤ 2900) {e a : ℝ} (h0 : 0 < e) (h1 : e < 1)
    (ha : 0 < a) (haN : a ^ 3 = (∑ k ∈ Finset.Ico 1 N, 1 / sin (π * k / N)) / (4 * N)) :
    ∃ E : ℝ → ℝ, Kepler e E ∧ Rich fun t => (a * (1 - e * cos (E t))) ^ 2 := by
  refine homographic h0 h1 ha ?_
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2 : log N ≤ 8 := by
    rw [log_le_iff_le_exp hN0]
    have h3 : (N : ℝ) ≤ 2900 := by exact_mod_cast hN'
    have h4 : (2.718 : ℝ) ^ 8 ≤ exp 1 ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by have := exp_one_gt_d9; linarith) 8
    rw [← exp_natCast_mul] at h4
    norm_num at h4 ⊢; linarith
  have h3 : a ^ 3 ≤ 9 / 4 := by
    rw [haN, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := sum_inv_sin_le hN
    nlinarith
  have h4 : a ≤ 1.3105 := by
    by_contra hc
    have := pow_lt_pow_left₀ (not_le.mp hc) (by norm_num) three_ne_zero
    norm_num at this h3; linarith
  have h5 : a * (1 + e) ≤ 1.3105 * 2 := mul_le_mul h4 (by linarith) (by linarith) (by norm_num)
  refine (pow_le_pow_left₀ (by positivity) h5 2).trans (by norm_num)

/-- The Sitnikov problem itself: all sixteen combinations, for every eccentricity. -/
theorem sitnikov_rich {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∃ E : ℝ → ℝ, Kepler e E ∧ Rich (dist2 e E) := by
  obtain ⟨E, K, h⟩ := homographic (a := 1 / 2) h0 h1 (by norm_num) (by nlinarith)
  have h2 : dist2 e E = fun t => (1 / 2 * (1 - e * cos (E t))) ^ 2 := by
    funext t; unfold dist2; ring
  exact ⟨E, K, h2 ▸ h⟩

end ThreeBody.Sitnikov

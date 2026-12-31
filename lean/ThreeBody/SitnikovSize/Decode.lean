import ThreeBody.SitnikovSize.Landing
import ThreeBody.SitnikovSize.Schedule
import ThreeBody.ShiftMotions
import ThreeBody.SitnikovDimension

/-! A code only prescribes intervals of flight times. Absolute dates can vary. -/
noncomputable section
open Real Set Filter Topology ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System
namespace ThreeBody.SitnikovSize

variable {S : System} {R W : ℝ} {p q : Start} {i j : ℕ}

def Fits (S : System) (R W : ℝ) (p : Start) (i : ℕ) :=
  Returns S.Z p ∧ |returnTime S.Z p - R * ((i : ℝ) + 1)| ≤ W

def Tracks (S : System) (R W : ℝ) (p : Start) (k : ℕ → ℕ) :=
  ∀ n : ℕ, Fits S R W (S.land^[n] p) (k n)

lemma tracks_oscillatory {k : ℕ → ℕ} (h : Tracks S R W p k) (hr : 0 < R)
    (hu : ∀ m j : ℕ, ∃ n ≥ m, j ≤ k n) : S.Oscillatory p := by
  apply mem_oscillatory_iff.mp
  refine ⟨fun n => (h n).1, fun T => ?_⟩
  rw [frequently_atTop]
  intro m
  obtain ⟨j, hj⟩ := exists_nat_ge ((T + W) / R)
  obtain ⟨n, hn, hn'⟩ := hu m j
  have hh : (j : ℝ) ≤ k n := by exact_mod_cast hn'
  rw [div_le_iff₀ hr] at hj
  exact ⟨n, hn, by nlinarith [(abs_le.mp (h n).2).1]⟩

lemma truncated_date {p q : Start} (h : truncated p q < 1) : |p.1.1 - q.1.1| < 1 := by
  have h1 := (min_lt_iff.mp h).resolve_left (lt_irrefl _)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h1
  exact (le_max_left _ _).trans_lt h1

lemma distinct_windows (hr : 2 * W + 2 ≤ R) (hw : 0 ≤ W)
    (hp : Fits S R W p i) (hq : Fits S R W q j) (hij : i ≠ j) :
    1 ≤ truncated p q ∨ 1 ≤ truncated (S.land p) (S.land q) := by
  by_contra! hcon
  have hd := abs_lt.mp (truncated_date hcon.1)
  have he := abs_lt.mp (truncated_date hcon.2)
  rw [land_date hp.1, land_date hq.1] at he
  have ht := abs_le.mp hp.2
  have hu := abs_le.mp hq.2
  have hR : 0 ≤ R := by linarith
  rcases lt_or_gt_of_ne hij with h | h
  · have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left h1 hR]
  · have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left h1 hR]

/-- An interface between physical flight times and symbolic coding. -/
structure Window (S : System) (R W : ℝ) where
  R_pos : 0 < R
  W_nonneg : 0 ≤ W
  separated : 2 * W + 2 ≤ R
  A : ℝ
  A_ge : 1 ≤ A
  step : ∀ p q i j, Fits S R W p i → Fits S R W q j →
    truncated (S.land p) (S.land q) ≤ max (factor A i) (factor A j) * truncated p q

lemma window_exists (H : S.Symmetric) {W : ℝ} (hw : 0 ≤ W) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, Nonempty (Window S R W) := by
  obtain ⟨T, ht, L, hl, h⟩ := landing_modulus H
  refine ⟨2 * W + 2 + T, fun R hR => ?_⟩
  have hr : 1 ≤ R := by linarith
  have hr' : 0 < R := by linarith
  have hL : 0 ≤ L := by linarith
  let A := L * (6 * R) ^ (5 / 3 : ℝ)
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le hl
    (Real.one_le_rpow (by linarith) (by norm_num))
  refine ⟨⟨hr', hw, by linarith, A, ha, ?_⟩⟩
  intro p q i j hp hq
  have hlow (r : Start) (k : ℕ) (hk : Fits S R W r k) : T ≤ returnTime S.Z r := by
    linarith [(abs_le.mp hk.2).1, mul_nonneg hr'.le (Nat.cast_nonneg (α := ℝ) k)]
  let m := max i j
  let U := 2 * R * ((m : ℝ) + 1)
  have hupp (r : Start) (k : ℕ) (hk : Fits S R W r k) (hm : k ≤ m) :
      returnTime S.Z r ≤ U := by
    have hh : (k : ℝ) ≤ m := by exact_mod_cast hm
    unfold U
    linarith [(abs_le.mp hk.2).2, mul_le_mul_of_nonneg_left hh hr'.le,
      mul_nonneg hr'.le (Nat.cast_nonneg (α := ℝ) m)]
  have he : L * cost U = factor A m := by
    unfold cost U factor A
    rw [show 3 * (2 * R * ((m : ℝ) + 1)) = 6 * R * (m + 1) by ring,
      mul_rpow (by positivity) (by positivity), mul_assoc]
  have h1 := h p q hp.1 hq.1 (hlow _ _ hp) (hlow _ _ hq) U (hupp _ _ hp (le_max_left _ _))
    (hupp _ _ hq (le_max_right _ _))
  rw [he, mul_comm, show factor A m = max (factor A i) (factor A j) from (factor_mono ha).map_max] at h1
  exact h1

namespace Window
variable (V : Window S R W) {s : ℝ}

/-- The inverse code is Hölder, with no invariant foliation or injectivity hypothesis. -/
theorem inverse_holder (hs : 0 < s) (F : Schedule (fun i => factor V.A i ^ s))
    {x y : UnitI} (hp : Tracks S R W p (F.code x)) (hq : Tracks S R W q (F.code y)) :
    gap x y ≤ F.constant * truncated p q ^ s := by
  let δ n := truncated (S.land^[n] p) (S.land^[n] q) ^ s
  apply F.decode (fun i => one_le_rpow (factor_ge V.A_ge i) hs.le) x y δ
    (fun _ => rpow_nonneg (truncated_nonneg _ _) _)
  · intro n
    have h1 := V.step _ _ _ _ (hp n) (hq n)
    have h2 := Real.rpow_le_rpow (truncated_nonneg _ _) h1 hs.le
    have h3 := zero_le_one.trans (factor_ge V.A_ge (F.code x n))
    have h4 := zero_le_one.trans (factor_ge V.A_ge (F.code y n))
    rw [mul_rpow (le_max_of_le_left h3) (truncated_nonneg _ _)] at h2
    unfold δ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (truncated_nonneg _ _) _))
    rcases le_total (factor V.A (F.code x n)) (factor V.A (F.code y n)) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  · intro n hn
    rcases distinct_windows V.separated V.W_nonneg (hp n) (hq n) hn with h | h
    · exact Or.inl (one_le_rpow h hs.le)
    · right
      unfold δ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact one_le_rpow h hs.le

end Window
end ThreeBody.SitnikovSize

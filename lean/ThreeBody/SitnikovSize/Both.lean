import ThreeBody.SitnikovSize.Decode
import ThreeBody.SitnikovSize.Size

/-! Simultaneous coding in both time directions at a crossing of the plane. -/
noncomputable section
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System
open scoped ENNReal
namespace ThreeBody.SitnikovSize

variable {S : System} {R W : ℝ} {p q : Start}

/-- The launch time is lifted to ℝ. Positive velocity is measured at the plane.
The backward behavior is stated for the very same solution. -/
def PastOsc (S : System) (p : Start) :=
  (∀ R T, ∃ t, T ≤ t ∧ R < |S.Z p (-t)|) ∧ ∀ T, ∃ t, T ≤ t ∧ S.Z p (-t) = 0

def bothSet (S : System) (I : Set ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ I ∧ ∃ hv : 0 < x.2, S.Oscillatory ⟨x,hv⟩ ∧ PastOsc S ⟨x,hv⟩}

lemma past_rev (H : S.Symmetric) (h : S.Oscillatory (rev p)) : PastOsc S p := by
  constructor
  · intro R T
    obtain ⟨t, ht, h1⟩ := h.1 R T
    exact ⟨t, ht, by rwa [(H.Z_rev p t).1, abs_neg]⟩
  · intro T
    obtain ⟨t, ht, h1⟩ := h.2 T
    exact ⟨t, ht, by rw [(H.Z_rev p t).1, h1, neg_zero]⟩

lemma years (K : ℕ) (u : ℕ → ℕ) :
    ∃ a : ℕ → ℤ, a 0 = 0 ∧ (∀ n, a n + K ≤ a (n+1)) ∧
      ∀ n, a (n+1) = a n + (K : ℤ) * (u n + 1) := by
  let a := fun n => Nat.rec (motive := fun _ => ℤ) 0 (fun i z => z + K * (u i + 1 : ℤ)) n
  have he (n) : a (n+1) = a n + (K : ℤ) * (u n + 1) := rfl
  refine ⟨a, rfl, fun n => ?_, he⟩
  rw [he]
  have h : (0 : ℤ) ≤ K * (u n : ℤ) := by positivity
  linarith

lemma tracks_years (g : S.Gates) {K : ℕ} {u : ℕ → ℕ} {a : ℕ → ℤ} {b : ℤ}
    (ha : ∀ n, a (n+1) = a n + (K : ℤ) * (u n + 1))
    (h : ∀ n, Returns S.Z (S.land^[n] p) ∧ (S.land^[n] p).1.1 ∈ g.year (a n + b)) :
    Tracks S (2 * π * K) (g.β - g.α) p u := by
  intro n
  refine ⟨(h n).1, ?_⟩
  have h1 := g.date_flight (k := fun n => a n + b) h n
  rw [ha] at h1
  push_cast at h1
  convert h1 using 3
  ring

lemma both_realise (g : S.Gates) (H : S.Symmetric) {k K : ℕ} (hk : k ≤ K)
    (hK : ∀ a : ℤ → ℤ, (∀ n, a n + k ≤ a (n + 1)) →
      ∃ x : ℤ → Start, ∀ n, Returns S.Z (x n) ∧ S.land (x n) = x (n + 1) ∧
        (x n).1.1 ∈ g.year (a n)) (u v : ℕ → ℕ) :
    ∃ p : Start, p.1.1 ∈ Icc g.α g.β ∧
      Tracks S (2 * π * K) (g.β - g.α) p u ∧
      Tracks S (2 * π * K) (g.β - g.α) (rev p) v := by
  obtain ⟨a, ha0, ha, ha'⟩ := years K u
  obtain ⟨b, hb0, hb, hb'⟩ := years K v
  obtain ⟨m, hm, hma, hmb⟩ := Gates.exists_glued ha0 hb0 ha hb
  obtain ⟨x, hx⟩ := hK m fun n => by have := hm n; omega
  have h1 : ∀ n : ℕ, S.land^[n] (x 0) = x n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, (hx n).2.1]
      push_cast
      rfl
  refine ⟨x 0, ?_, tracks_years g (b := 0) ha' (fun n => ?_),
    tracks_years g (b := -g.j) hb' (fun n => ?_)⟩
  · have h0 := hma 0
    simp [ha0] at h0
    simpa [Gates.year, h0] using (hx 0).2.2
  · rw [h1, add_zero, ← hma]
    exact ⟨(hx n).1, (hx n).2.2⟩
  · obtain ⟨h2, h3, h4⟩ := g.backwards H hx n
    rw [h2]
    rw [hmb, neg_neg] at h4
    exact ⟨h3, h4⟩

lemma truncated_rev (p q : Start) : truncated (rev p) (rev q) = truncated p q := by
  simp only [truncated, rev, Prod.dist_eq, dist_neg_neg]

lemma Window.full_distance (V : Window S R W) {s : ℝ} (hs : 0 < s)
    (F : Schedule (fun i => factor V.A i ^ s)) {x y : UnitI}
    (hp : Tracks S R W p (F.code x)) (hq : Tracks S R W q (F.code y)) :
    gap x y ≤ F.constant * dist p.1 q.1 ^ s :=
  (V.inverse_holder hs F hp hq).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (truncated_nonneg p q) (min_le_right _ _) hs.le)
    (zero_le_one.trans F.constant_ge))

lemma yield_both (H : S.Symmetric) (I : Set ℝ) (V : Window S R W)
    (realise : ∀ u v : ℕ → ℕ, ∃ p : Start, p.1.1 ∈ I ∧
      Tracks S R W p u ∧ Tracks S R W (rev p) v)
    {s : ℝ} (hs : 0 < s) (F : Schedule (fun i => factor V.A i ^ s)) :
    ENNReal.ofReal (s + s) ≤ dimH (bothSet S I) := by
  choose f hf h₁ h₂ using fun i : UnitI × UnitI => realise (F.code i.1) (F.code i.2)
  have hc := zero_lt_one.trans_le F.constant_ge
  refine dimension_square hs hs hc hc (fun i => (f i).1) (fun i => ?_) (fun i j => ?_) (fun i j => ?_)
  · exact ⟨hf i, (f i).2, tracks_oscillatory (h₁ i) V.R_pos (F.unbounded _),
      past_rev H (tracks_oscillatory (h₂ i) V.R_pos (F.unbounded _))⟩
  · exact V.full_distance hs F (h₁ i) (h₁ j)
  · have hh := V.inverse_holder hs F (h₂ i) (h₂ j)
    rw [truncated_rev] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hc.le)

theorem both_dimension (g : S.Gates) (H : S.Symmetric) :
    ENNReal.ofReal (6 / 5) < dimH (bothSet S (Icc g.α g.β)) := by
  obtain ⟨k, hk⟩ := g.prescribed_two_sided H
  obtain ⟨R₀, hR⟩ := window_exists H (sub_nonneg.mpr g.lt.le)
  obtain ⟨K, hK⟩ := exists_nat_ge (max (k : ℝ) (R₀ / (2 * π)))
  have hkK : k ≤ K := by exact_mod_cast (le_max_left _ _).trans hK
  have hR' := (div_le_iff₀ two_pi_pos).mp ((le_max_right _ _).trans hK)
  obtain ⟨V⟩ := hR (2 * π * K) (by linarith)
  obtain ⟨s, hs, ⟨F⟩⟩ := strict_schedule V.A_ge
  exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by linarith [hs.1] : 0 < s + s) |>.mpr
    (by linarith [hs.1])) (yield_both H _ V (both_realise g H hkK hk) (by linarith [hs.1] : 0 < s) F)

/-- A bounded date interval, all noncircular elliptic eccentricities, both time directions. -/
theorem kepler_both {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ENNReal.ofReal (6 / 5) < dimH (bothSet K.system (Icc (-(π / 2)) (π / 2))) := by
  obtain ⟨g, ha, hb⟩ := K.exists_gates
  rw [← ha, ← hb]
  exact both_dimension g K.symmetric

end ThreeBody.SitnikovSize

import ThreeBody.SitnikovSize.Local

/-!
A finite tail alphabet. The decoding estimate for one-sided bounded itineraries
uses neither the schedule of compulsory long flights nor a uniqueness theorem.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
namespace ThreeBody.SitnikovSize.Cross

variable {S : System} {R W s : ℝ} {p q : Start} {N : ℕ}

def itinerary {P : ℕ → ℝ} (a : Alphabet P) (x : UnitI) (n : ℕ) :=
  a.digit (a.shift^[n] x)

/-- A finite choice of flight windows with a single inverse Hölder exponent. -/
theorem finite_decoder (V : Window S R W) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∃ N : ℕ, ∃ D > 0, ∃ u : UnitI → ℕ → ℕ,
      (∀ x n, u x n < N) ∧ ∀ x y p q, Tracks S R W p (u x) → Tracks S R W q (u y) →
        gap x y ≤ D * truncated p q ^ s := by
  obtain ⟨s,hs,N,hN⟩ := finite_pressure V.A_ge
  have hs₀ : 0 < s := by linarith [hs.1]
  have hw (i) := one_le_rpow (factor_ge V.A_ge i) hs₀.le
  obtain ⟨a,ha⟩ := alphabet_of_sum (P := fun i => 2 * factor V.A i ^ s)
    (fun i => by linarith [hw i]) hN
  let D := factor V.A N ^ s
  have hd : 1 ≤ D := hw N
  have hd₀ := zero_lt_one.trans_le hd
  refine ⟨s,hs,N,D,hd₀,itinerary a,fun _ _ => ha _,?_⟩
  intro x y p q hp hq
  let δ (n : ℕ) := truncated (S.land^[n] p) (S.land^[n] q) ^ s
  let G (n : ℕ) := gap (a.shift^[n] x) (a.shift^[n] y)
  have hn (n) : 0 ≤ δ n := rpow_nonneg (truncated_nonneg _ _) _
  have step (n : ℕ) :
      δ (n+1) ≤ (max (factor V.A (itinerary a x n)) (factor V.A (itinerary a y n))) ^ s * δ n := by
    have hh := rpow_le_rpow (truncated_nonneg _ _) (V.step _ _ _ _ (hp n) (hq n)) hs₀.le
    rw [mul_rpow (le_max_of_le_left (zero_le_one.trans (factor_ge V.A_ge _)))
      (truncated_nonneg _ _)] at hh
    simpa only [δ, Function.iterate_succ_apply'] using hh
  by_contra! hcon
  have bad (n : ℕ) : D * δ n < G n ∧ 2 ^ n * gap x y ≤ G n := by
    induction n with
    | zero => exact ⟨hcon,by simp [G]⟩
    | succ n ih =>
      have he : itinerary a x n = itinerary a y n := by
        by_contra hne
        have hδ : 1 ≤ D * δ n := by
          rcases distinct_windows V.separated V.W_nonneg (hp n) (hq n) hne with h | h
          · exact one_le_mul_of_one_le_of_one_le hd (one_le_rpow h hs₀.le)
          · have h' : 1 ≤ δ (n+1) := by
              unfold δ
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact one_le_rpow h hs₀.le
            refine h'.trans ((step n).trans (mul_le_mul_of_nonneg_right ?_ (hn n)))
            exact rpow_le_rpow (le_max_of_le_left (zero_le_one.trans (factor_ge V.A_ge _)))
              (max_le (factor_mono V.A_ge (ha _).le) (factor_mono V.A_ge (ha _).le)) hs₀.le
        exact (hδ.trans_lt ih.1).not_ge (gap_le _ _)
      have hh := step n
      rw [← he, max_self] at hh
      have h₁ : 2 * factor V.A (itinerary a x n) ^ s * G n ≤ G (n+1) := by
        unfold G
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact a.weight _ _ he
      have h₂ : 2 * G n ≤ G (n+1) := by
        unfold G
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact a.stretch _ _ he
      have h₃ := mul_lt_mul_of_pos_left ih.1 (zero_lt_one.trans_le (hw (itinerary a x n)))
      have h₄ := mul_le_mul_of_nonneg_left hh hd₀.le
      constructor
      · linarith only [h₁,h₃,h₄,mul_nonneg hd₀.le (hn (n+1))]
      · rw [pow_succ]
        linarith only [ih.2,h₂]
  have hg := lt_of_le_of_lt (mul_nonneg hd₀.le (hn 0)) (bad 0).1
  change 0 < gap x y at hg
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1 / gap x y) (by norm_num : (1:ℝ) < 2)
  exact ((div_lt_iff₀ hg).mp h).not_ge ((bad n).2.trans (gap_le _ _))

end ThreeBody.SitnikovSize.Cross

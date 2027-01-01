import ThreeBody.SitnikovSize.RareDigitThreshold

/-!
Prepending either one or two fixed flights selects the preferred sign.
The two possible prefixes have a common bound for the inverse estimate.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit.Block
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour Tracking RareFlight

def loss (E : Set ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ T : ℝ in atTop, T-occupation E T ≤ C*gauge T

def launchBias (S : System) (a : ℝ) (p : Start) : Prop :=
  ∀ H > 0, ∀ V > 0, loss (sector S p a H V)

def word (a : ℝ) (u : ℕ → ℕ) :=
  if a = 1 then prepend u else prepend (prepend u)

variable {a b s C R W : ℝ} {S : System} {p q : Start} {x y : UnitI} {u v : ℕ → ℕ}

lemma loss.translated {E F : Set ℝ} (he : loss E) (h : ∀ t, t ∈ F ↔ a+t ∈ E) : loss F := by
  obtain ⟨C,hC,h₀⟩ := he
  refine ⟨C+2*|a|,by positivity,?_⟩
  filter_upwards [h₀,eventually_ge_atTop (0:ℝ)] with T ht hT
  have hh := (abs_le.mp (occ_translated h T)).1
  have ha := le_mul_of_one_le_right (show 0 ≤ 2*|a| by positivity) (gauge_ge hT)
  linarith only [ht,hh,ha]

lemma launch_bias (hp : p ∈ controlled S) : launchBias S 1 p := by
  intro H hH V hV
  have he : region S p.1.1 (S.stateAt p.1.1 p) 1 1 H V = sector S p 1 H V := by
    ext t
    rw [forward_region,sub_self,zero_add]
  rw [← he]
  exact hp _ H hH V hV

lemma land_bias (hp : Returns S.Z p) (h : launchBias S 1 (S.land p)) :
    launchBias S (-1) p := by
  intro H hH V hV
  apply (h H hH V hV).translated (a := -returnTime S.Z p)
  intro t
  have hz := Z_after hp (-returnTime S.Z p+t)
  rw [add_neg_cancel_left] at hz
  simp [sector,hz.1,hz.2]

lemma word_realized (w : Window S R W) (F : Plan w.A s) (ha : a = 1 ∨ a = -1)
    (tr : Tracks S R W p (word a (F.F.code x))) :
    launchBias S a p ∧ p ∈ S.oscillatory := by
  rcases ha with rfl|rfl
  · rw [word,ite_eq_left rfl] at tr
    have hh := realized w F (tr 0).1 (tail_tracks tr)
    exact ⟨launch_bias hh.1,hh.2⟩
  · rw [word,ite_eq_right (by norm_num)] at tr
    have hh := realized w F (tail_tracks tr 0).1 (tail_tracks (tail_tracks tr))
    refine ⟨land_bias (tr 0).1 (launch_bias hh.1),oscillatory_of_tail (n := 1) ?_ ?_⟩
    · intro j hj
      rw [show j = 0 by omega,Function.iterate_zero_apply]
      exact (tr 0).1
    · rw [Function.iterate_one]
      exact hh.2

lemma one_prefix (w : Window S R W) (hs : 0 < s) (hC : 0 ≤ C)
    (hp : Tracks S R W p (prepend u)) (hq : Tracks S R W q (prepend v))
    (h : gap x y ≤ C * truncated (S.land p) (S.land q) ^ s) :
    gap x y ≤ C * factor w.A 0 ^ s * truncated p q ^ s := by
  have hu := w.step p q 0 0 (hp 0) (hq 0)
  rw [max_self] at hu
  have hh := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (truncated_nonneg _ _) hu hs.le) hC
  rw [Real.mul_rpow (zero_le_one.trans (factor_ge w.A_ge _)) (truncated_nonneg _ _),
    ← mul_assoc] at hh
  exact h.trans hh

lemma word_inverse (w : Window S R W) (hs : 0 < s) (F : Plan w.A s)
    (hp : Tracks S R W p (word a (F.F.code x)))
    (hq : Tracks S R W q (word a (F.F.code y))) :
    gap x y ≤ F.F.constant * factor w.A 0 ^ s * factor w.A 0 ^ s * dist p q ^ s := by
  have hc := zero_lt_one.trans_le F.F.constant_ge
  have hf := Real.one_le_rpow (factor_ge w.A_ge 0) hs.le
  have h₀ := zero_lt_one.trans_le hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (truncated_nonneg p q) (min_le_right _ _) hs.le) (by positivity))
  by_cases ha : a = 1
  · rw [word,ite_eq_left ha] at hp hq
    have h := one_prefix w hs hc.le hp hq
      (w.inverse_holder hs F.F (tail_tracks hp) (tail_tracks hq))
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hf)
      (Real.rpow_nonneg (truncated_nonneg _ _) _))
  · rw [word,ite_eq_right ha] at hp hq
    exact one_prefix w hs (mul_pos hc h₀).le hp hq
      (one_prefix w hs hc.le (tail_tracks hp) (tail_tracks hq)
        (w.inverse_holder hs F.F (tail_tracks (tail_tracks hp)) (tail_tracks (tail_tracks hq))))

end ThreeBody.SitnikovSize.RareDigit.Block

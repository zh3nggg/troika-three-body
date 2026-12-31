import ThreeBody.SitnikovSize.FineTrackDecode

noncomputable section
namespace ThreeBody.SitnikovSize.FineTrack
open Real Set Tracking ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System

variable {S : System} {R W : ℝ}

theorem inverse (w : Window S R W) (B : Family w.A) (F : Target)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ {p q : Start} {x y : UnitI}
    (_hp : Tracks S R W p (word B F R x))
    (_hq : Tracks S R W q (word B F R y)), truncated p q ^ exponent ≤ η →
    gap x y ≤ ε * truncated p q ^ exponent := by
  obtain ⟨η,hη,hdec⟩ := decode B F R w.A_ge hε
  refine ⟨η,hη,?_⟩
  intro p q x y hp hq hu
  let δ n := truncated (S.land^[n] p) (S.land^[n] q) ^ exponent
  refine hdec δ (fun _ => rpow_nonneg (truncated_nonneg _ _) _) ?_ ?_ hu
  · intro n
    have hu := w.step _ _ _ _ (hp n) (hq n)
    have he := rpow_le_rpow (truncated_nonneg _ _) hu exponent_pos.le
    have ha := zero_le_one.trans (factor_ge w.A_ge (word B F R x n))
    have hb := zero_le_one.trans (factor_ge w.A_ge (word B F R y n))
    rw [Real.mul_rpow (le_max_of_le_left ha) (truncated_nonneg _ _)] at he
    unfold δ
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (truncated_nonneg _ _) _))
    rcases le_total (factor w.A (word B F R x n)) (factor w.A (word B F R y n)) with h|h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  · intro n hne
    rcases distinct_windows w.separated w.W_nonneg (hp n) (hq n) hne with h|h
    · exact Or.inl (one_le_rpow h exponent_pos.le)
    · right
      unfold δ
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact one_le_rpow h exponent_pos.le

variable {X ι : Type*} [MetricSpace X]

/-- On arbitrarily small scales the inverse coefficient can be made
arbitrarily small. The selected family f need not be continuous. -/
def Fine (f : ι → X) (p : ι → UnitI) (s : ℝ) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ i j, dist (f i) (f j) ≤ r →
    gap (p i) (p j) ≤ ε * dist (f i) (f j) ^ s

theorem fine_of_track (w : Window S R W) (B : Family w.A) (F : Target)
    (f : ι → X) (p : ι → UnitI) (q : ι → Start)
    (htr : ∀ i, Tracks S R W (q i) (word B F R (p i)))
    {A : ℝ} (hA : 0 < A) (hlip : ∀ i j, truncated (q i) (q j) ≤ A * dist (f i) (f j)) :
    Fine f p exponent := by
  intro ε hε
  have hb := Real.rpow_pos_of_pos hA exponent
  obtain ⟨η,hη,hh⟩ := inverse w B F (div_pos hε hb)
  refine ⟨η^(1/exponent)/A,by positivity,fun i j hij => ?_⟩
  have he : (A * dist (f i) (f j)) ^ exponent ≤ η := by
    have hu := Real.rpow_le_rpow (mul_nonneg hA.le dist_nonneg)
      ((le_div_iff₀' hA).mp hij) exponent_pos.le
    rw [← Real.rpow_mul hη.le,one_div,inv_mul_cancel₀ exponent_pos.ne',Real.rpow_one] at hu
    exact hu
  have hm := Real.rpow_le_rpow (truncated_nonneg _ _) (hlip i j) exponent_pos.le
  refine (hh (htr i) (htr j) (hm.trans he)).trans ?_
  have hu := mul_le_mul_of_nonneg_left hm (div_pos hε hb).le
  rwa [Real.mul_rpow hA.le dist_nonneg,← mul_assoc,div_mul_cancel₀ _ hb.ne'] at hu

end ThreeBody.SitnikovSize.FineTrack

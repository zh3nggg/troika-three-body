import ThreeBody.SitnikovSize.TrackingWords
import ThreeBody.SitnikovSize.Decode

noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System

variable {S : System} {R W : ℝ} {p q : Start} {x y : UnitI}

theorem inverse (w : Window S R W) (B : Family w.A) (F : Target)
    (hp : Tracks S R W p (word B F R x)) (hq : Tracks S R W q (word B F R y)) :
    gap x y ≤ B.decoder * truncated p q ^ exponent := by
  let δ n := truncated (S.land^[n] p) (S.land^[n] q) ^ exponent
  apply decode B F w.A_ge δ (fun _ => rpow_nonneg (truncated_nonneg _ _) _)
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

end ThreeBody.SitnikovSize.Tracking

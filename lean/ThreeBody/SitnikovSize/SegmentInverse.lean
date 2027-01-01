import ThreeBody.SitnikovSize.SegmentAdjust
import ThreeBody.SitnikovSize.FlexFamily

/-!
The compensated words satisfy the same inverse estimate as their
nominal schedules. The decoding theorem only uses an upper bound on
each derivative cost and separation whenever nominal digits differ.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {S : System} {R W s : ℝ} {h N : ℕ} {p q : Start} {r : ℕ → ℕ}

namespace Grid
variable (g : Grid R h N) (V : Window S R W) (hs : 0 < s)
  (F : ThreeBody.SitnikovSize.Schedule (fun i => factor V.A i ^ s))
  (hr : g.legal r) (hf : ∀ x, g.nominal r (F.code x))

include hs hr hf in
theorem inverse {x y : UnitI} (hp : Tracks S R W p (g.adjust (F.code x)))
    (hq : Tracks S R W q (g.adjust (F.code y))) :
    gap x y ≤ F.constant * truncated p q ^ s := by
  let δ n := truncated (S.land^[n] p) (S.land^[n] q) ^ s
  apply F.decode (fun i => one_le_rpow (factor_ge V.A_ge i) hs.le) x y δ
    (fun _ => rpow_nonneg (truncated_nonneg _ _) _)
  · intro n
    have h₀ := V.step _ _ _ _ (hp n) (hq n)
    have h₁ := h₀.trans (mul_le_mul_of_nonneg_right
      (max_le_max (factor_mono V.A_ge (g.adjust_le _ _))
        (factor_mono V.A_ge (g.adjust_le _ _))) (truncated_nonneg _ _))
    have h₂ := Real.rpow_le_rpow (truncated_nonneg _ _) h₁ hs.le
    have h₃ := zero_le_one.trans (factor_ge V.A_ge (F.code x n))
    rw [mul_rpow (le_max_of_le_left h₃) (truncated_nonneg _ _)] at h₂
    unfold δ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine h₂.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (truncated_nonneg _ _) _))
    rcases le_total (factor V.A (F.code x n)) (factor V.A (F.code y n)) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  · intro n hn
    have h := mt (g.adjusts_injectively hr (hf x) (hf y) n) hn
    rcases distinct_windows V.separated V.W_nonneg (hp n) (hq n) h with h | h
    · exact Or.inl (one_le_rpow h hs.le)
    · right
      unfold δ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact one_le_rpow h hs.le

include hs hr hf in
theorem prefixed (u : ℕ → ℕ) (m : ℕ) :
    ∃ C > 0, ∀ x y p q, Tracks S R W p (join u m (g.adjust (F.code x))) →
      Tracks S R W q (join u m (g.adjust (F.code y))) →
      gap x y ≤ C * truncated p q ^ s := by
  obtain ⟨L,hL,hl⟩ := prefix_lip V u m
  have hD := zero_lt_one.trans_le F.constant_ge
  refine ⟨_,mul_pos hD (rpow_pos_of_pos hL s),fun x y p q hp hq => ?_⟩
  obtain ⟨hp',ht⟩ := split_track hp
  obtain ⟨hq',hu⟩ := split_track hq
  have h := rpow_le_rpow (truncated_nonneg _ _) (hl p q hp' hq') hs.le
  rw [mul_rpow hL.le (truncated_nonneg _ _)] at h
  rw [mul_assoc]
  exact (g.inverse V hs F hr hf ht hu).trans (mul_le_mul_of_nonneg_left h hD.le)

end Grid
end ThreeBody.SitnikovSize.Twin.Segment

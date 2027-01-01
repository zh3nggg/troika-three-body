import ThreeBody.SitnikovSize.TrackCostArrival

/-!
The critical cost condition applies in particular to every schedule of
the earlier dimension construction, including time-dependent schedules.
Here the observation starts at the crossing labelled by the first digit.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackCost
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour
open scoped ENNReal

variable {A s : ℝ} {S : System} {R W H V : ℝ}

lemma one_step_cost (hA : 1 ≤ A) (hs : 0 ≤ s) (j : ℕ) :
    exp ((5/3*s)*Real.log ((j:ℝ)+1)) ≤ factor A j ^ s := by
  have hh : ((j:ℝ)+1) ^ (5/3:ℝ) ≤ factor A j :=
    le_mul_of_one_le_left (by positivity) hA
  have h := Real.rpow_le_rpow (by positivity) hh hs
  rw [← Real.rpow_mul (by positivity),Real.rpow_def_of_pos (by positivity),mul_comm] at h
  exact h

lemma load_next (i : ℕ → ℕ) (n : ℕ) :
    load (digits i (n+1)) = load (digits i n) + Real.log ((i n:ℝ)+1) := by
  rw [load,Fin.sum_univ_castSucc]
  simp only [load,digits,Fin.val_castSucc,Fin.val_last]

lemma schedule_gap (hA : 1 ≤ A) (hs : 0 ≤ s)
    (F : Schedule (fun j => factor A j ^ s)) (x y : UnitI) (n : ℕ)
    (he : digits (F.code x) n = digits (F.code y) n) :
    gap x y ≤ F.B 0 * exp (-(5/3*s)*load (digits (F.code x) n)) := by
  let G (j : ℕ) := gap (F.state x j) (F.state y j)
  let a (j : ℕ) := exp ((5/3*s)*load (digits (F.code x) j))
  have ha (j : ℕ) : 0 < a j := Real.exp_pos _
  have hb (j : ℕ) : 0 < F.B j := zero_lt_one.trans_le (F.B_ge j)
  have hc (j : ℕ) (hj : j ≤ n) : a j * F.B j * gap x y ≤ F.B 0 * G j := by
    induction j with
    | zero => simp [a,load,G,Schedule.state]
    | succ j ih =>
      have he' : F.code x j = F.code y j := congrFun he ⟨j,hj⟩
      let b := exp ((5/3*s)*Real.log ((F.code x j:ℝ)+1))
      have ht : a (j+1) = a j*b := by unfold a b; rw [load_next,mul_add,Real.exp_add]
      have hpay : b*F.B (j+1)*G j ≤ F.B j*G (j+1) := by
        have h₁ : b ≤ factor A (F.code x j) ^ s := one_step_cost hA hs _
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₁ (hb _).le) (gap_nonneg _ _)).trans (F.pay j _ _ he')
      have h₁ := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj))
        (mul_pos (show 0 < b from Real.exp_pos _) (hb (j+1))).le
      have h₂ := mul_le_mul_of_nonneg_left hpay (hb 0).le
      rw [ht]
      apply le_of_mul_le_mul_left _ (hb j)
      linarith only [h₁,h₂]
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  change gap x y * a n ≤ F.B 0
  have h₁ := mul_le_mul_of_nonneg_right (F.B_ge n) (mul_nonneg (ha n).le (gap_nonneg x y))
  have h₂ := mul_le_mul_of_nonneg_left (show G n ≤ 1 from gap_le _ _) (hb 0).le
  linarith only [h₁,h₂,hc n le_rfl]

def fullCode {P : ℕ → ℝ} (F : Schedule P) (x : ℝ) : ℕ → ℕ :=
  if h : x ∈ Ico (0:ℝ) 1 then F.code ⟨x,h⟩ else fun _ => 0

lemma schedule_pays (hA : 1 ≤ A) (hs : 0 ≤ s) (F : Schedule (fun j => factor A j ^ s)) :
    Pays volume (Ico (0:ℝ) 1) (fullCode F) (5/3*s) (ENNReal.ofReal (2*F.B 0)) := by
  intro n u
  let E := {x | x ∈ Ico (0:ℝ) 1 ∧ digits (fullCode F x) n = u}
  rcases E.eq_empty_or_nonempty with h|⟨x,hx,hxu⟩
  · change volume E ≤ _
    simp [h]
  let r := F.B 0 * exp (-(5/3*s)*load u)
  have hsub : E ⊆ Icc (x-r) (x+r) := by
    rintro y ⟨hy,hyu⟩
    have hh : digits (F.code ⟨y,hy⟩) n = digits (F.code ⟨x,hx⟩) n := by
      simpa only [fullCode,dite_eq_left hy,dite_eq_left hx] using hyu.trans hxu.symm
    have hu : digits (F.code ⟨y,hy⟩) n = u := by simpa only [fullCode,dite_eq_left hy] using hyu
    have hg := schedule_gap hA hs F _ _ _ hh
    rw [hu] at hg
    change |y-x| ≤ r at hg
    exact ⟨by linarith only [(abs_le.mp hg).1],by linarith only [(abs_le.mp hg).2]⟩
  refine (measure_mono hsub).trans_eq ?_
  have hb := zero_lt_one.trans_le (F.B_ge 0)
  rw [Real.volume_Icc,charge,zero_mul,sub_zero,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold r
  ring

theorem schedule_obstruction (w : Window S R W) (hH : 0 < H) (hV : 0 < V)
    (hs : 3/5 < s) (F : Schedule (fun j => factor w.A j ^ s)) :
    ∃ c > 0, ∀ᵐ x : ℝ, ∀ hx : x ∈ Ico (0:ℝ) 1,
      ∀ p : Start, Tracks S R W p (F.code ⟨x,hx⟩) →
      ∃ᶠ n in atTop, c*LogTrack.scale (arrival S p n) ≤ err S p H V (arrival S p n) := by
  have hp : 1 < 5/3*s := by linarith only [hs]
  obtain ⟨c,hc,hh⟩ := balanced_obstruction w hH hV hp ENNReal.ofReal_ne_top
    (schedule_pays w.A_ge (by linarith only [hs]) F)
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with x hx
  intro h
  simpa only [fullCode,dite_eq_left h] using hx h

end ThreeBody.SitnikovSize.TrackCost

import ThreeBody.SitnikovSize.CountTrackBase
import ThreeBody.SitnikovSize.RareDigitRate

/-!
Long flight digits are chosen in intervals on the scale exp(exp r).
A Lipschitz bound on the inverse request controls the cost of the
next interval by the number of choices available in this one.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory RareDigit

def size (r : ℝ) : ℕ := ⌈Real.exp (Real.exp r)⌉₊

def margin (F : Request) (u : Bool) : ℝ :=
  3/5 * Real.exp (-(stride u/F.low))

lemma stride_bounds (u : Bool) : 1 ≤ stride u ∧ stride u ≤ 2 := by
  cases u <;> norm_num [stride]

lemma margin_pos (F : Request) (u : Bool) : 0 < margin F u := by
  unfold margin
  positivity

lemma margin_le (F : Request) (u : Bool) : margin F u ≤ 3/5 := by
  have hh := div_nonneg (zero_le_one.trans (stride_bounds u).1) F.pos.le
  exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh))

lemma size_lower (r : ℝ) : Real.exp (Real.exp r) ≤ (size r:ℝ) := Nat.le_ceil _

lemma size_upper (r : ℝ) : (size r:ℝ) ≤ 2*Real.exp (Real.exp r) := by
  have he : (size r:ℝ) < Real.exp (Real.exp r)+1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [he,Real.one_le_exp (Real.exp_pos r).le]

lemma size_ge (r : ℝ) : 2 ≤ size r := by
  have hr : 1 < (size r:ℝ) := (Real.one_lt_exp_iff.mpr (Real.exp_pos r)).trans_le (size_lower r)
  exact_mod_cast hr

lemma size_mono : Monotone size := by
  intro r t h
  exact Nat.ceil_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h))

lemma size_large : Tendsto size atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro n
  filter_upwards [(Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop).eventually
    (eventually_ge_atTop (n:ℝ))] with r hr
  exact_mod_cast (show (n:ℝ) ≤ size r from hr.trans (size_lower _))

variable {F : Request} {u : Bool} {A s : ℝ}

lemma width_cost (hA : 1 ≤ A) (hs : 0 < s) (hu : s < margin F u) :
    ∀ᶠ r : ℝ in atTop, ∀ {t : ℝ}, t-r ≤ stride u/F.low →
      ∀ {i : ℕ}, i < 2*size t → factor A i ^ s ≤ (size r:ℝ) := by
  let θ := 5/3*s
  let b := Real.exp (stride u/F.low)
  let C := Real.log A + θ*Real.log 4
  have hθ : 0 < θ := by unfold θ; positivity
  have hb : 0 < b := Real.exp_pos _
  have hx : θ*b < 1 := by
    unfold margin at hu
    rw [Real.exp_neg,← div_eq_mul_inv] at hu
    have hh := (lt_div_iff₀ hb).mp hu
    unfold θ
    linarith only [hh]
  have hA₀ := zero_lt_one.trans_le hA
  have hs₁ : s ≤ 1 := hu.le.trans ((margin_le F u).trans (by norm_num))
  filter_upwards [Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (C/(1-θ*b)))] with r hr
  intro t ht i hi
  have he : (i:ℝ)+1 ≤ 4*Real.exp (Real.exp t) := by
    have ha : (i:ℝ)+1 ≤ 2*(size t:ℝ) := by exact_mod_cast hi
    linarith only [ha,size_upper t]
  have h₀ := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at h₀
  have h₁ : Real.exp t ≤ b*Real.exp r := by
    unfold b
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [ht]
  have h₂ : θ*Real.log ((i:ℝ)+1) ≤ θ*(Real.log 4 + b*Real.exp r) :=
    mul_le_mul_of_nonneg_left (h₀.trans (add_le_add_right h₁ _)) hθ.le
  have hc := (div_le_iff₀ (sub_pos.mpr hx)).mp hr
  have h₃ := mul_le_of_le_one_left (Real.log_nonneg hA) hs₁
  refine le_trans ?_ (size_lower r)
  unfold factor
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity),
    Real.log_mul hA₀.ne' (by positivity),Real.log_rpow (by positivity),Real.log_exp]
  unfold C θ at hc
  unfold θ at h₂
  linarith only [h₂,hc,h₃]

end ThreeBody.SitnikovSize.CountTrack

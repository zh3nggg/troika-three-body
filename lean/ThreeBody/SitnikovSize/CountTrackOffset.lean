import ThreeBody.SitnikovSize.CountTrackBase

/-!
The cut before the first upward launch is a fixed integer in the
counting function. A fixed multiplicative change in time has a
vanishing effect on the target.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight

variable {S : System} {d a b c C ε : ℝ} {x : ℝ × ℝ} {p : Start}

lemma split_count (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d) (hab : a ≤ b) (hbc : b ≤ c) :
    (crossings S d x a c).ncard = (crossings S d x a b).ncard + (crossings S d x b c).ncard := by
  have he : crossings S d x a c = crossings S d x a b ∪ crossings S d x b c := by
    unfold crossings
    rw [← union_inter_distrib_right,Ioc_union_Ioc_eq_Ioc hab hbc]
  rw [he]
  refine Set.ncard_union_eq (disjoint_left.mpr ?_) (crossings_finite hx _ _) (crossings_finite hx _ _)
  exact fun _ ht hu => hu.1.1.not_ge ht.1.2

def Offset (S : System) (d : ℝ) (p : Start) (z : ℤ) :=
  ∀ (T : ℝ) (n : ℕ), 0 ≤ T → p.1.1-d+arrival S p n ≤ T →
    T < p.1.1-d+arrival S p (n+1) → (count S d (S.stateAt d p) T:ℝ) = n + (z:ℝ)

lemma offset (hp : p ∈ S.oscillatory) (d : ℝ) : ∃ z, Offset S d p z := by
  have hx := osc_state hp d
  have hr : All S p := hp.1
  let a := p.1.1-d
  let x := S.stateAt d p
  rcases le_total a 0 with ha|ha
  · refine ⟨-((crossings S d x a 0).ncard:ℤ),?_⟩
    intro T n hT hl hu
    have hh := split_count hx ha hT
    rw [hr.count_from_launch d hl hu] at hh
    have he : (n:ℝ) = ((crossings S d x a 0).ncard:ℝ) + (count S d x T:ℝ) := by
      exact_mod_cast hh
    push_cast
    change (count S d x T:ℝ) = _
    linarith only [he]
  · refine ⟨((crossings S d x 0 a).ncard:ℤ),?_⟩
    intro T n _ hl hu
    have ht : a ≤ T := (le_add_of_nonneg_right (arrival_nonneg hr n)).trans hl
    have hh := split_count hx ha ht
    rw [hr.count_from_launch d hl hu,add_comm] at hh
    push_cast
    exact_mod_cast hh

lemma Request.small_scale (F : Request) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t : ℝ, s ≤ t → t ≤ C*s → F (clock t)-F (clock s) ≤ ε := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (F.high*Real.log C/ε))] with s hs hh
  intro t ht hu
  have hs₀ := zero_lt_one.trans hs
  have ht₀ := hs₀.trans_le ht
  have hs' := Real.log_pos hs
  have ht' := Real.log_pos (hs.trans_le ht)
  have he := Real.log_le_log ht₀ hu
  rw [Real.log_mul hC.ne' hs₀.ne'] at he
  have hb : clock t-clock s ≤ Real.log C/Real.log s := by
    have h₀ := Real.log_le_sub_one_of_pos (div_pos ht' hs')
    rw [Real.log_div ht'.ne' hs'.ne'] at h₀
    exact h₀.trans (by
      rw [sub_le_iff_le_add,div_le_iff₀ hs',add_mul,div_mul_cancel₀ _ hs'.ne']
      linarith only [he])
  have hg := (F.slope (clock_mono hs ht)).2
  refine hg.trans ((mul_le_mul_of_nonneg_left hb F.high_pos.le).trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ hs']
  linarith only [(div_le_iff₀ hε).mp hh]

end ThreeBody.SitnikovSize.CountTrack

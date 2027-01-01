import ThreeBody.SitnikovSize.CountTrackLock
import ThreeBody.SitnikovSize.CountTrackLinear

/-!
For a linear target the entire range of common exponents and phase
tolerances is sharp. At the boundary the two neighboring closed
windows already intersect, yet they demand opposite signs.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight

def windows (S : System) (d : ℝ) (x : ℝ × ℝ) (F : Request) (c σ ε s : ℝ) : Prop :=
  ∀ H : ℝ, ∀ V > 0, ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, |F (clock T)+c-k| ≤ ε →
    Icc (T^Real.exp (-s)) (T^Real.exp s) ⊆ region S d x 1 (σ*(-1)^k) H V

variable {S : System} {d l ε c σ s : ℝ} {x : ℝ × ℝ}

lemma disjoint_windows (hl : 0 < l) (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hw : windows S d x (linear hl) c σ ε s) : ε+l*s < 1/2 := by
  by_contra! hcon
  let θ := min ε (1/2)
  let r := (1/2-θ)/l
  have hθ : 0 ≤ θ := le_min hε (by norm_num)
  have he : θ ≤ ε := min_le_left _ _
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (min_le_right _ _)) hl.le
  have hr' : r ≤ s := by
    refine (div_le_iff₀' hl).mpr ?_
    unfold θ
    rcases le_total ε (1/2) with hh|hh
    · rw [min_eq_left hh]
      linarith only [hcon]
    · rw [min_eq_right hh,sub_self]
      exact mul_nonneg hl.le hs
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((hw 0 1 one_pos).and (eventually_gt_atTop (1:ℝ)))
  obtain ⟨k,hk⟩ := exists_nat_ge ((linear hl) (clock B)+c-θ)
  obtain ⟨T,ht,ht'⟩ := (linear hl).time_hit (hB B le_rfl).2
    (show (linear hl) (clock B) ≤ (k:ℝ)+θ-c by linarith only [hk])
  have ht₀ := (hB T ht).2
  let U := T^Real.exp (2*r)
  have hu : T ≤ U := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht₀.le
      (Real.one_le_exp_iff.mpr (show 0 ≤ 2*r by positivity))
  let t := T^Real.exp r
  have hu' : U^Real.exp (-r) = t := by
    unfold U t
    rw [← Real.rpow_mul (zero_lt_one.trans ht₀).le,← Real.exp_add,show 2*r + -r = r by ring]
  have hstep : l*r = 1/2-θ := mul_div_cancel₀ _ hl.ne'
  have hc : |(linear hl) (clock T)+c-(k:ℝ)| ≤ ε := by
    rw [ht',show (k:ℝ)+θ-c+c-k = θ by ring,abs_of_nonneg hθ]
    exact he
  have hc' : |(linear hl) (clock U)+c-↑(k+1:ℕ)| ≤ ε := by
    unfold U
    rw [clock_power ht₀,Nat.cast_succ]
    change l*clock T = _ at ht'
    change |l*(clock T+2*r)+c-((k:ℝ)+1)| ≤ ε
    rw [show l*(clock T+2*r)+c-((k:ℝ)+1) = -θ by linarith only [hstep,ht'],
      abs_neg,abs_of_nonneg hθ]
    exact he
  have h₀ : t ∈ Icc (T^Real.exp (-s)) (T^Real.exp s) :=
    ⟨Real.rpow_le_rpow_of_exponent_le ht₀.le
      (Real.exp_le_exp.mpr (by linarith only [hs,hr])),
     Real.rpow_le_rpow_of_exponent_le ht₀.le (Real.exp_le_exp.mpr hr')⟩
  have h₁ : t ∈ Icc (U^Real.exp (-s)) (U^Real.exp s) := by
    rw [← hu']
    exact ⟨Real.rpow_le_rpow_of_exponent_le (ht₀.le.trans hu)
      (Real.exp_le_exp.mpr (neg_le_neg hr')),
      Real.rpow_le_rpow_of_exponent_le (ht₀.le.trans hu)
        (Real.exp_le_exp.mpr (by linarith only [hs,hr]))⟩
  have ha := ((hB T ht).1 k hc h₀).1
  have hb := ((hB U (ht.trans hu)).1 (k+1) hc' h₁).1
  rw [pow_succ,mul_neg_one,mul_neg,neg_mul] at hb
  linarith only [ha,hb]

theorem linear_frontier (hl : 0 < l)
    (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d)
    (h : Upper (linear hl) (count S d x) c (1/2)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ε ≥ 0, ∀ s ≥ 0,
      windows S d x (linear hl) c σ ε s ↔ ε+l*s < 1/2 := by
  obtain ⟨σ,hσ,hh⟩ := synchronized hx h
  refine ⟨σ,hσ,fun ε he s hs => ⟨disjoint_windows hl he hs,fun hc => hh ε s hs ?_⟩⟩
  change 1/2+ε+l*s < 1
  linarith only [hc]

end ThreeBody.SitnikovSize.CountTrack

import ThreeBody.SitnikovSize.CountTrackQuiet
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Sharp tracking forces long common windows in a prescribed end. The
window is expressed on the physical time axis and works for any
oscillatory motion satisfying the error bound, with no coding hypothesis.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight

variable {S : System} {d a ε c s r R L D : ℝ} {x : ℝ × ℝ} {F : Request}
    {N : ℝ → ℕ}

lemma clock_power {T : ℝ} (ht : 1 < T) (s : ℝ) :
    clock (T ^ Real.exp s) = clock T + s := by
  unfold clock
  rw [Real.log_rpow (zero_lt_one.trans ht),
    Real.log_mul (Real.exp_pos _).ne' (Real.log_pos ht).ne',Real.log_exp,add_comm]

lemma power_gap (hL : 0 < L) (hr : L < R) (hD : 0 < D) :
    ∀ᶠ T : ℝ in atTop, T^L+D < T^R := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hr)).eventually (eventually_gt_atTop (D+1))] with T ht hh
  have ht' := zero_lt_one.trans ht
  have hl := Real.one_le_rpow ht.le hL.le
  have he : T^L*T^(R-L) = T^R := by rw [← Real.rpow_add ht',add_sub_cancel]
  linarith only [he,le_mul_of_one_le_left hD.le hl,
    mul_lt_mul_of_pos_left hh (Real.rpow_pos_of_pos ht' L)]

lemma Upper.lock (h : Upper F N c a) (hs : a+ε+F.high*|s| < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, |F (clock T)+c-k| ≤ ε → N (T^Real.exp s) = k := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show a < 1-ε-F.high*|s| by linarith only [hs])
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (Real.exp_pos s)).eventually (h b hb)] with T ht hh
  intro k hk
  unfold error at hh
  rw [clock_power ht] at hh
  have hf := F.lip (clock T+s) (clock T)
  rw [add_sub_cancel_left] at hf
  let n := N (T^Real.exp s)
  change |(n:ℝ)-c-F (clock T+s)| ≤ b at hh
  rcases lt_trichotomy n k with hnk|hnk|hnk
  · have hl : (n:ℝ)+1 ≤ k := by exact_mod_cast hnk
    linarith only [hl,hb',(abs_le.mp hh).1,(abs_le.mp hk).1,(abs_le.mp hf).1]
  · exact hnk
  · have hl : (k:ℝ)+1 ≤ n := by exact_mod_cast hnk
    linarith only [hl,hb',(abs_le.mp hh).2,(abs_le.mp hk).2,(abs_le.mp hf).2]

theorem synchronized (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d)
    (h : Upper F (count S d x) c a) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ε : ℝ, ∀ s ≥ 0, a+ε+F.high*s < 1 →
      ∀ H : ℝ, ∀ V > 0, ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, |F (clock T)+c-k| ≤ ε →
        Icc (T^Real.exp (-s)) (T^Real.exp s) ⊆ region S d x 1 (σ*(-1)^k) H V := by
  obtain ⟨σ,hσ,hq⟩ := quiet hx
  refine ⟨σ,hσ,?_⟩
  intro ε s hs he H V hV
  obtain ⟨r,hr,hr'⟩ := exists_between (show s < (1-a-ε)/F.high from
    (lt_div_iff₀' F.high_pos).mpr (by linarith only [he]))
  have h₀ : a+ε+F.high*|r| < 1 := by
    rw [abs_of_pos (hs.trans_lt hr)]
    linarith only [(lt_div_iff₀' F.high_pos).mp hr']
  have h₁ : a+ε+F.high*|-r| < 1 := by rwa [abs_neg]
  have hD := discard_pos S H V
  have hl := power_gap (Real.exp_pos (-r)) (Real.exp_lt_exp.mpr (neg_lt_neg hr)) hD
  have hu := power_gap (Real.exp_pos s) (Real.exp_lt_exp.mpr hr) hD
  filter_upwards [(tendsto_rpow_atTop (Real.exp_pos (-r))).eventually (hq H V hV),
    h.lock h₀,h.lock h₁,hl,hu,eventually_ge_atTop (1:ℝ)] with T hb hp hm hl' hu' ht
  intro k hk
  have hlr := Real.rpow_le_rpow_of_exponent_le ht
    (Real.exp_le_exp.mpr (show -r ≤ r by linarith only [hs,hr]))
  have hh := hb _ hlr ((hm k hk).trans (hp k hk).symm)
  rw [hm k hk] at hh
  exact fun t ht => hh ⟨hl'.trans_le ht.1,ht.2.trans (by linarith only [hu'])⟩

end ThreeBody.SitnikovSize.CountTrack

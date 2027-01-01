import ThreeBody.SitnikovSize.KernelMean
import ThreeBody.SitnikovSize.KernelStages

/-!
The infimum over all tails is attained on one lattice signal. Only
escape of the rows is needed at this step, not translation invariance.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

variable {w : ℕ → Row} {c : ℕ → ℝ} {q : ℝ}

def fitsLimit (w : ℕ → Row) (c : ℕ → ℝ) (q : ℝ) (f : ℤ → ℝ) :=
  ∀ ε > 0, ∀ᶠ n in atTop, |(w n).eval f-c n| ≤ q+ε

namespace Fits

variable (b : Fits w c) (t : Stages w b.start)

def joined (k : ℤ) := b.avg (t.first k) k

lemma joined_unit : unitSignal (b.joined t) := fun _ => b.unit _ _

lemma on_stage {j n : ℕ} (hl : t.cut (j+1) ≤ n) (hr : n < t.cut (j+2)) :
    |(w n).eval (b.joined t)-c n| ≤ optimum w c+3/(j+2:ℝ) := by
  have ha := b.estimate (n := n) (j := j) fun i hi => (t.late j i hi).trans hl
  have hb : |(w n).eval (b.joined t)-(w n).eval (b.avg j)| ≤
      1/(j+2:ℝ)+∑ k ∈ seen w (t.cut j), (w n).w k := by
    refine (w n).exception _ (b.joined_unit t) (b.unit _) (by positivity) ?_
    intro k hk hu
    unfold joined
    rcases t.active hr hk hu with he|he
    · rw [he,sub_self,abs_zero]
      positivity
    · rw [he,abs_sub_comm]
      exact b.step j k
  apply (abs_sub_le _ ((w n).eval (b.avg j)) _).trans
  rw [show 3/(j+2:ℝ) = 3*(1/(j+2:ℝ)) by ring]
  linarith only [ha,hb,t.past j n hl]

theorem joined_fit : fitsLimit w c (optimum w c) (b.joined t) := by
  intro ε he
  obtain ⟨J,hJ⟩ := exists_nat_gt (3/ε)
  filter_upwards [eventually_ge_atTop (t.cut (J+1))] with n hn
  have hm : StrictMono (fun i => t.cut (i+1)) := fun _ _ h => t.growing (Nat.succ_lt_succ h)
  obtain ⟨j,hj,hjl,hjr⟩ := hm.tendsto_atTop.exists_le_lt_succ (a := J) hn
  apply (b.on_stage t hjl hjr).trans
  apply add_le_add_right
  rw [div_le_iff₀' (by positivity : 0 < (j:ℝ)+2)]
  have hu : 3/ε ≤ (j:ℝ)+2 :=
    hJ.le.trans ((show (J:ℝ) ≤ j by exact_mod_cast hj).trans (by linarith))
  exact (div_le_iff₀ he).mp hu

end Fits

theorem attained (hc : legalTarget c) (hw : escape w) :
    ∃ f, unitSignal f ∧ fitsLimit w c (optimum w c) f := by
  obtain ⟨b⟩ := hc.fits w
  obtain ⟨t⟩ := hw.stages b.start
  exact ⟨b.joined t,b.joined_unit t,b.joined_fit t⟩

end ThreeBody.SitnikovSize.Twin.Kernel

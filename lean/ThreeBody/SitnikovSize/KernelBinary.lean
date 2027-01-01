import ThreeBody.SitnikovSize.KernelSchur
import ThreeBody.SitnikovSize.KernelSeparation

/-!
A necessary condition using only the two neighboring readings of a
binary target. Even the choice of trajectory, date and distant slow
sectors is allowed to change from row to row.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

def reads (u : Row) (g f : ℤ → ℝ) (i : ℤ) := u.eval (fun k => g (k+i)) - u.eval (fun k => f (k+i))

def matchesAt (S : System) (d : ℝ) (x : ℝ × ℝ) (H V : ℝ)
    (u : Row) (f : ℤ → ℝ) (i : ℤ) (ε : ℝ) :=
  |reads u (signal S d x 1 H V) f i| ≤ ε ∧
  |reads u (signal S d x (-1) H V) (fun k => 1-f k) i| ≤ ε

def possible (S : System) (u : Row) (f : ℤ → ℝ) (ε : ℝ) :=
  ∃ d x H V, 0 < V ∧ V+2/S.m ≤ H ∧
    matchesAt S d x H V u f 0 ε ∧ matchesAt S d x H V u f 1 ε

def binaryTests (S : System) (w : ℕ → Row) :=
  ∀ b : Bits, ∀ ε > 0, ∀ᶠ n in atTop, possible S (w n) (bit b) ε

variable {S : System} {u : Row} {f : ℤ → ℝ} {w : ℕ → Row} {ε : ℝ}

lemma possible.bound (h : possible S u f ε) : |u.gap f| ≤ 2*ε := by
  obtain ⟨d,x,H,V,_,hH,⟨ha,hb⟩,hc,hd⟩ := h
  obtain ⟨h₁,h₂⟩ := separated hH u d x
  simp only [reads,add_zero,Row.eval_sub,Row.eval_const,abs_le] at ha hb hc hd
  rw [Row.gap,abs_le]
  exact ⟨by linarith only [ha.1,hd.1,h₁],by linarith only [hb.1,hc.1,h₂]⟩

theorem binaryTests.reiter (h : binaryTests S w) : reiter w := by
  refine reiter_iff.mpr fun b ε he => ?_
  filter_upwards [h b _ (half_pos he)] with n hn
  exact hn.bound.trans_eq (mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0))

theorem failed_tests (S : System) (hw : ¬reiter w) :
    ∃ (b : Bits) (ε : ℝ), 0 < ε ∧ ∃ᶠ n in atTop, ¬ possible S (w n) (bit b) ε := by
  have hh : ¬binaryTests S w := fun h => hw h.reiter
  unfold binaryTests at hh
  push Not at hh
  exact hh

end ThreeBody.SitnikovSize.Twin.Kernel

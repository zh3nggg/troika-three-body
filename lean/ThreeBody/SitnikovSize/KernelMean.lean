import ThreeBody.SitnikovSize.KernelPrice
import ThreeBody.SitnikovSize.KernelCell

/-!
Successive averages fit all late rows and change slowly in every
coordinate. We reuse the blending schedule of the interval problem.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

structure Fits (w : ℕ → Row) (c : ℕ → ℝ) where
  B : ℕ → Count
  start : ℕ → ℕ
  fit : ∀ j n, start j ≤ n → |(w n).eval (cell (B j))-c n| ≤ optimum w c+margin j

variable {w : ℕ → Row} {c : ℕ → ℝ} {a b d q : ℝ} {j n : ℕ}

lemma legalTarget.fits (hc : legalTarget c) (w : ℕ → Row) : Nonempty (Fits w c) := by
  have hh (i : ℕ) : ∃ (F : Count) (N : ℕ),
      ∀ n ≥ N, |(w n).eval (cell F)-c n| ≤ optimum w c+margin i := by
    obtain ⟨N,f,hf,ha⟩ := hc.close w (margin_pos i)
    obtain ⟨F,rfl⟩ := cells_exist hf
    exact ⟨F,N,ha⟩
  choose B N h using hh
  exact ⟨B,N,h⟩

lemma blended (u : Row) (F G : Count) (i : ℕ) :
    u.eval (cell (F.blend G i)) =
      (((i:ℝ)+1)*u.eval (cell F) + u.eval (cell G))/(i+2:ℝ) := by
  have he : cell (F.blend G i) = fun k =>
      (i+2:ℝ)⁻¹ * (((i:ℝ)+1)*cell F k+cell G k) := by
    funext k
    simp only [cell,Count.blend,div_eq_mul_inv]
    ring
  rw [he,Row.eval_mul,Row.eval_add,Row.eval_mul,div_eq_inv_mul]

lemma average_error (ha : |a-d| ≤ q+1/(j+2:ℝ)) (hb : |b-d| ≤ q+margin (j+1)) :
    |(((j:ℝ)+1)*a+b)/(j+2:ℝ)-d| ≤ q+1/(j+1+2:ℝ) := by
  have h₀ : (0:ℝ) ≤ j+1 := by positivity
  have h₁ : (0:ℝ) < j+2 := by positivity
  rw [div_sub' h₁.ne',abs_div,abs_of_pos h₁,div_le_iff₀ h₁]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  obtain ⟨h₃,h₄⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left h₁ h₀,h₃,margin_step j],
    by linarith only [mul_le_mul_of_nonneg_left h₂ h₀,h₄,margin_step j]⟩

namespace Fits

variable (b : Fits w c)

def avg (j : ℕ) := cell (mean b.B j)

lemma unit (j) : unitSignal (b.avg j) := cell_unit _

lemma step (j : ℕ) (k : ℤ) :
    |b.avg j k-b.avg (j+1) k| ≤ 1/(j+2:ℝ) := by
  simpa only [avg,cell,add_sub_cancel_left] using mean_step b.B j
    (le_add_of_nonneg_right zero_le_one : (k:ℝ) ≤ k+1)

lemma estimate (h : ∀ i ≤ j, b.start i ≤ n) :
    |(w n).eval (b.avg j)-c n| ≤ optimum w c+1/(j+2:ℝ) := by
  induction j with
  | zero => simpa [avg,mean,margin] using b.fit 0 n (h 0 le_rfl)
  | succ j ih =>
    rw [avg,mean,blended,Nat.cast_succ]
    exact average_error (ih fun i hi => h i (Nat.le_succ_of_le hi)) (b.fit _ n (h _ le_rfl))

end Fits

end ThreeBody.SitnikovSize.Twin.Kernel

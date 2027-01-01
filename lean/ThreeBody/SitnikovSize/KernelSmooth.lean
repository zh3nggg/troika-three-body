import ThreeBody.SitnikovSize.KernelCell

/-!
Comparison between a row and its average over m consecutive translations.
The discrepancy costs at most m times the total variation.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

variable {f g : ℤ → ℝ} {a : ℝ} {m : ℕ}

namespace Row

variable (u : Row)

lemma tv_nonneg : 0 ≤ u.tv :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma shift_nat (hf : unitSignal f) (j : ℕ) :
    |u.eval (fun k => f (k+j))-u.eval f| ≤ (j:ℝ)*u.tv := by
  induction j with
  | zero => simp
  | succ j ih =>
    let g (k : ℤ) := f (k+j)
    have h := u.gap_bound (f := g) (fun k => hf _)
    change |u.eval (fun k => f (k+1+j))-u.eval g| ≤ _ at h
    have he (k : ℤ) : k+1+j = k+(↑(j+1 : ℕ) : ℤ) := by omega
    simp_rw [he] at h
    refine (abs_sub_le _ (u.eval g) _).trans ((add_le_add h ih).trans_eq ?_)
    push_cast
    ring

lemma shift (hf : unitSignal f) (j : ℤ) :
    |u.eval (fun k => f (k+j))-u.eval f| ≤ |(j:ℝ)| * u.tv := by
  rcases le_total 0 j with hj|hj
  · have h := u.shift_nat hf j.toNat
    rw [abs_of_nonneg (by exact_mod_cast hj : 0 ≤ (j:ℝ))]
    simpa only [Int.toNat_of_nonneg hj,← Int.cast_natCast] using h
  · let g (k : ℤ) := f (k+j)
    have h := u.shift_nat (f := g) (fun k => hf _) (-j).toNat
    rw [abs_sub_comm,abs_of_nonpos (by exact_mod_cast hj : (j:ℝ) ≤ 0)]
    simpa only [g,Int.toNat_of_nonneg (neg_nonneg.mpr hj),← Int.cast_natCast,
      Int.cast_neg,neg_add_cancel_right] using h

lemma weighted_sum (F : Count) (m : ℕ) :
    u.eval (fun k => F ((k:ℝ)+m)-F k) =
      ∑ i ∈ Finset.range m, u.eval (fun k => cell F (k+i)) := by
  simp_rw [← cell_sum,eval,Finset.mul_sum]
  exact Finset.sum_comm

lemma smooth (F : Count) (m : ℕ) :
    |u.eval (fun k => F ((k:ℝ)+m)-F k)-(m:ℝ)*u.eval (cell F)| ≤
      (m:ℝ)*((m:ℝ)*u.tv) := by
  have hc (z : ℝ) : ∑ _i ∈ Finset.range m, z = (m:ℝ)*z := by simp
  rw [weighted_sum,← hc (u.eval _),← hc (_*u.tv),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  exact (u.shift_nat (cell_unit F) i).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) u.tv_nonneg)

lemma compare (A F : Count) (hm : 0 < m)
    (h : ∀ k ∈ u.J, |error A F ((k:ℝ)+m)-error A F k| ≤ a*m) :
    |u.eval (cell A)-u.eval (cell F)| ≤ a+2*((m:ℝ)*u.tv) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  let G (B : Count) (k : ℤ) := B ((k:ℝ)+m)-B k
  have hg : |u.eval (G A)-u.eval (G F)| ≤ a*m := by
    refine u.eval_norm fun k hk => ?_
    have he : G A k-G F k = error A F ((k:ℝ)+m)-error A F k := by unfold G error; ring
    exact he.symm ▸ h k hk
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,mul_sub]
  simp only [abs_of_pos hp]
  have ha := u.smooth A m
  have hf := u.smooth F m
  unfold G at hg
  rw [abs_le] at ha hf hg ⊢
  constructor <;> linarith only [ha.1,ha.2,hf.1,hf.2,hg.1,hg.2]

end Row

end ThreeBody.SitnikovSize.Twin.Kernel

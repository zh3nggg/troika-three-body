import ThreeBody.SitnikovSize.SegmentCriterion

/-!
Finite probability rows on the integer lattice. The one-step
translation error is the total variation distance to the translated row.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

def unitSignal (f : ℤ → ℝ) := ∀ k, f k ∈ Icc (0:ℝ) 1

structure Row where
  J : Finset ℤ
  w : ℤ → ℝ
  pos : ∀ k, 0 ≤ w k
  off : ∀ k, k ∉ J → w k = 0
  total : ∑ k ∈ J, w k = 1

namespace Row

variable (u : Row) {f g : ℤ → ℝ} {a : ℝ}

def eval (f : ℤ → ℝ) := ∑ k ∈ u.J, u.w k * f k

lemma eval_const (c : ℝ) : u.eval (fun _ => c) = c := by
  rw [eval,← Finset.sum_mul,u.total,one_mul]

lemma eval_sub (f g : ℤ → ℝ) : u.eval (fun k => f k-g k) = u.eval f-u.eval g := by
  simp only [eval,mul_sub,Finset.sum_sub_distrib]

lemma eval_add (f g : ℤ → ℝ) : u.eval (fun k => f k+g k) = u.eval f+u.eval g := by
  simp only [eval,mul_add,Finset.sum_add_distrib]

lemma eval_mul (c : ℝ) (f : ℤ → ℝ) :
    u.eval (fun k => c*f k) = c*u.eval f := by
  simp only [eval,Finset.mul_sum,mul_left_comm c]

lemma eval_mono (h : ∀ k ∈ u.J, f k ≤ g k) : u.eval f ≤ u.eval g :=
  Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (h _ hk) (u.pos k))

lemma eval_range (hf : unitSignal f) : u.eval f ∈ Icc (0:ℝ) 1 := by
  exact ⟨(u.eval_const 0).symm.le.trans (u.eval_mono fun k _ => (hf k).1),
    (u.eval_mono (g := fun _ => 1) fun k _ => (hf k).2).trans (u.eval_const 1).le⟩

lemma eval_norm (h : ∀ k ∈ u.J, |f k-g k| ≤ a) : |u.eval f-u.eval g| ≤ a := by
  rw [← eval_sub]
  exact abs_le.mpr ⟨(u.eval_const (-a)).symm.le.trans
    (u.eval_mono fun k hk => (abs_le.mp (h k hk)).1),
    (u.eval_mono (g := fun _ => a) fun k hk => (abs_le.mp (h k hk)).2).trans (u.eval_const a).le⟩

def spread := u.J ∪ u.J.image (·+1)

def diff (k : ℤ) := u.w (k-1)-u.w k

def gap (f : ℤ → ℝ) := u.eval (fun k => f (k+1))-u.eval f

lemma gap_sum (f : ℤ → ℝ) : u.gap f = ∑ k ∈ u.spread, u.diff k*f k := by
  simp only [gap,eval,diff,sub_mul,Finset.sum_sub_distrib]
  congr 1
  · have hs : ∑ k ∈ u.J.image (·+1), u.w (k-1)*f k =
        ∑ k ∈ u.J, u.w k*f (k+1) := by
      rw [Finset.sum_image (by intro i _ j _ h; exact add_right_cancel h)]
      simp
    rw [← hs]
    refine Finset.sum_subset Finset.subset_union_right (fun k _ hk => ?_)
    rw [u.off _ (fun h => hk (Finset.mem_image.mpr ⟨k-1,h,by omega⟩)),zero_mul]
  · refine Finset.sum_subset Finset.subset_union_left (fun k _ hk => ?_)
    rw [u.off _ hk,zero_mul]

def tv := ∑ k ∈ u.spread, max (u.diff k) 0

def test (k : ℤ) : ℝ := if 0 ≤ u.diff k then 1 else 0

lemma test_ok : unitSignal u.test := by
  intro k
  unfold test
  split <;> norm_num

lemma test_eq : u.gap u.test = u.tv := by
  rw [gap_sum,tv]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold test
  split
  · next h => rw [max_eq_left h,mul_one]
  · next h => rw [max_eq_right (not_le.mp h).le,mul_zero]

lemma gap_le (hf : unitSignal f) : u.gap f ≤ u.tv := by
  rw [gap_sum,tv]
  refine Finset.sum_le_sum fun k _ => ?_
  rcases le_total 0 (u.diff k) with h|h
  · exact (mul_le_of_le_one_right h (hf k).2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg h (hf k).1).trans (le_max_right _ _)

lemma gap_bound (hf : unitSignal f) : |u.gap f| ≤ u.tv := by
  have hc : unitSignal (fun k => 1-f k) := by
    intro k
    exact ⟨sub_nonneg.mpr (hf k).2,sub_le_self _ (hf k).1⟩
  have h := u.gap_le hc
  unfold gap at h
  rw [eval_sub,eval_sub,eval_const] at h
  exact abs_le.mpr ⟨by unfold gap; linarith only [h],u.gap_le hf⟩

lemma tv_eq : 2*u.tv = ∑ k ∈ u.spread, |u.diff k| := by
  have h : ∑ k ∈ u.spread, u.diff k = 0 := by
    simpa only [mul_one,gap,eval_const,sub_self] using (u.gap_sum (fun _ => 1)).symm
  rw [← sub_zero (2*_ : ℝ),← h,tv,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases le_total 0 (u.diff k) with h|h
  · rw [max_eq_left h,abs_of_nonneg h]; ring
  · rw [max_eq_right h,abs_of_nonpos h]; ring

end Row

def reiter (w : ℕ → Row) := ∀ ε > 0, ∀ᶠ n in atTop, (w n).tv ≤ ε

end ThreeBody.SitnikovSize.Twin.Kernel

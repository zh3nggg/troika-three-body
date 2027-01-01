import ThreeBody.SitnikovSize.KernelRows

/-!
Decode disjoint sets of cells from the ability to reproduce arbitrary
finite binary words. Pair the words differing at exactly one position.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

open Classical in
def bad (E : Set ℤ) (k : ℤ) : ℝ := if k ∈ E then 0 else 1

lemma bad_range (E : Set ℤ) (k : ℤ) : bad E k ∈ Icc (0:ℝ) 1 := by
  unfold bad
  split <;> norm_num

lemma Row.eval_sum (u : Row) {ι : Type*} (T : Finset ι) (G : ι → ℤ → ℝ) :
    u.eval (fun k => ∑ i ∈ T, G i k) = ∑ i ∈ T, u.eval (G i) := by
  simp only [Row.eval,Finset.mul_sum]
  exact Finset.sum_comm

namespace Vote

abbrev Words (m : ℕ) := Fin m → Bool

def miss (x : ℝ) (b : Bool) := if b then 1-x else x

def errors {m : ℕ} (f : Words m → ℤ → ℝ) (i : Fin m) (k : ℤ) :=
  ∑ b, miss (f b k) (b i)

def size (m : ℕ) := (Fintype.card (Words m) : ℝ)

def assigned {m : ℕ} (f : Words m → ℤ → ℝ) (i : Fin m) := {k | 4*errors f i k < size m}

variable {m : ℕ} {f : Words m → ℤ → ℝ} {i j : Fin m} {k : ℤ}

def toggle (i : Fin m) (b : Words m) : Words m :=
  fun j => if j = i then !(b j) else b j

def flip (i : Fin m) : Equiv.Perm (Words m) :=
  let ht : Function.Involutive (toggle i) := by
    intro b
    funext j
    by_cases h : j = i <;> simp [toggle,h]
  ⟨toggle i,toggle i,ht,ht⟩

lemma pair {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (a b : Bool) :
    1 ≤ miss x a + miss x b + (miss y (!a) + miss y b) := by
  cases a <;> cases b <;> simp [miss] <;> linarith only [hx.1,hx.2,hy.1,hy.2]

lemma total_error (hf : ∀ b, unitSignal (f b)) (hn : i ≠ j) (k : ℤ) :
    size m ≤ 2*(errors f i k + errors f j k) := by
  let L (b : Words m) := miss (f b k) (b i) + miss (f b k) (b j)
  have he (b) : 1 ≤ L b + L (flip i b) := by
    have hi : flip i b i = !(b i) := by change toggle i b i = _; simp [toggle]
    have hj : flip i b j = b j := by change toggle i b j = _; simp [toggle,Ne.symm hn]
    rw [show L (flip i b) = miss (f (flip i b) k) (!(b i)) + miss (f (flip i b) k) (b j)
      by unfold L; rw [hi,hj]]
    exact pair (hf b k) (hf (flip i b) k) _ _
  have hh := Finset.sum_le_sum (s := Finset.univ) fun b _ => he b
  rw [Finset.sum_add_distrib,Equiv.sum_comp (flip i) L] at hh
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,L,
    Finset.sum_add_distrib,size,errors,two_mul] using hh

lemma disjoint (hf : ∀ b, unitSignal (f b)) (hn : i ≠ j) :
    Disjoint (assigned f i) (assigned f j) := by
  apply disjoint_left.mpr
  intro k hi hj
  change 4*errors f i k < size m at hi
  change 4*errors f j k < size m at hj
  linarith only [total_error hf hn k,hi,hj]

lemma lost (u : Row) (hf : ∀ b, unitSignal (f b)) (i : Fin m) {q : ℝ}
    (hu : ∀ b, |u.eval (f b)-(if b i then 1 else 0)| ≤ q) :
    u.eval (bad (assigned f i)) ≤ 4*q := by
  have hc : u.eval (errors f i) ≤ size m*q := by
    have he (b) : u.eval (fun k => miss (f b k) (b i)) ≤ q := by
      have hh := hu b
      cases hb : b i
      · simpa only [miss,hb,Bool.false_eq_true,ite_false,sub_zero] using (abs_le.mp hh).2
      · simp only [miss,hb,ite_true,Row.eval_sub,Row.eval_const] at hh ⊢
        linarith only [(abs_le.mp hh).1]
    unfold errors
    rw [Row.eval_sum u Finset.univ (fun b k => miss (f b k) (b i))]
    exact (Finset.sum_le_sum (fun b _ => he b)).trans_eq (by simp [size])
  have hd : u.eval (fun k => size m * bad (assigned f i) k) ≤
      u.eval (fun k => 4 * errors f i k) := by
    apply u.eval_mono
    intro k _
    unfold bad
    split
    · rw [mul_zero]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun b _ => ?_)
      unfold miss
      split
      · exact sub_nonneg.mpr (hf b k).2
      · exact (hf b k).1
    · next hk => rw [mul_one]; exact le_of_not_gt hk
  rw [Row.eval_mul,Row.eval_mul] at hd
  apply le_of_mul_le_mul_left _ (show 0 < size m by unfold size; positivity)
  linarith only [hd,hc]

end Vote
end ThreeBody.SitnikovSize.Twin.Kernel

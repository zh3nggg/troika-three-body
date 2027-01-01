import ThreeBody.SitnikovSize.KernelVote
import ThreeBody.SitnikovSize.KernelNorm
import ThreeBody.SitnikovSize.KernelEscape

/-!
Arbitrary binary interpolation on tails gives disjoint high-mass
assignments on every finite interval of late row indices.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

open Vote

def exclusive (A : ℕ → Set ℤ) := ∀ i j, i ≠ j → Disjoint (A i) (A j)

def allocated (w : ℕ → Row) (q : ℝ) (N M : ℕ) :=
  ∃ A, exclusive A ∧ ∀ n, N ≤ n → n < M → (w n).eval (bad (A n)) ≤ q

def disjointMass (w : ℕ → Row) :=
  ∃ A, exclusive A ∧ ∀ ε > 0, ∀ᶠ n in atTop, (w n).eval (bad (A n)) ≤ ε

variable {w : ℕ → Row} {q : ℝ} {M N : ℕ}

theorem lowerBound.allocate (h : lowerBound (tail w N) q) (hq : 0 ≤ q) (M : ℕ) :
    allocated w (4*q) N M := by
  let extend (b : Words M) (n : ℕ) := if hn : n < M then b ⟨n,hn⟩ else false
  choose f hf hfit using fun b : Words M =>
    (lowerBound_iff hq).mp h (fun n => extend b (N+n))
  let A (n : ℕ) := if hn : n < M then assigned f ⟨n,hn⟩ else ∅
  refine ⟨A,fun i j hij => ?_,fun n hn hm => ?_⟩
  · unfold A
    split
    · split
      · exact Vote.disjoint hf (fun he => hij (congrArg Fin.val he))
      · simp
    · simp
  · unfold A
    rw [dite_eq_left hm]
    refine lost _ hf _ (fun b => ?_)
    have hh := hfit b (n-N)
    simpa only [tail,digit,Nat.add_sub_of_le hn,extend,dite_eq_left hm] using hh

lemma allocate_small (hw : worst w = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ M, allocated w ε N M := by
  have hh : sInf (budgets w) < ε/4 := hw.trans_lt (by positivity)
  obtain ⟨q,⟨hq,N,hN⟩,h⟩ := exists_lt_of_csInf_lt ⟨_,budgets_half w⟩ hh
  refine ⟨N,fun M => ?_⟩
  obtain ⟨A,hA,hfit⟩ := hN.allocate hq M
  exact ⟨A,hA,fun n hn hm => (hfit n hn hm).trans (by linarith only [h])⟩

lemma Row.member_of_lost {u : Row} {E : Set ℤ} {k : ℤ}
    (hu : u.eval (bad E) ≤ q) (hk : q < u.w k) : k ∈ E := by
  by_contra hn
  have hh : u.w k * bad E k ≤ u.eval (bad E) := by
    by_cases hj : k ∈ u.J
    · exact Finset.single_le_sum (f := fun i => u.w i * bad E i)
        (fun i _ => mul_nonneg (u.pos i) (bad_range E i).1) hj
    · rw [u.off k hj,zero_mul]
      exact (u.eval_range (bad_range E)).1
  rw [bad,ite_eq_right hn,mul_one] at hh
  exact hk.not_ge (hh.trans hu)

lemma zero_escapes (hw : worst w = 0) : escape w := by
  have hs (k : ℤ) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, (w n).w k ≤ ε := by
    obtain ⟨N,hN⟩ := allocate_small hw he
    by_cases hh : ∃ n ≥ N, ε < (w n).w k
    · obtain ⟨i,hi,hk⟩ := hh
      filter_upwards [eventually_gt_atTop i] with j hj
      obtain ⟨A,hA,hfit⟩ := hN (j+1)
      exact le_of_not_gt fun h => disjoint_left.mp (hA i j hj.ne)
        (Row.member_of_lost (hfit i hi (by omega)) hk)
        (Row.member_of_lost (hfit j (by omega) (by omega)) h)
    · exact eventually_atTop.mpr ⟨N,fun n hn => le_of_not_gt fun h => hh ⟨n,hn,h⟩⟩
  intro I ε he
  induction I using Finset.induction_on generalizing ε with
  | empty => exact Eventually.of_forall fun _ => by simpa using he.le
  | @insert k I hk ih =>
    filter_upwards [ih _ (half_pos he),hs k _ (half_pos he)] with n hi hn
    rw [Finset.sum_insert hk]
    linarith only [hi,hn]

end ThreeBody.SitnikovSize.Twin.Kernel

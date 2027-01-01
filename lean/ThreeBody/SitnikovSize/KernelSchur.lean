import ThreeBody.SitnikovSize.KernelRows

/-!
Schur's implication for finite probability rows. Binary tests suffice.
Baire's theorem fixes finitely many bits. The error on these coordinates
goes to zero by the single-site tests.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

abbrev Bits := ℤ → Bool

def bit (x : Bits) (k : ℤ) := if x k then (1:ℝ) else 0

lemma bit_unit (x : Bits) : unitSignal (bit x) := by
  intro k
  unfold bit
  split <;> norm_num

def weak (w : ℕ → Row) :=
  ∀ x : Bits, ∀ ε > 0, ∀ᶠ n in atTop, |(w n).gap (bit x)| ≤ ε

variable {w : ℕ → Row} {ε : ℝ}

lemma Row.gap_cont (u : Row) : Continuous fun x => u.gap (bit x) := by
  have hb (k : ℤ) : Continuous fun x : Bits => bit x k :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1:ℝ) else 0)).comp
      (continuous_apply k)
  simp_rw [Row.gap_sum]
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (hb k))

lemma weak.cylinder (h : weak w) (he : 0 < ε) :
    ∃ (I : Finset ℤ) (x : Bits), ∀ᶠ n in atTop,
      ∀ y : Bits, (∀ k ∈ I, y k = x k) → |(w n).gap (bit y)| ≤ ε := by
  let E (N : ℕ) := ⋂ n ≥ N, {x : Bits | |(w n).gap (bit x)| ≤ ε}
  have hc (N : ℕ) : IsClosed (E N) :=
    isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le (w n).gap_cont.abs continuous_const
  have hu : ⋃ N, E N = univ := by
    refine eq_univ_of_forall (fun x => ?_)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h x ε he)
    exact mem_iUnion.mpr ⟨N,mem_iInter₂.mpr hN⟩
  obtain ⟨N,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨I,U,hU,hs⟩ := isOpen_pi_iff.mp isOpen_interior x hx
  refine ⟨I,x,eventually_atTop.mpr ⟨N,fun n hn y hy => ?_⟩⟩
  have hmem : y ∈ E N := by
    refine interior_subset (hs ?_)
    intro k hk
    rw [hy k hk]
    exact (hU k hk).2
  exact mem_iInter₂.mp hmem n hn

lemma Row.spike (u : Row) (k : ℤ) :
    u.gap (bit (fun j => decide (j = k))) = u.diff k := by
  rw [gap_sum]
  by_cases hk : k ∈ u.spread
  · rw [Finset.sum_eq_single_of_mem k hk]
    · simp [bit]
    · intro j _ hj
      simp [bit,hj]
  · have hj : k ∉ u.J := fun h => hk (Finset.mem_union_left _ h)
    have hi : k-1 ∉ u.J := fun h => hk (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨k-1,h,by omega⟩))
    rw [Row.diff,u.off _ hj,u.off _ hi,sub_self]
    exact Finset.sum_eq_zero fun j h => by
      have hn : j ≠ k := fun he => hk (he ▸ h)
      simp [bit,hn]

lemma weak.small (h : weak w) (I : Finset ℤ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∑ k ∈ I, |(w n).diff k| ≤ ε := by
  induction I using Finset.induction_on generalizing ε with
  | empty => exact Eventually.of_forall fun _ => by simpa using he.le
  | @insert k I hk ih =>
    filter_upwards [ih (half_pos he),
      h (fun j => decide (j=k)) _ (half_pos he)] with n hi hn
    rw [Row.spike] at hn
    rw [Finset.sum_insert hk]
    linarith only [hi,hn]

lemma Row.tv_bound (u : Row) (I : Finset ℤ) (x : Bits) (ε : ℝ)
    (hu : ∀ y : Bits, (∀ k ∈ I, y k = x k) → |u.gap (bit y)| ≤ ε) :
    u.tv ≤ ε+∑ k ∈ I, |u.diff k| := by
  let y (k : ℤ) := if k ∈ I then x k else decide (0 ≤ u.diff k)
  have hy := (abs_le.mp (hu y (by intro k hk; simp [y,hk]))).2
  have bd : u.gap u.test-u.gap (bit y) ≤ ∑ k ∈ I, |u.diff k| := by
    rw [gap_sum,gap_sum,← Finset.sum_sub_distrib]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.inter_subset_right (s₁ := u.spread) (s₂ := I))
      (fun k _ _ => abs_nonneg (u.diff k)))
    rw [show u.spread ∩ I = u.spread.filter (· ∈ I) by ext; simp,Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ I
    · simp only [hk,ite_true,y,bit,test]
      split <;> split <;> simp [le_abs_self,neg_le_abs]
    · simp [hk,y,bit,test]
  rw [u.test_eq] at bd
  linarith only [bd,hy]

theorem reiter_iff : reiter w ↔ weak w := by
  constructor
  · intro h x ε he
    exact (h ε he).mono fun n hn => ((w n).gap_bound (bit_unit x)).trans hn
  · intro h ε he
    obtain ⟨I,x,hx⟩ := h.cylinder (half_pos he)
    filter_upwards [hx,h.small I (half_pos he)] with n hn hi
    linarith only [(w n).tv_bound I x _ hn,hi]

end ThreeBody.SitnikovSize.Twin.Kernel

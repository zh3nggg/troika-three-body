import ThreeBody.SitnikovSize.KernelRows

/-!
A Reiter sequence loses all mass on finite sets. Finite support also
allows each observed coordinate to be assigned to its first stage.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

variable {w : ℕ → Row} {f g : ℤ → ℝ} {a : ℝ} {M N : ℕ}

lemma Row.weight_le (u : Row) (i : ℤ) : u.w i ≤ u.tv := by
  let f (k : ℤ) : ℝ := if i < k then 1 else 0
  have hf : unitSignal f := by intro k; unfold f; split <;> norm_num
  have he : u.gap f = u.w i := by
    rw [Row.gap,← Row.eval_sub,Row.eval]
    by_cases h : i ∈ u.J
    · rw [Finset.sum_eq_single_of_mem i h]
      · simp [f]
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with hh|hh
        · simp [f,show ¬i < k+1 by omega,hh.not_gt]
        · simp [f,hh,show i < k+1 by omega]
    · rw [u.off _ h]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hn : k ≠ i := fun e => h (e ▸ hk)
      rcases lt_or_gt_of_ne hn with hh|hh
      · simp [f,show ¬i < k+1 by omega,hh.not_gt]
      · simp [f,hh,show i < k+1 by omega]
  exact he.symm.le.trans (u.gap_le hf)

def escape (w : ℕ → Row) :=
  ∀ (I : Finset ℤ), ∀ ε > 0, ∀ᶠ n in atTop, ∑ k ∈ I, (w n).w k ≤ ε

theorem reiter.escape (hw : reiter w) : escape w := by
  intro I ε he
  induction I using Finset.induction_on generalizing ε with
  | empty => exact Eventually.of_forall fun _ => by simpa using he.le
  | @insert k I hk ih =>
    filter_upwards [ih _ (half_pos he),hw _ (half_pos he)] with n hi hn
    rw [Finset.sum_insert hk]
    linarith only [hi,hn,(w n).weight_le k]

lemma Row.exception (u : Row) (I : Finset ℤ) (hf : unitSignal f) (hg : unitSignal g)
    (ha : 0 ≤ a) (h : ∀ k ∈ u.J, k ∉ I → |f k-g k| ≤ a) :
    |u.eval f-u.eval g| ≤ a + ∑ k ∈ I, u.w k := by
  rw [← Row.eval_sub]
  have hi : ∑ k ∈ u.J, (if k ∈ I then u.w k else 0) ≤ ∑ k ∈ I, u.w k := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hk => (Finset.mem_filter.mp hk).2) (fun k _ _ => u.pos k)
  apply le_trans _ (add_le_add_right hi a)
  conv_rhs => lhs; rw [← u.eval_const a]
  rw [Row.eval,Row.eval,← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [abs_mul,abs_of_nonneg (u.pos k)]
  by_cases hm : k ∈ I
  · have hh : |f k-g k| ≤ 1 := abs_le.mpr
      ⟨by linarith only [(hf k).1,(hg k).2],by linarith only [(hf k).2,(hg k).1]⟩
    rw [ite_eq_left hm]
    exact (mul_le_of_le_one_right (u.pos k) hh).trans
      (le_add_of_nonneg_left (mul_nonneg (u.pos k) ha))
  · rw [ite_eq_right hm,add_zero]
    exact mul_le_mul_of_nonneg_left (h k hk hm) (u.pos k)

def seen (w : ℕ → Row) (N : ℕ) := (Finset.range N).biUnion fun n => (w n).J

lemma seen_mono (w : ℕ → Row) (h : M ≤ N) : seen w M ⊆ seen w N := by
  intro k hk
  obtain ⟨n,hn,hi⟩ := Finset.mem_biUnion.mp hk
  exact Finset.mem_biUnion.mpr ⟨n,Finset.range_mono h hn,hi⟩

end ThreeBody.SitnikovSize.Twin.Kernel

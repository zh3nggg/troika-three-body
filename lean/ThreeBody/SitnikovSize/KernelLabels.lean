import ThreeBody.SitnikovSize.KernelAllocate
import ThreeBody.SitnikovSize.KernelStages

/-!
Glue the finite allocations by the first stage of a cell. On a late
row only two neighboring allocations can matter outside a set of
vanishing mass.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

variable {w : ℕ → Row} {start : ℕ → ℕ} {A : ℕ → ℕ → Set ℤ} {j n : ℕ}

lemma Row.old_mass (u : Row) (I : Finset ℤ) :
    u.eval (fun k => if k ∈ I then 1 else 0) ≤ ∑ k ∈ I, u.w k := by
  simp only [Row.eval,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hk => (Finset.mem_filter.mp hk).2) (fun k _ _ => u.pos k)

namespace Stages
variable (t : Stages w start)

def labels (A : ℕ → ℕ → Set ℤ) (i : ℕ) := {k | k ∈ A (t.first k) i}

lemma labels_exclusive (ha : ∀ i, exclusive (A i)) : exclusive (t.labels A) :=
  fun i j h => disjoint_left.mpr fun k hi hj => disjoint_left.mp (ha (t.first k) i j h) hi hj

lemma label_cost (hr : n < t.cut (j+2)) :
    (w n).eval (bad (t.labels A n)) ≤ (∑ k ∈ seen w (t.cut j), (w n).w k) +
      ((w n).eval (bad (A j n)) + (w n).eval (bad (A (j+1) n))) := by
  apply le_trans _ (add_le_add_left ((w n).old_mass (seen w (t.cut j))) _)
  rw [← Row.eval_add,← Row.eval_add]
  apply Row.eval_mono
  intro k hk
  have hh := (bad_range (A j n) k).1
  have hu := (bad_range (A (j+1) n) k).1
  split
  · exact (bad_range _ _).2.trans (le_add_of_nonneg_right (add_nonneg hh hu))
  · next hn =>
    rw [zero_add]
    have he : bad (t.labels A n) k = bad (A (t.first k) n) k := by
      by_cases hh : k ∈ A (t.first k) n
      · have hk' : k ∈ t.labels A n := hh
        rw [bad,bad,ite_eq_left hk',ite_eq_left hh]
      · have hk' : k ∉ t.labels A n := hh
        rw [bad,bad,ite_eq_right hk',ite_eq_right hh]
    rw [he]
    rcases t.active hr hk hn with he|he
    · rw [he]; exact le_add_of_nonneg_right hu
    · rw [he]; exact le_add_of_nonneg_left hh

lemma label_estimate
    (h : ∀ i n, start (i-1) ≤ n → n < t.cut (i+2) → (w n).eval (bad (A i n)) ≤ 1/(i+2:ℝ))
    (hl : t.cut (j+1) ≤ n) (hr : n < t.cut (j+2)) :
    (w n).eval (bad (t.labels A n)) ≤ 3/(j+2:ℝ) := by
  have ha := h j n ((t.late j _ (Nat.sub_le _ _)).trans hl) hr
  have hb := h (j+1) n ((t.late j _ (by omega)).trans hl)
    (hr.trans (t.growing (by omega : j+2 < j+1+2)))
  have hu : 1/((↑(j+1 : ℕ):ℝ)+2) ≤ 1/(j+2:ℝ) := by
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  apply (t.label_cost hr).trans
  rw [show 3/(j+2:ℝ) = 3*(1/(j+2:ℝ)) by ring]
  linarith only [t.past j n hl,ha,hb,hu]

end Stages

theorem zero_labels (hw : worst w = 0) : disjointMass w := by
  choose L hL using fun i : ℕ => allocate_small hw (show (0:ℝ) < 1/(i+2:ℝ) by positivity)
  let start i := max (L i) (L (i+1))
  obtain ⟨t⟩ := (zero_escapes hw).stages start
  choose A ha hf using fun i => hL i (t.cut (i+2))
  have hold (i n : ℕ) (hn : start (i-1) ≤ n) (hr : n < t.cut (i+2)) :
      (w n).eval (bad (A i n)) ≤ 1/(i+2:ℝ) := by
    refine hf i n ?_ hr
    cases i with
    | zero => exact (le_max_left _ _).trans hn
    | succ i => exact (le_max_right _ _).trans hn
  refine ⟨t.labels A,t.labels_exclusive ha,fun ε he => ?_⟩
  obtain ⟨J,hJ⟩ := exists_nat_gt (3/ε)
  filter_upwards [eventually_ge_atTop (t.cut (J+1))] with n hn
  have hm : StrictMono (fun i => t.cut (i+1)) := fun _ _ h => t.growing (Nat.succ_lt_succ h)
  obtain ⟨j,hj,hjl,hjr⟩ := hm.tendsto_atTop.exists_le_lt_succ (a := J) hn
  apply (t.label_estimate hold hjl hjr).trans
  rw [div_le_iff₀' (by positivity : 0 < (j:ℝ)+2)]
  have hu : 3/ε ≤ (j:ℝ)+2 :=
    hJ.le.trans ((show (J:ℝ) ≤ j by exact_mod_cast hj).trans (by linarith))
  exact (div_le_iff₀ he).mp hu

end ThreeBody.SitnikovSize.Twin.Kernel

import ThreeBody.SitnikovSize.KernelLinear

/-!
The exact obstruction to fitting the prescribed row values with a
uniform error q. Only finite sums are involved in each certificate.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

def column (w : ℕ → Row) (T : Finset ℕ) (l : ℕ → ℝ) (k : ℤ) :=
  ∑ n ∈ T, l n * (w n).w k

def supportCost (w : ℕ → Row) (T : Finset ℕ) (l : ℕ → ℝ) :=
  ∑ k ∈ T.biUnion (fun n => (w n).J), max (column w T l k) 0

def dual (w : ℕ → Row) (c : ℕ → ℝ) (q : ℝ) :=
  ∀ (T : Finset ℕ) (l : ℕ → ℝ),
    ∑ n ∈ T, l n*c n ≤ supportCost w T l + q*∑ n ∈ T, |l n|

variable {w : ℕ → Row} {f : ℤ → ℝ} {c : ℕ → ℝ} {q : ℝ}

lemma exchange (w : ℕ → Row) (T : Finset ℕ) (l : ℕ → ℝ) (f : ℤ → ℝ) :
    ∑ n ∈ T, l n*(w n).eval f =
      ∑ k ∈ T.biUnion (fun n => (w n).J), column w T l k*f k := by
  simp only [column,Finset.sum_mul]
  rw [Finset.sum_comm (s := T.biUnion _)]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Row.eval,Finset.mul_sum,mul_assoc]
  refine Finset.sum_subset (fun k hk => Finset.mem_biUnion.mpr ⟨n,hn,hk⟩) ?_
  intro k _ hk
  rw [(w n).off _ hk,zero_mul,mul_zero]

lemma support_bound (w : ℕ → Row) (T : Finset ℕ) (l : ℕ → ℝ) (hf : unitSignal f) :
    ∑ n ∈ T, l n*(w n).eval f ≤ supportCost w T l := by
  rw [exchange,supportCost]
  refine Finset.sum_le_sum fun k _ => ?_
  rcases le_total 0 (column w T l k) with h|h
  · exact (mul_le_of_le_one_right h (hf k).2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg h (hf k).1).trans (le_max_right _ _)

lemma support_eq (w : ℕ → Row) (T : Finset ℕ) (l : ℕ → ℝ) :
    ∃ f, unitSignal f ∧ ∑ n ∈ T, l n*(w n).eval f = supportCost w T l := by
  let f (k : ℤ) : ℝ := if 0 ≤ column w T l k then 1 else 0
  refine ⟨f,fun k => by unfold f; split <;> norm_num,?_⟩
  rw [exchange,supportCost]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold f
  split
  · next h => rw [max_eq_left h,mul_one]
  · next h => rw [max_eq_right (not_le.mp h).le,mul_zero]

lemma feasible.dual (h : feasible w c q) : dual w c q := by
  obtain ⟨f,hf,ha⟩ := h
  intro T l
  have he (n) : l n*c n ≤ l n*(w n).eval f+q* |l n| := by
    rw [← sub_le_iff_le_add',← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm,mul_comm q]
    exact mul_le_mul_of_nonneg_left (ha n) (abs_nonneg _)
  have hh := Finset.sum_le_sum (s := T) (fun n _ => he n)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  exact hh.trans (add_le_add_left (support_bound w T l hf) _)

lemma dual.feasible (h : dual w c q) (hq : 0 ≤ q) : feasible w c q := by
  by_contra hn
  obtain ⟨T,l,hl⟩ := certificate hn
  obtain ⟨f,hf,he⟩ := support_eq w T l
  let e (n : ℕ) := if 0 ≤ l n then q else -q
  have hu (n) : e n ∈ Icc (-q) q := by
    unfold e
    split <;> exact ⟨by linarith only [hq],by linarith only [hq]⟩
  have hm : (f,e) ∈ box q :=
    ⟨⟨fun k => (hf k).1,fun n => (hu n).1⟩,fun k => (hf k).2,fun n => (hu n).2⟩
  have hh := hl _ hm
  have ha (n) : l n * e n = q* |l n| := by
    unfold e
    split
    · next h => rw [abs_of_nonneg h,mul_comm]
    · next h => rw [abs_of_nonpos (not_le.mp h).le]; ring
  simp only [mul_add,ha,Finset.sum_add_distrib,he,← Finset.mul_sum] at hh
  exact hh.not_ge (h T l)

theorem dual_iff (hq : 0 ≤ q) : dual w c q ↔ feasible w c q :=
  ⟨fun h => h.feasible hq,feasible.dual⟩

end ThreeBody.SitnikovSize.Twin.Kernel

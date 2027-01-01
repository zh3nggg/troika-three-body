import ThreeBody.SitnikovSize.KernelPrice

/-!
For interpolation of arbitrary row targets the relevant quantity
is the lower l¹ bound on signed combinations of the probability rows.
It is enough to test binary targets.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

def digit (b : ℕ → Bool) (n : ℕ) := if b n then (1:ℝ) else 0

lemma digit_legal (b : ℕ → Bool) : legalTarget (digit b) := by
  intro n
  unfold digit
  split <;> norm_num

def normSum (w : ℕ → Row) (T : Finset ℕ) (l : ℕ → ℝ) :=
  ∑ k ∈ T.biUnion (fun n => (w n).J), |column w T l k|

def lowerBound (w : ℕ → Row) (q : ℝ) :=
  ∀ (T : Finset ℕ) (l : ℕ → ℝ), (1-2*q)*(∑ n ∈ T, |l n|) ≤ normSum w T l

variable {w : ℕ → Row} {c : ℕ → ℝ} {q : ℝ}

lemma plus_eq (a : ℝ) : 2*max a 0 = a+ |a| := by
  rcases le_total 0 a with h|h
  · rw [max_eq_left h,abs_of_nonneg h]; ring
  · rw [max_eq_right h,abs_of_nonpos h]; ring

lemma row_norm (w : ℕ → Row) (T : Finset ℕ) (l : ℕ → ℝ) :
    2*supportCost w T l = (∑ n ∈ T, l n)+normSum w T l := by
  have hh := exchange w T l (fun _ => 1)
  simp only [Row.eval_const,mul_one] at hh
  rw [supportCost,normSum,Finset.mul_sum,hh,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => plus_eq _

lemma target_norm (T : Finset ℕ) (l : ℕ → ℝ) :
    2*(∑ n ∈ T, max (l n) 0) = (∑ n ∈ T, l n)+(∑ n ∈ T, |l n|) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => plus_eq _

lemma lowerBound.dual (h : lowerBound w q) (hc : legalTarget c) : dual w c q := by
  intro T l
  have hu : ∑ n ∈ T, l n*c n ≤ ∑ n ∈ T, max (l n) 0 := by
    refine Finset.sum_le_sum fun n _ => ?_
    rcases le_total 0 (l n) with hn|hn
    · exact (mul_le_of_le_one_right hn (hc n).2).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hn (hc n).1).trans (le_max_right _ _)
  exact hu.trans (by linarith only [h T l,row_norm w T l,target_norm T l])

lemma lowerBound.of_bits (h : ∀ b, Kernel.dual w (digit b) q) : lowerBound w q := by
  intro T l
  let b n := decide (0 ≤ l n)
  have he (n) : l n*digit b n = max (l n) 0 := by
    by_cases hn : 0 ≤ l n
    · simp [digit,b,hn]
    · simp [digit,b,hn,max_eq_right (not_le.mp hn).le]
  have hh := h b T l
  simp_rw [he] at hh
  linarith only [hh,row_norm w T l,target_norm T l]

theorem lowerBound_iff (hq : 0 ≤ q) :
    lowerBound w q ↔ ∀ b, feasible w (digit b) q :=
  ⟨fun h b => (h.dual (digit_legal b)).feasible hq,
    fun h => lowerBound.of_bits fun b => (h b).dual⟩

def budgets (w : ℕ → Row) := {q : ℝ | 0 ≤ q ∧ ∃ N, lowerBound (tail w N) q}

def worst (w : ℕ → Row) := sInf (budgets w)

lemma budgets_half (w : ℕ → Row) : 1/2 ∈ budgets w :=
  ⟨by norm_num,0,(lowerBound_iff (by norm_num)).mpr fun b => (digit_legal b).half _⟩

lemma worst_le (h : q ∈ budgets w) : worst w ≤ q :=
  csInf_le ⟨0,fun _ hv => hv.1⟩ h

lemma worst_mem (w : ℕ → Row) : worst w ∈ Icc 0 (1/2) :=
  ⟨le_csInf ⟨_,budgets_half w⟩ (fun _ hv => hv.1),worst_le (budgets_half w)⟩

lemma optimum_le_worst (w : ℕ → Row) (hc : legalTarget c) : optimum w c ≤ worst w := by
  apply le_csInf ⟨_,budgets_half w⟩
  rintro q ⟨hq,N,hN⟩
  exact (hc.optimum_le w N).trans ((price_iff (hc.after N) hq).mpr
    ((hN.dual (hc.after N)).feasible hq))

end ThreeBody.SitnikovSize.Twin.Kernel

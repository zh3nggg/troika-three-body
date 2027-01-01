import ThreeBody.SitnikovSize.HistoryEnvelope
import ThreeBody.SitnikovSize.FlexDigits

/-!
Prescribed disjoint windows, with no passage to a subsequence. It
suffices to test each left endpoint against all preceding right endpoints.
The ratio of consecutive endpoints characterizes universality.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

structure Windows (a b : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < a n
  ordered : ∀ n, a n ≤ b n
  separated : ∀ n, b n < a (n+1)
  diverge : Tendsto a atTop atTop

def requests (a b x : ℕ → ℝ) : Data :=
  {p | ∃ n, p.1 ∈ Icc (a n) (b n) ∧ p.2 = x n}

def consistent (a b x : ℕ → ℝ) :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ m < n,
    a n*x n-b m*x m ∈ Icc (-(ε*a n)) (a n-b m+ε*a n)

def sparse (a b : ℕ → ℝ) :=
  Tendsto (fun n => b n/a (n+1)) atTop (𝓝 0)

variable {a b x : ℕ → ℝ} {n m : ℕ} {t T ε : ℝ}

lemma Windows.mono (h : Windows a b) : StrictMono b :=
  strictMono_nat_of_lt_succ fun i => (h.separated i).trans_le (h.ordered _)

lemma Windows.bound (h : Windows a b) (hm : m < n) : b m < a n := by
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun i =>
    (h.ordered i).trans_lt (h.separated _)
  exact (h.separated m).trans_le (ha.monotone hm)

lemma Windows.late (h : Windows a b) (ht : a n ≤ t) (hm : t ∈ Icc (a m) (b m)) :
    n ≤ m := le_of_not_gt fun h' => (h.bound h').not_ge (ht.trans hm.2)

lemma Windows.valid (h : Windows a b) (hx : legal x) : valid (requests a b x) := by
  rintro t c ⟨i,hi,he⟩
  change c = x i at he
  exact ⟨(h.positive i).le.trans hi.1,he.symm ▸ hx i⟩

lemma Windows.compatible_iff (h : Windows a b) (hx : legal x) :
    compatible (requests a b x) ↔ consistent a b x := by
  constructor
  · intro hc ε he
    filter_upwards [h.diverge.eventually (hc ε he)] with n hn
    intro m hm
    exact hn _ ⟨n,⟨le_rfl,h.ordered n⟩,rfl⟩ _ _ ⟨m,⟨h.ordered m,le_rfl⟩,rfl⟩ (h.bound hm).le
  · intro hc ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hc ε he)
    filter_upwards [eventually_ge_atTop (a N)] with T ht
    rintro c ⟨n,hn,hc'⟩ t d ⟨m,hm,hd⟩ hst
    change c = x n at hc'
    change d = x m at hd
    subst c d
    change T ∈ Icc (a n) (b n) at hn
    change t ∈ Icc (a m) (b m) at hm
    have hu := mul_nonneg he.le ((h.positive n).le.trans hn.1)
    rcases lt_or_eq_of_le (h.late (hm.1.trans hst) hn) with hl|heq
    · have hp := hN n (h.late ht hn) m hl
      have h₁ := sub_nonneg.mpr hn.1
      have h₂ := sub_nonneg.mpr hm.2
      constructor <;> linarith only [hp.1,hp.2,mul_le_mul_of_nonneg_left hn.1 he.le,
        mul_nonneg h₁ (hx n).1,mul_nonneg h₂ (hx m).1,
        mul_le_of_le_one_right h₁ (hx n).2,mul_le_of_le_one_right h₂ (hx m).2]
    · subst m
      have hs := sub_nonneg.mpr hst
      constructor <;> linarith only [hu,mul_nonneg hs (hx n).1,mul_le_of_le_one_right hs (hx n).2]

lemma sparse.consistent (hs : sparse a b) (h : Windows a b) (hx : legal x) :
    consistent a b x := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds he))
  filter_upwards [eventually_gt_atTop N] with n hn
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hl := (div_lt_iff₀ (h.positive (k+1))).mp (hN k (by omega))
  have hb : b m ≤ ε * a (k+1) := (h.mono.monotone (show m ≤ k by omega)).trans hl.le
  have hp := (h.positive m).le.trans (h.ordered m)
  have ha := (h.positive (k+1)).le
  constructor <;> linarith only [hb,mul_nonneg hp (hx m).1,mul_le_of_le_one_right hp (hx m).2,
    mul_nonneg ha (hx (k+1)).1,mul_le_of_le_one_right ha (hx (k+1)).2]

def alternating (n : ℕ) : ℝ := if Even n then 1 else 0

lemma alternating_legal : legal alternating := by
  intro i
  unfold alternating
  split <;> simp

theorem alternating_iff_sparse (h : Windows a b) :
    consistent a b alternating ↔ sparse a b := by
  refine ⟨?_,fun hs => hs.consistent h alternating_legal⟩
  intro hc
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc _ (half_pos he))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hu := hN (n+1) (hn.trans n.le_succ) n n.lt_succ_self
  have hp := h.positive (n+1)
  have hq := (h.positive n).le.trans (h.ordered n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hq hp.le),div_lt_iff₀ hp]
  by_cases hh : Even n
  · simp [alternating,Nat.even_add_one,hh] at hu
    linarith only [hu.1,mul_pos he hp]
  · simp [alternating,Nat.even_add_one,hh] at hu
    linarith only [hu.2,mul_pos he hp]

end ThreeBody.SitnikovSize.Twin.Flex

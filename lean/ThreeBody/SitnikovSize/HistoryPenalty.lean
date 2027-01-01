import ThreeBody.SitnikovSize.HistoryColumns

/-!
The exact worst-case error forced by a calendar. Shrinking any requested
fraction toward 1/2 by the critical amount makes the requests consistent.
A single alternating sequence forces the opposite inequality, already
along one orbit and for one pair of fixed physical sectors.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {a b x : ℕ → ℝ} {S : System} {d H V q ε : ℝ} {z : ℝ × ℝ}

def fractionCost (a b : ℕ → ℝ) (n : ℕ) := b n / (b n+a (n+1))

def cost (a b : ℕ → ℝ) := limsup (fractionCost a b) atTop

def damp (q : ℝ) (x : ℕ → ℝ) (n : ℕ) := q+(1-2*q)*x n

lemma Windows.cost_bounds (h : Windows a b) (n : ℕ) :
    fractionCost a b n ∈ Icc (0:ℝ) (1/2) := by
  have hb := (h.positive n).trans_le (h.ordered n)
  have ha := h.positive (n+1)
  unfold fractionCost
  refine ⟨by positivity,(div_le_iff₀ (add_pos hb ha)).mpr ?_⟩
  linarith only [h.separated n]

lemma Windows.upper (h : Windows a b) : IsBoundedUnder (· ≤ ·) atTop (fractionCost a b) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (h.cost_bounds n).2)

lemma Windows.lower (h : Windows a b) : IsCoboundedUnder (· ≤ ·) atTop (fractionCost a b) :=
  (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall fun n => (h.cost_bounds n).1)).isCoboundedUnder_le

lemma Windows.cost_range (h : Windows a b) : cost a b ∈ Icc (0:ℝ) (1/2) :=
  ⟨(le_limsup_iff h.lower h.upper).mpr fun _ hy => (Eventually.of_forall
    fun n => hy.trans_le (h.cost_bounds n).1).frequently,
    limsup_le_of_le h.lower (Eventually.of_forall fun n => (h.cost_bounds n).2)⟩

lemma damped_bounds (hq : q ∈ Icc (0:ℝ) (1/2)) (hx : legal x) (n : ℕ) :
    damp q x n ∈ Icc q (1-q) ∧ |damp q x n - x n| ≤ q := by
  have hu : 0 ≤ 1-2*q := by linarith only [hq.2]
  unfold damp
  rw [mem_Icc,abs_le]
  constructor <;> constructor <;> linarith only [mul_nonneg hu (hx n).1,
    mul_le_of_le_one_right hu (hx n).2,mul_nonneg hq.1 (hx n).1,
    mul_le_of_le_one_right hq.1 (hx n).2]

lemma damped_legal (hq : q ∈ Icc (0:ℝ) (1/2)) (hx : legal x) : legal (damp q x) := by
  intro n
  have hh := (damped_bounds hq hx n).1
  exact ⟨hq.1.trans hh.1,hh.2.trans (sub_le_self _ hq.1)⟩

theorem damped_consistent (h : Windows a b) (hx : legal x) :
    consistent a b (damp (cost a b) x) := by
  intro ε he
  let q := cost a b
  have hs : ∀ᶠ n in atTop, fractionCost a b n < q+ε/2 :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right q (half_pos he)) h.upper
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_gt_atTop N] with n hn
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hb := (h.positive k).trans_le (h.ordered k)
  have ha := h.positive (k+1)
  have hp := (div_lt_iff₀ (add_pos hb ha)).mp (hN k (by omega))
  have hd : (1-q)*b m ≤ (q+ε)*a (k+1) := by
    refine le_trans (mul_le_mul_of_nonneg_left (h.mono.monotone (show m ≤ k by omega))
      (show 0 ≤ 1-q by unfold q; linarith only [h.cost_range.2])) ?_
    linarith only [hp,mul_le_mul_of_nonneg_left (h.separated k).le he.le]
  have h₁ := (damped_bounds h.cost_range hx m).1
  have h₂ := (damped_bounds h.cost_range hx (k+1)).1
  have hm' := (h.positive m).le.trans (h.ordered m)
  unfold q at hd
  constructor <;> linarith only [hd,mul_le_mul_of_nonneg_left h₁.1 hm',
    mul_le_mul_of_nonneg_left h₁.2 hm',mul_le_mul_of_nonneg_left h₂.1 ha.le,
    mul_le_mul_of_nonneg_left h₂.2 ha.le]

lemma cost_step {E : Set ℝ} {s t : ℝ} (hs : 0 < s) (ht : s ≤ t)
    (hu : |occupation E s / s - 1| < q) (hl : |occupation E t / t - 0| < q) :
    s/(s+t) ≤ q := by
  have ht' := hs.trans_le ht
  have hh : 1-q < occupation E s / s := by linarith only [(abs_lt.mp hu).1]
  have hh' : occupation E t / t < q := by linarith only [(abs_lt.mp hl).2]
  rw [div_le_iff₀ (add_pos hs ht')]
  linarith only [(lt_div_iff₀ hs).mp hh,(div_lt_iff₀ ht').mp hh',occ_mono E ht]

theorem alternating_cost (h : Windows a b)
    (hh : ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ Icc (a n) (b n),
      reports S d z 1 H V T (alternating n) (q+ε)) : cost a b ≤ q := by
  apply (limsup_le_iff' h.lower h.upper).mpr
  intro y hy
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh _ (sub_pos.mpr hy))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hb := (h.positive n).trans_le (h.ordered n)
  have ha := hN n hn _ ⟨h.ordered n,le_rfl⟩
  have hc := hN (n+1) (hn.trans n.le_succ) _ ⟨le_rfl,h.ordered _⟩
  by_cases he : Even n
  · have h₁ := ha.1
    have h₂ := hc.1
    simp only [alternating,Nat.even_add_one,he,ite_true,not_true_eq_false,ite_false,
      show q + (y-q) = y by ring] at h₁ h₂
    exact cost_step hb (h.separated n).le h₁ h₂
  · have h₁ := ha.2
    have h₂ := hc.2
    simp only [alternating,Nat.even_add_one,he,ite_true,not_false_eq_true,ite_false,
      sub_zero,sub_self,show q + (y-q) = y by ring] at h₁ h₂
    exact cost_step hb (h.separated n).le h₁ (by rw [sub_zero]; exact h₂)

end ThreeBody.SitnikovSize.Twin.Flex

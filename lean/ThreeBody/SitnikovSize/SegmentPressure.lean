import ThreeBody.SitnikovSize.SegmentIndex

/-!
The nominal code. The last digit includes a linear allowance. Before
any adjustment this code satisfies the old strict pressure estimate.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {R : ℝ} {h N k i : ℕ} {P : ℕ → ℝ} {r : ℕ → ℕ}

namespace Grid
variable (g : Grid R h N)

def legal (r : ℕ → ℕ) := ∀ k, r k ≤ g.level k ^ 2

def digits (r : ℕ → ℕ) (i : ℕ) : Set ℕ :=
  let k := g.blockOf i
  let t := g.level k ^ 2-r k + allowance N (g.level k)
  if i < g.pair k then Iio N
  else if i = g.pair k then Icc (r k) (r k+1)
  else Icc t (t+1)

lemma plain_digits (lo : g.beginAt k ≤ i) (hi : i < g.pair k) :
    g.digits r i = Iio N := by
  simp only [digits,g.block_eq lo (by rw [g.beginAt_succ]; omega),ite_eq_left hi]

lemma first_digits (r : ℕ → ℕ) (k : ℕ) :
    g.digits r (g.pair k) = Icc (r k) (r k+1) := by
  simp [digits,g.block_eq (g.beginAt_le k) (by rw [g.beginAt_succ]; omega)]

lemma second_digits (r : ℕ → ℕ) (k : ℕ) :
    g.digits r (g.pair k+1) = Icc (g.level k ^ 2-r k + allowance N (g.level k))
      (g.level k ^ 2-r k + allowance N (g.level k)+1) := by
  have := g.beginAt_le k
  simp [digits,g.block_eq (i := g.pair k+1) (k := k) (by omega)
    (by rw [g.beginAt_succ]; omega)]

lemma split_large (r : ℕ → ℕ) (m l : ℕ) :
    ∃ k ≥ m, l ≤ r k ∨ l ≤ g.level k ^ 2-r k := by
  obtain ⟨k,hk,hg⟩ := ((eventually_ge_atTop m).and
    (g.late.eventually (eventually_ge_atTop (2*l)))).exists
  have h₁ : g.level k ≤ g.level k ^ 2 := by
    exact Nat.le_self_pow (by decide) _
  exact ⟨k,hk,by omega⟩

lemma large_digits (r : ℕ → ℕ) (m l : ℕ) :
    ∃ i ≥ m, ∀ j ∈ g.digits r i, l ≤ j := by
  obtain ⟨k,hk,h⟩ := g.split_large r m l
  have hh := hk.trans ((g.increasing.id_le _).trans (g.beginAt_le k))
  rcases h with ha|hb
  · refine ⟨g.pair k,hh,?_⟩
    rw [g.first_digits]
    exact fun _ hj => ha.trans hj.1
  · refine ⟨g.pair k+1,by omega,?_⟩
    rw [g.second_digits]
    exact fun _ hj => (hb.trans (Nat.le_add_right _ _)).trans hj.1

def nominal (r u : ℕ → ℕ) := ∀ i, u i ∈ g.digits r i

lemma schedule (hP : ∀ i, 1 ≤ P i) (hm : Monotone P)
    (hb : ∀ k : ℕ, ∀ ρ ∈ Icc (0:ℝ) 1, P (base ρ k+1) ≤ reserve h k)
    (hN : 1 ≤ partialSum (fun i => 1 / (2 * P i)) N) (hr : g.legal r) :
    ∃ F : ThreeBody.SitnikovSize.Schedule P, ∀ x, g.nominal r (F.code x) := by
  obtain ⟨a,ha⟩ := alphabet_of_sum (P := fun i => 2*P i)
    (fun i => by linarith only [hP i]) hN
  let plain : Binary := ⟨a.digit,a.shift,a.stretch,a.stretch⟩
  have available (i : ℕ) : ∃ c : Binary, (∀ x, c.digit x ∈ g.digits r i) ∧
      (∀ x, P (c.digit x) ≤ P N * g.bank i) ∧
      ∀ x y, c.digit x = c.digit y →
        P (c.digit x) * g.bank (i+1) * gap x y ≤
          g.bank i * gap (c.shift x) (c.shift y) := by
    obtain ⟨k,lo,hi⟩ := g.address i
    rw [g.beginAt_succ] at hi
    by_cases hlt : i < g.pair k
    · refine ⟨plain,?_,fun x => ?_,fun x y e => ?_⟩
      · rw [g.plain_digits lo hlt]
        exact ha
      · exact (hm (ha x).le).trans (le_mul_of_one_le_right (zero_le_one.trans (hP N))
          (g.bank_ge _))
      · rw [g.bank_next lo hlt]
        have ht := mul_le_mul_of_nonneg_left (a.weight x y e) (zero_le_one.trans (g.bank_ge i))
        change P (a.digit x) * (2 * g.bank i) * gap x y ≤ g.bank i * gap (a.shift x) (a.shift y)
        linarith only [ht]
    have hspecial : ∃ t ≤ span N (g.level k), g.digits r i = Icc t (t+1) := by
      by_cases he : i = g.pair k
      · rw [he,g.first_digits]
        exact ⟨_,(hr k).trans (Nat.le_add_right _ _),rfl⟩
      · rw [show i = g.pair k + 1 by omega,g.second_digits]
        exact ⟨g.level k ^ 2-r k + allowance N (g.level k),by unfold span; omega,rfl⟩
    obtain ⟨t,ht,hd⟩ := hspecial
    obtain ⟨c,hc⟩ := binary_alphabet t
    have hcost (x : UnitI) : P (c.digit x) ≤ reserve h (g.level k) :=
      (hm ((hc x).2.trans (Nat.succ_le_succ (ht.trans (g.max_price k))))).trans
        (hb _ 1 ⟨zero_le_one,le_rfl⟩)
    have hpay (x : UnitI) : P (c.digit x) * g.bank (i+1) ≤ g.bank i := by
      by_cases he : i = g.pair k
      · rw [he,g.bank_last,g.bank_pair,sq]
        exact mul_le_mul_of_nonneg_right (hcost x) (zero_le_one.trans (reserve_ge _ _))
      · rw [show i = g.pair k+1 by omega,g.bank_last,
          show g.pair k+1+1 = g.pair k+2 from rfl,g.bank_reset,mul_one]
        exact hcost x
    refine ⟨c,by rw [hd]; exact hc,fun x => ?_,?_⟩
    · exact (le_mul_of_one_le_right (zero_le_one.trans (hP _)) (g.bank_ge (i+1))).trans
        ((hpay x).trans (le_mul_of_one_le_left (zero_le_one.trans (g.bank_ge i)) (hP N)))
    · intro x y he
      have h₁ := gap_nonneg x y
      have h₂ := c.stretch _ _ he
      exact mul_le_mul (hpay x) (by linarith only [h₁,h₂]) h₁
        (zero_le_one.trans (g.bank_ge _))
  choose c hc hl ht using available
  have hlarge (m l : ℕ) : ∃ i ≥ m, ∀ x, l ≤ (c i).digit x := by
    obtain ⟨i,hi,hg⟩ := g.large_digits r m l
    exact ⟨i,hi,fun x => hg _ (hc i x)⟩
  let F : ThreeBody.SitnikovSize.Schedule P := ⟨g.bank,g.bank_ge,P N,hP N,
    fun i => (c i).digit,fun i => (c i).shift,hlarge,hl,fun i => (c i).stretch,ht⟩
  exact ⟨F,fun x i => hc i (F.state x i)⟩

end Grid

def pressure (A s : ℝ) (h N : ℕ) :=
  ∀ {R : ℝ} (g : Grid R h N) (r : ℕ → ℕ), g.legal r →
    ∃ F : ThreeBody.SitnikovSize.Schedule (fun i => factor A i ^ s), ∀ x, g.nominal r (F.code x)

theorem pressure_exists {A : ℝ} (hA : 1 ≤ A) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∃ h N, pressure A s h N := by
  obtain ⟨s,hs,N,hN⟩ := finite_pressure hA
  obtain ⟨h,hb⟩ := Neighbour.budget hA hs.2.le
  have hp : 0 ≤ s := by linarith only [hs.1]
  exact ⟨s,hs,h,N,fun g _ hr => g.schedule (fun i => one_le_rpow (factor_ge hA i) hp)
    (fun i j hij => rpow_le_rpow (zero_le_one.trans (factor_ge hA i)) (factor_mono hA hij) hp)
    hb hN hr⟩

end ThreeBody.SitnikovSize.Twin.Segment

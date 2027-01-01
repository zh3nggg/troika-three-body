import ThreeBody.SitnikovSize.TwinCalendar

/-!
Arbitrary assignments of the two pulse lengths, one target per block.
The allowed sets are finite, independent of the free parameter and fixed
by a single target digit. The ledger of NeighbourCode works unchanged.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {P : ℕ → ℝ}

def legal (θ : ℕ → ℝ) := ∀ k, θ k ∈ Icc (0:ℝ) 1

def digits (h N : ℕ) (θ : ℕ → ℝ) (i : ℕ) : Set ℕ :=
  let k := block h i
  if i < lastPair h k then Iio N
  else if i = lastPair h k then Icc (base (1-θ k) k) (base (1-θ k) k+1)
  else Icc (base (θ k) k) (base (θ k) k+1)

lemma finite_digits (h N : ℕ) (θ : ℕ → ℝ) (i : ℕ) : (digits h N θ i).Finite := by
  simp only [digits]
  split_ifs
  · exact finite_Iio _
  · exact finite_Icc _ _
  · exact finite_Icc _ _

lemma plain_digits (lo : offset h k ≤ i) (hi : i < lastPair h k) :
    digits h N θ i = Iio N := by
  simp only [digits,block_eq lo (by rw [offset_succ]; omega),ite_eq_left hi]

lemma first_digits (h N : ℕ) (θ : ℕ → ℝ) (k : ℕ) :
    digits h N θ (lastPair h k) = Icc (base (1-θ k) k) (base (1-θ k) k+1) := by
  simp [digits,block_eq (offset_le h k) (by rw [offset_succ]; omega)]

lemma second_digits (h N : ℕ) (θ : ℕ → ℝ) (k : ℕ) :
    digits h N θ (lastPair h k+1) = Icc (base (θ k) k) (base (θ k) k+1) := by
  have := offset_le h k
  simp [digits,block_eq (h := h) (i := lastPair h k+1) (k := k) (by omega)
    (by rw [offset_succ]; omega)]

lemma large_digits (hθ : legal θ) (m l : ℕ) :
    ∃ i ≥ m, ∀ j ∈ digits h N θ i, l ≤ j := by
  let k := m + 2*l
  have hh : m ≤ lastPair h k :=
    le_trans (Nat.le_add_right _ _) (((offset_mono h).id_le _).trans (offset_le _ _))
  rcases pair_large (hθ k) l k (Nat.le_add_left _ _) with h1|h1
  · refine ⟨lastPair h k,hh,?_⟩
    rw [first_digits]
    exact fun _ hj => h1.trans hj.1
  · refine ⟨lastPair h k+1,by omega,?_⟩
    rw [second_digits]
    exact fun _ hj => h1.trans hj.1

def realizes (F : Schedule P) (h N : ℕ) (θ : ℕ → ℝ) :=
  ∀ x i, F.code x i ∈ digits h N θ i

lemma schedule (hP : ∀ i, 1 ≤ P i) (hm : Monotone P)
    (hb : ∀ k : ℕ, ∀ ρ ∈ Icc (0:ℝ) 1, P (base ρ k+1) ≤ reserve h k)
    (hN : 1 ≤ partialSum (fun i => 1 / (2 * P i)) N) (hθ : legal θ) :
    ∃ F : Schedule P, realizes F h N θ := by
  obtain ⟨a,ha⟩ := alphabet_of_sum (P := fun i => 2*P i)
    (fun i => by linarith only [hP i]) hN
  let plain : Binary := ⟨a.digit,a.shift,a.stretch,a.stretch⟩
  have available (i : ℕ) : ∃ c : Binary, (∀ x, c.digit x ∈ digits h N θ i) ∧
      (∀ x, P (c.digit x) ≤ P N * account h i) ∧
      ∀ x y, c.digit x = c.digit y →
        P (c.digit x) * account h (i+1) * gap x y ≤
          account h i * gap (c.shift x) (c.shift y) := by
    obtain ⟨k,lo,hi⟩ := address h i
    rw [offset_succ] at hi
    by_cases hlt : i < lastPair h k
    · refine ⟨plain,?_,fun x => ?_,fun x y e => ?_⟩
      · rw [plain_digits lo hlt]
        exact ha
      · exact (hm (ha x).le).trans (le_mul_of_one_le_right (zero_le_one.trans (hP N))
          (account_ge _ _))
      · rw [account_next lo hlt]
        have ht := mul_le_mul_of_nonneg_left (a.weight x y e) (zero_le_one.trans (account_ge h i))
        change P (a.digit x) * (2 * account h i) * gap x y ≤ account h i * gap (a.shift x) (a.shift y)
        linarith only [ht]
    have hspecial : ∃ ρ ∈ Icc (0:ℝ) 1, digits h N θ i = Icc (base ρ k) (base ρ k+1) := by
      by_cases he : i = lastPair h k
      · rw [he,first_digits]
        exact ⟨_,⟨sub_nonneg.mpr (hθ k).2,sub_le_self _ (hθ k).1⟩,rfl⟩
      · rw [show i = lastPair h k + 1 by omega,second_digits]
        exact ⟨_,hθ k,rfl⟩
    obtain ⟨ρ,hρ,hd⟩ := hspecial
    obtain ⟨c,hc⟩ := binary_alphabet (base ρ k)
    have hcost (x : UnitI) : P (c.digit x) ≤ reserve h k :=
      (hm (hc x).2).trans (hb k ρ hρ)
    have hpay (x : UnitI) : P (c.digit x) * account h (i+1) ≤ account h i := by
      by_cases he : i = lastPair h k
      · rw [he,account_last,account_pair,sq]
        exact mul_le_mul_of_nonneg_right (hcost x) (zero_le_one.trans (reserve_ge _ _))
      · rw [show i = lastPair h k+1 by omega,account_last,
          show lastPair h k+1+1 = lastPair h k+2 from rfl,account_reset,mul_one]
        exact hcost x
    refine ⟨c,by rw [hd]; exact hc,fun x => ?_,binary_pay c hpay⟩
    exact (le_mul_of_one_le_right (zero_le_one.trans (hP _)) (account_ge h (i+1))).trans
      ((hpay x).trans (le_mul_of_one_le_left (zero_le_one.trans (account_ge h i)) (hP N)))
  choose c hc hl ht using available
  have hlarge (m l : ℕ) : ∃ i ≥ m, ∀ x, l ≤ (c i).digit x := by
    obtain ⟨i,hi,hg⟩ := large_digits (h := h) (N := N) hθ m l
    exact ⟨i,hi,fun x => hg _ (hc i x)⟩
  let F : Schedule P := ⟨account h,account_ge h,P N,hP N,
    fun i => (c i).digit,fun i => (c i).shift,hlarge,hl,fun i => (c i).stretch,ht⟩
  exact ⟨F,fun x i => hc i (F.state x i)⟩

theorem schedules {A : ℝ} (hA : 1 ≤ A) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∃ h N, ∀ θ, legal θ →
      ∃ F : Schedule (fun i => factor A i ^ s), realizes F h N θ := by
  obtain ⟨s,hs,N,hN⟩ := finite_pressure hA
  obtain ⟨h,hb⟩ := Neighbour.budget hA hs.2.le
  have hp : 0 ≤ s := by linarith only [hs.1]
  exact ⟨s,hs,h,N,fun _ hθ => schedule (fun i => one_le_rpow (factor_ge hA i) hp)
    (fun i j hij => rpow_le_rpow (zero_le_one.trans (factor_ge hA i)) (factor_mono hA hij) hp)
    hb hN hθ⟩

end ThreeBody.SitnikovSize.Twin.Flex

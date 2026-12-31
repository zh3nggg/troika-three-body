import ThreeBody.SitnikovSize.NeighbourCode

noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real Set

/-- Schedules whose two exceptional digits per block have prescribed proportions. -/
structure Plan (P : ℕ → ℝ) (θ : ℝ) where
  h : ℕ
  N : ℕ
  F : Schedule P
  ordinary_bound : ∀ k i, offset h k ≤ i → i < lastPair h k → ∀ x, F.code x i < N
  first : ∀ k x, F.code x (lastPair h k) ∈ Icc (base (1-θ) k) (base (1-θ) k+1)
  second : ∀ k x, F.code x (lastPair h k+1) ∈ Icc (base θ k) (base θ k+1)

abbrev Binary := Alphabet (fun _ => 2)

lemma pair_large {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (j k : ℕ) (hk : 2*j ≤ k) :
    j ≤ base (1-θ) k ∨ j ≤ base θ k := by
  by_contra! h
  have ha := (base_bounds hθ.1 k).1
  have hb := (base_bounds (sub_nonneg.mpr hθ.2) k).1
  have hc : (base (1-θ) k:ℝ) < j := by exact_mod_cast h.1
  have hd : (base θ k:ℝ) < j := by exact_mod_cast h.2
  have he : 2*(j:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [ha,hb,hc,hd,he,pulse_eq k,sq_nonneg (k:ℝ),Nat.cast_nonneg (α := ℝ) k]

variable {P : ℕ → ℝ} {θ : ℝ} {h : ℕ}

lemma binary_pay {i : ℕ} (a : Binary)
    (hpay : ∀ x, P (a.digit x) * account h (i+1) ≤ account h i) (x y : UnitI)
    (he : a.digit x = a.digit y) :
    P (a.digit x) * account h (i+1) * gap x y ≤ account h i * gap (a.shift x) (a.shift y) := by
  have h1 := (gap_nonneg x y)
  have h2 := a.stretch _ _ he
  exact mul_le_mul (hpay x) (by linarith only [h1,h2]) h1
    (zero_le_one.trans (account_ge _ _))

theorem plan_of_pressure (hP : ∀ i, 1 ≤ P i) (hm : Monotone P)
    (hb : ∀ k : ℕ, ∀ ρ ∈ Icc (0:ℝ) 1, P (base ρ k+1) ≤ reserve h k)
    {N : ℕ} (hN : 1 ≤ partialSum (fun i => 1 / (2 * P i)) N)
    (hθ : θ ∈ Icc (0:ℝ) 1) : Nonempty (Plan P θ) := by
  obtain ⟨a,ha⟩ := alphabet_of_sum (P := fun i => 2*P i)
    (fun i => by linarith only [hP i]) hN
  let plain : Binary := ⟨a.digit,a.shift,a.stretch,a.stretch⟩
  choose c hc using binary_alphabet
  let A (i : ℕ) : Binary :=
    let k := block h i
    if i < lastPair h k then plain
    else if i = lastPair h k then c (base (1-θ) k)
    else c (base θ k)
  have hθ' : 1-θ ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  have h₀ (k i : ℕ) (lo : offset h k ≤ i) (hi : i < lastPair h k) : A i = plain := by
    simp only [A,block_eq lo (by rw [offset_succ]; omega),ite_eq_left hi]
  have h₁ (k : ℕ) : A (lastPair h k) = c (base (1-θ) k) := by
    simp [A,block_eq (offset_le h k) (by rw [offset_succ]; omega)]
  have h₂ (k : ℕ) : A (lastPair h k+1) = c (base θ k) := by
    have := offset_le h k
    simp [A,block_eq (h := h) (i := lastPair h k+1) (k := k) (by omega)
      (by rw [offset_succ]; omega)]
  have hcost (k : ℕ) (ρ : ℝ) (hr : ρ ∈ Icc (0:ℝ) 1) (x : UnitI) :
      P ((c (base ρ k)).digit x) ≤ reserve h k := (hm (hc _ x).2).trans (hb k ρ hr)
  have hlarge (m l : ℕ) : ∃ i ≥ m, ∀ x, l ≤ (A i).digit x := by
    let k := m + 2*l
    have hh : m ≤ lastPair h k :=
      le_trans (Nat.le_add_right _ _) (((offset_mono h).id_le _).trans (offset_le _ _))
    rcases pair_large hθ l k (Nat.le_add_left _ _) with h1|h1
    · refine ⟨lastPair h k,hh,fun x => ?_⟩
      rw [h₁]
      exact h1.trans (hc _ _).1
    · refine ⟨lastPair h k+1,by omega,fun x => ?_⟩
      rw [h₂]
      exact h1.trans (hc _ _).1
  have hlimit (i : ℕ) (x : UnitI) : P ((A i).digit x) ≤ P N * account h i := by
    obtain ⟨k,lo,hi⟩ := address h i
    rw [offset_succ] at hi
    by_cases hlt : i < lastPair h k
    · rw [h₀ k i lo hlt]
      exact (hm (ha x).le).trans (le_mul_of_one_le_right (zero_le_one.trans (hP N))
        (account_ge _ _))
    apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans (account_ge h i)) (hP N))
    by_cases he : i = lastPair h k
    · rw [he,h₁,account_pair,sq]
      exact (hcost k _ hθ' x).trans (le_mul_of_one_le_right
        (zero_le_one.trans (reserve_ge h k)) (reserve_ge _ _))
    · rw [show i = lastPair h k+1 by omega,h₂,account_last]
      exact hcost k _ hθ x
  have hstep (i : ℕ) (x y : UnitI) (e : (A i).digit x = (A i).digit y) :
      P ((A i).digit x) * account h (i+1) * gap x y ≤
        account h i * gap ((A i).shift x) ((A i).shift y) := by
    obtain ⟨k,lo,hi⟩ := address h i
    rw [offset_succ] at hi
    by_cases hlt : i < lastPair h k
    · rw [h₀ k i lo hlt] at e ⊢
      rw [account_next lo hlt]
      have ht := mul_le_mul_of_nonneg_left (a.weight x y e) (zero_le_one.trans (account_ge h i))
      change P (a.digit x) * (2 * account h i) * gap x y ≤ account h i * gap (a.shift x) (a.shift y)
      linarith only [ht]
    apply binary_pay _ _ x y e
    intro w
    by_cases he : i = lastPair h k
    · rw [he,h₁,account_last,account_pair,sq]
      exact mul_le_mul_of_nonneg_right (hcost k _ hθ' w) (zero_le_one.trans (reserve_ge _ _))
    · rw [show i = lastPair h k+1 by omega,h₂,account_last,
        show lastPair h k+1+1 = lastPair h k+2 from rfl,account_reset,mul_one]
      exact hcost k _ hθ w
  let F : Schedule P := ⟨account h,account_ge h,P N,hP N,
    fun i => (A i).digit,fun i => (A i).shift,hlarge,hlimit,
    fun i => (A i).stretch,hstep⟩
  have hcode (x : UnitI) (i : ℕ) : F.code x i = (A i).digit (F.state x i) := rfl
  refine ⟨⟨h,N,F,fun k i lo hi x => ?_,fun k x => ?_,fun k x => ?_⟩⟩
  · rw [hcode,h₀ k i lo hi]
    exact ha _
  · rw [hcode,h₁]
    exact hc _ _
  · rw [hcode,h₂]
    exact hc _ _

/-- One exponent works for all assignments of time to the two ends. -/
theorem plans {A : ℝ} (hA : 1 ≤ A) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ θ ∈ Icc (0:ℝ) 1,
      Nonempty (Plan (fun i => factor A i ^ s) θ) := by
  obtain ⟨s,hs,N,hN⟩ := finite_pressure hA
  obtain ⟨h,hb⟩ := budget hA hs.2.le
  have hp : 0 ≤ s := by linarith only [hs.1]
  exact ⟨s,hs,fun θ hθ => plan_of_pressure (fun i => one_le_rpow (factor_ge hA i) hp)
    (fun i j hij => rpow_le_rpow (zero_le_one.trans (factor_ge hA i)) (factor_mono hA hij) hp)
    hb hN hθ⟩

end ThreeBody.SitnikovSize.Neighbour

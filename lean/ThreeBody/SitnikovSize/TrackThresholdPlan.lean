import ThreeBody.SitnikovSize.TrackThreshold

/-!
Arbitrarily slow growth of the deficit at exponent one. The long
flights can be placed beyond any prescribed time scale. There are
still enough choices for the full inverse-linear cylinder estimate.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackThreshold
open Real Set Filter Topology MeasureTheory Tracking

structure Sparse (g : ℝ → ℝ) (C : ℕ) (i : ℕ → ℕ) : Prop where
  short : ∀ n, Even n → i n+1 ≤ C
  long : ∀ n, ¬Even n → n ≤ i n ∧ ∀ T : ℝ, (i n:ℝ) ≤ T → ((n:ℝ)+3)^2 ≤ g T

variable {g : ℝ → ℝ} {C : ℕ} {i : ℕ → ℕ}

lemma Sparse.large (h : Sparse g C i) (m j : ℕ) : ∃ n ≥ m, j ≤ i n := by
  let n := 2*(m+j)+1
  have hn : ¬ Even n := by simp [n]
  exact ⟨n,by unfold n; omega,(show j ≤ n from by unfold n; omega).trans (h.long n hn).1⟩

def state (B : Family 1) (J : ℕ → ℕ) (x : UnitI) : ℕ → UnitI
  | 0 => x
  | n+1 => (B.letter (J n)).shift (state B J x n)

def sequence (B : Family 1) (J : ℕ → ℕ) (x : UnitI) (n : ℕ) :=
  (B.letter (J n)).digit (state B J x n)

lemma independent (B : Family 1) (J : ℕ → ℕ) : UnitCost (sequence B J) := by
  apply expanding (f := state B J) (fun _ => rfl)
  intro x y n he
  have hh := (B.letter (J n)).weight (state B J x n) (state B J y n) (he n le_rfl)
  exact (mul_le_mul_of_nonneg_right (weight_lower (A := 1) le_rfl _) (gap_nonneg _ _)).trans hh

theorem sparse_plan (hg : Tendsto g atTop atTop) :
    ∃ (C : ℕ) (k : UnitI → ℕ → ℕ), UnitCost k ∧ ∀ x, Sparse g C (k x) := by
  obtain ⟨B⟩ := family (A := 1) le_rfl
  have hh (n : ℕ) : ∃ j : ℕ, n ≤ j ∧ ∀ T : ℝ, (j:ℝ) ≤ T → ((n:ℝ)+3)^2 ≤ g T := by
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hg.eventually (eventually_ge_atTop (((n:ℝ)+3)^2)))
    obtain ⟨j,hj⟩ := exists_nat_ge T
    exact ⟨n+j,Nat.le_add_right _ _,fun t ht => hT t
      (hj.trans ((show (j:ℝ) ≤ ↑(n+j:ℕ) from by exact_mod_cast Nat.le_add_left _ _).trans ht))⟩
  choose L hl ht using hh
  let J (n : ℕ) := if Even n then 0 else L n
  refine ⟨B.C,sequence B J,independent B J,fun x => ⟨?_,?_⟩⟩
  · intro n hn
    have hu := B.upper (J n) (state B J x n)
    change sequence B J x n + 1 ≤ B.C * (J n + 1) at hu
    simpa only [show J n = 0 from ite_eq_left hn,zero_add,mul_one] using hu
  · intro n hn
    have hu : J n ≤ sequence B J x n := B.lower _ _
    rw [show J n = L n from ite_eq_right hn] at hu
    exact ⟨(hl n).trans hu,fun T hT => ht n T ((show (L n:ℝ) ≤ sequence B J x n
      from by exact_mod_cast hu).trans hT)⟩

end ThreeBody.SitnikovSize.TrackThreshold

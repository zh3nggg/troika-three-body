import ThreeBody.SitnikovSize.TrackCostSchedule

/-!
Sharpness of the exponent in the outer-measure hypothesis.
An expanding auxiliary coordinate gives the cylinder estimate at one
with constant one, including history-dependent digit selection.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackThreshold
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking TrackCost
open scoped ENNReal

def extend (k : UnitI → ℕ → ℕ) (x : ℝ) : ℕ → ℕ :=
  if h : x ∈ Ico (0:ℝ) 1 then k ⟨x,h⟩ else fun _ => 0

def UnitCost (k : UnitI → ℕ → ℕ) :=
  Pays volume (Ico (0:ℝ) 1) (extend k) 1 1

variable {k : UnitI → ℕ → ℕ} {f : UnitI → ℕ → UnitI}

lemma expanding (h₀ : ∀ x, f x 0 = x)
    (h₁ : ∀ x y n, (∀ j ≤ n, k x j = k y j) →
      ((k x n:ℝ)+1)*gap (f x n) (f y n) ≤ gap (f x (n+1)) (f y (n+1))) :
    UnitCost k := by
  have hh (x y : UnitI) (n : ℕ) (he : ∀ j < n, k x j = k y j) :
      Real.exp (load (digits (k x) n))*gap x y ≤ gap (f x n) (f y n) := by
    induction n with
    | zero => simp [h₀,load]
    | succ n ih =>
      have h := ih (fun j hj => he j (Nat.lt_succ_of_lt hj))
      have ht := h₁ x y n (fun j hj => he j (Nat.lt_succ_of_le hj))
      rw [load_next,Real.exp_add,Real.exp_log (by positivity)]
      linarith only [ht,mul_le_mul_of_nonneg_left h (show 0 ≤ (k x n:ℝ)+1 by positivity)]
  intro n u
  simp only [one_mul,charge,neg_one_mul,zero_mul,sub_zero]
  apply le_trans (Real.volume_le_diam _)
  apply Metric.ediam_le_of_forall_dist_le
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
  have h₁ : digits (k ⟨x,hx⟩) n = u := by simpa only [extend,dite_eq_left hx] using hx'
  have h₂ : digits (k ⟨y,hy⟩) n = u := by simpa only [extend,dite_eq_left hy] using hy'
  have hu := (hh ⟨x,hx⟩ ⟨y,hy⟩ n (fun j hj =>
    congrFun (h₁.trans h₂.symm) ⟨j,hj⟩)).trans (gap_le _ _)
  rw [h₁] at hu
  rw [Real.dist_eq,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hu

lemma weight_lower {A : ℝ} (hA : 1 ≤ A) (i : ℕ) :
    (i:ℝ)+1 ≤ 2*weight A i := by
  rw [weight_eq hA]
  have hh := le_mul_of_one_le_left (show 0 ≤ (i:ℝ)+1 by positivity)
    (one_le_rpow hA exponent_pos.le)
  linarith only [hh,Nat.cast_nonneg (α := ℝ) i]

lemma feedback {A : ℝ} (hA : 1 ≤ A) (B : Family A) (F : Target) (R : ℝ) :
    UnitCost (word B F R) := by
  apply expanding (f := fun x n => (run B F R x n).2) (fun _ => rfl)
  intro x y n he
  have hh (m : ℕ) (hm : m ≤ n) : (run B F R x m).1 = (run B F R y m).1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      exact (common B F R x y m (ih (by omega)) (he m (by omega))).1
  exact (mul_le_mul_of_nonneg_right (weight_lower hA _) (gap_nonneg _ _)).trans
    (common B F R x y n (hh n le_rfl) (he n le_rfl)).2

end ThreeBody.SitnikovSize.TrackThreshold

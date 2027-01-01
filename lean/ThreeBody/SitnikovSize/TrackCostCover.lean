import ThreeBody.SitnikovSize.TrackCostSum
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
For any cost exponent above one, a parameter family paying the cylinder
cost has bounded logarithmic digit averages almost everywhere.
No measurability of the digit selection is assumed.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackCost
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

def digits (i : ℕ → ℕ) (n : ℕ) : Fin n → ℕ := fun j => i j

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    {i : X → ℕ → ℕ} {p : ℝ} {C : ℝ≥0∞}

/-- Cylinder mass bound, stated with outer measure. -/
def Pays (μ : Measure X) (A : Set X) (i : X → ℕ → ℕ) (p : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ n : ℕ, ∀ u : Fin n → ℕ, μ {x | x ∈ A ∧ digits (i x) n = u} ≤ C * charge p 0 u

theorem Pays.bounded (h : Pays μ A i p C) (hp : 1 < p) (hC : C ≠ ∞) :
    ∃ L > 0, ∀ᵐ x ∂μ, x ∈ A → ∀ᶠ n in atTop, load (digits (i x) n) < L*n := by
  obtain ⟨L,hL,q,r,ht,hh⟩ := pressure hp
  let V (n : ℕ) := {x | x ∈ A ∧ L*n ≤ load (digits (i x) n)}
  have hb (n : ℕ) : μ (V n) ≤ C * (1/2:ℝ≥0∞)^n := by
    let B (u : Fin n → ℕ) := {x | x ∈ V n ∧ digits (i x) n = u}
    have hcov : V n ⊆ ⋃ u, B u := fun x hx => mem_iUnion.mpr ⟨_,hx,rfl⟩
    have hu (u : Fin n → ℕ) : μ (B u) ≤ C*charge q r u := by
      rcases (B u).eq_empty_or_nonempty with h0|⟨x,hx,hxu⟩
      · simp [h0]
      have hsub : B u ⊆ {y | y ∈ A ∧ digits (i y) n = u} :=
        fun _ hy => ⟨hy.1.1,hy.2⟩
      have ha : L*n ≤ load u := hxu ▸ hx.2
      refine (measure_mono hsub).trans ((h n u).trans ?_)
      gcongr
      exact hh n u ha
    apply (measure_mono hcov).trans
    apply (measure_iUnion_le B).trans
    apply (tsum_le_tsum hu).trans
    rw [ENNReal.tsum_mul_left,partition]
    gcongr
  have hf : (∑' n : ℕ, μ (V n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left,one_div,ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top hC (by simp)
  refine ⟨L,hL,?_⟩
  filter_upwards [ae_eventually_notMem hf] with x hx
  intro ha
  filter_upwards [hx] with n hn
  exact lt_of_not_ge (fun hh => hn ⟨ha,hh⟩)

end ThreeBody.SitnikovSize.TrackCost

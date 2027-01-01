import ThreeBody.SitnikovSize.RareFlightUpper
import ThreeBody.SitnikovSize.RareFlightPhysical
import ThreeBody.SitnikovSize.RareDigitContinuous
import ThreeBody.SitnikovSize.RareDigitLimit

/-!
Physical frequency spectra. Positive lower occupation at a single
end changes the exponential scale of the Hausdorff dimension excess.
The same second scale holds under the stronger demand of an
O(log log T) preferred-end deficit for every pair of cutoffs.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking
open scoped ENNReal

def level (S : System) (d l : ℝ) :=
  {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧ frequency S d x ≤ ENNReal.ofReal l}

variable {S : System} {d l : ℝ} {U A : Set (ℝ × ℝ)}

theorem free_bounds (g : S.Gates) (h : S.Symmetric) (hl : 0 < l) (hl' : l < 1/192)
    (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1 + 3/20 * Real.exp (-(1/l))) ≤ dimH (U ∩ level S d l) ∧
    dimH (U ∩ level S d l) ≤ ENNReal.ofReal (1 + 384 * Real.exp (-(1/l))) := by
  rw [level,← sparsePlane_eq S d hl.le]
  exact ⟨RareDigit.free_continuous g h hl d hu hn,
    (dimH_mono inter_subset_right).trans (free_upper h hl hl' d)⟩

theorem end_bounds (g : S.Gates) (h : S.Symmetric) (hl : 0 < l) (hl' : l < 1/192)
    (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty)
    (h₁ : {x | preferred S d x} ⊆ A) (h₂ : A ⊆ {x | visits S d x}) :
    ENNReal.ofReal (1 + 3/20 * Real.exp (-(2/l))) ≤ dimH (U ∩ (level S d l ∩ A)) ∧
    dimH (U ∩ (level S d l ∩ A)) ≤ ENNReal.ofReal (1 + 384 * Real.exp (-(2/l))) := by
  rw [level,← sparsePlane_eq S d hl.le]
  exact ⟨(RareDigit.preferred_continuous g h hl d hu hn).trans
    (dimH_mono (inter_subset_inter (Subset.refl _) (inter_subset_inter (Subset.refl _) h₁))),
    (dimH_mono (inter_subset_right.trans (inter_subset_inter (Subset.refl _) h₂))).trans
      (visits_upper h hl hl' d)⟩

theorem free_limit (g : S.Gates) (h : S.Symmetric) (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    Tendsto (fun l : ℝ => l*Real.log ((dimH (U ∩ level S d l)).toReal - 1))
      (𝓝[>] 0) (𝓝 (-1)) := by
  have hh : ∀ᶠ l : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (1 + 3/20 * Real.exp (-(1/l))) ≤ dimH (U ∩ level S d l) ∧
      dimH (U ∩ level S d l) ≤ ENNReal.ofReal (1 + 384 * Real.exp (-(1/l))) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/192))] with l hl hl'
    exact free_bounds g h hl hl' d hu hn
  exact RareDigit.log_limit (F := fun l => dimH (U ∩ level S d l))
    (a := 1) (c := 3/20) (C := 384) (by norm_num) (by norm_num)
    (hh.mono fun _ he => he.1) (hh.mono fun _ he => he.2)

theorem end_limit (g : S.Gates) (h : S.Symmetric) (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty)
    (h₁ : {x | preferred S d x} ⊆ A) (h₂ : A ⊆ {x | visits S d x}) :
    Tendsto (fun l : ℝ => l*Real.log ((dimH (U ∩ (level S d l ∩ A))).toReal - 1))
      (𝓝[>] 0) (𝓝 (-2)) := by
  have hh : ∀ᶠ l : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (1 + 3/20 * Real.exp (-(2/l))) ≤ dimH (U ∩ (level S d l ∩ A)) ∧
      dimH (U ∩ (level S d l ∩ A)) ≤ ENNReal.ofReal (1 + 384 * Real.exp (-(2/l))) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/192))] with l hl hl'
    exact end_bounds g h hl hl' d hu hn h₁ h₂
  exact RareDigit.log_limit (F := fun l => dimH (U ∩ (level S d l ∩ A)))
    (a := 2) (c := 3/20) (C := 384) (by norm_num) (by norm_num)
    (hh.mono fun _ he => he.1) (hh.mono fun _ he => he.2)

end ThreeBody.SitnikovSize.RareFlight

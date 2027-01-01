import ThreeBody.SitnikovSize.KernelEscape

/-!
Select a common row calendar. Between two successive cutoffs almost
all the mass lies on coordinates first seen in two neighboring groups.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

structure Stages (w : ℕ → Row) (start : ℕ → ℕ) where
  cut : ℕ → ℕ
  growing : StrictMono cut
  late : ∀ j i, i ≤ j → start i ≤ cut (j+1)
  past : ∀ j n, cut (j+1) ≤ n → ∑ k ∈ seen w (cut j), (w n).w k ≤ 1/(j+2:ℝ)

variable {w : ℕ → Row} {start : ℕ → ℕ}

lemma escape.stages (hw : escape w) (start : ℕ → ℕ) : Nonempty (Stages w start) := by
  choose L hL using fun (j m : ℕ) => eventually_atTop.mp
    (hw (seen w m) (1/(j+2:ℝ)) (by positivity))
  let step (j m : ℕ) := max (m+1) (max (L j m) ((Finset.range (j+1)).sup start))
  let cut : ℕ → ℕ := Nat.rec 0 step
  have he (j) : cut (j+1) = step j (cut j) := rfl
  refine ⟨cut,strictMono_nat_of_lt_succ (fun j => ?_),fun j i hi => ?_,fun j n hn => ?_⟩
  · rw [he]
    exact Nat.lt_of_succ_le (le_max_left _ _)
  · rw [he]
    exact (Finset.le_sup (f := start) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · exact hL j _ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)

namespace Stages
variable (t : Stages w start)

open Classical in
def first (k : ℤ) := if h : ∃ j, k ∈ seen w (t.cut (j+1)) then Nat.find h else 0

lemma active {j n : ℕ} {k : ℤ} (hn : n < t.cut (j+2)) (hk : k ∈ (w n).J)
    (hu : k ∉ seen w (t.cut j)) : t.first k = j ∨ t.first k = j+1 := by
  classical
  have h : ∃ i, k ∈ seen w (t.cut (i+1)) :=
    ⟨j+1,Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr hn,hk⟩⟩
  rw [first,dite_eq_left h]
  have hi : Nat.find h ≤ j+1 := Nat.find_min' h
    (Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr hn,hk⟩)
  have hl : j ≤ Nat.find h := by
    by_contra! hlt
    exact hu (seen_mono w (t.growing.monotone hlt) (Nat.find_spec h))
  omega

end Stages

end ThreeBody.SitnikovSize.Twin.Kernel

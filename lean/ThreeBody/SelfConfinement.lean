import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Self-confinement of an adiabatic invariant

A general lemma about one motion, independent of celestial mechanics.  `I` is the quantity of
interest along the motion, `S` a corrected quantity, `D` the set of times at which the motion is in
the good region, and `N` a clock, for instance the number of revolutions of a slow subsystem.

* In the good region `S` is close to `I` (error `α`).
* `S` drifts slowly (rate `β` per unit of `N`), as long as the motion has stayed in the region.
* **The region is controlled by `I` itself:** whenever `|I - I 0| < δ`, the motion is in it.

Then `I` stays within `2 α + β N` of its initial value for as long as this is smaller than `δ`.
Nothing is assumed about the slow motion, which may be chaotic or unbounded.
-/

open Set

namespace ThreeBody

theorem self_confinement {I S N : ℝ → ℝ} {D : Set ℝ} {α β δ T : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hI : ContinuousOn I (Icc 0 T)) (hN : MonotoneOn N (Icc 0 T))
    (near : ∀ t ∈ Icc 0 T, t ∈ D → |S t - I t| ≤ α)
    (drift : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, s ∈ D) → |S t - S 0| ≤ β * (N t - N 0))
    (control : ∀ t ∈ Icc 0 T, |I t - I 0| < δ → t ∈ D)
    (small : 2 * α + β * (N T - N 0) < δ) :
    ∀ t ∈ Icc 0 T, t ∈ D ∧ |I t - I 0| ≤ 2 * α + β * (N t - N 0) := by
  -- while the motion is in the region, the estimate holds
  have est : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, s ∈ D) → |I t - I 0| ≤ 2 * α + β * (N t - N 0) := by
    intro t ht h
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    have a := abs_le.mp (near t ht (h t ⟨ht.1, le_rfl⟩))
    have b := abs_le.mp (near 0 h0 (h 0 ⟨le_rfl, ht.1⟩))
    have c := abs_le.mp (drift t ht h)
    rw [abs_le]; constructor <;> linarith
  have mono : ∀ t ∈ Icc 0 T, 2 * α + β * (N t - N 0) ≤ 2 * α + β * (N T - N 0) := by
    intro t ht
    have h1 := hN ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 (N 0)) hβ
    linarith
  -- so it never reaches the boundary `δ`
  have inside : ∀ t ∈ Icc 0 T, |I t - I 0| < δ := by
    intro t ht
    by_contra hcon
    have hcont : ContinuousOn (fun s => |I s - I 0|) (Icc 0 t) :=
      ((hI.mono (Icc_subset_Icc le_rfl ht.2)).sub continuousOn_const).abs
    -- the first time at which `δ` is reached
    set B := {s ∈ Icc 0 t | δ ≤ |I s - I 0|} with hB
    have hBc : IsClosed B := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBn : B.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, not_lt.mp hcon⟩
    have hBb : BddBelow B := ⟨0, fun s hs => hs.1.1⟩
    have hr := hBc.csInf_mem hBn hBb
    set r := sInf B
    have hrT : r ∈ Icc 0 T := ⟨hr.1.1, hr.1.2.trans ht.2⟩
    have before : ∀ s ∈ Ico 0 r, |I s - I 0| < δ := fun s hs => by
      by_contra h
      exact absurd (csInf_le hBb ⟨⟨hs.1, hs.2.le.trans hr.1.2⟩, not_lt.mp h⟩) (not_le.mpr hs.2)
    have hr0 : 0 < r := by
      refine hr.1.1.lt_of_ne fun h => ?_
      have := hr.2
      rw [← h, sub_self, abs_zero] at this
      exact absurd hδ (not_lt.mpr this)
    -- before that time the estimate holds, hence also at that time
    have hC : IsClosed {s ∈ Icc 0 t | |I s - I 0| ≤ 2 * α + β * (N T - N 0)} :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ico 0 r ⊆ {s ∈ Icc 0 t | |I s - I 0| ≤ 2 * α + β * (N T - N 0)} := fun s hs => by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hrT.2⟩
      refine ⟨⟨hs.1, hs.2.le.trans hr.1.2⟩, (est s hsT fun u hu => ?_).trans (mono s hsT)⟩
      exact control u ⟨hu.1, hu.2.trans hsT.2⟩ (before u ⟨hu.1, hu.2.trans_lt hs.2⟩)
    have hmem : r ∈ closure (Ico 0 r) := by rw [closure_Ico hr0.ne]; exact ⟨hr0.le, le_rfl⟩
    have h1 := (closure_minimal hsub hC hmem).2
    linarith [hr.2]
  intro t ht
  have h : ∀ s ∈ Icc 0 t, s ∈ D := fun s hs =>
    control s ⟨hs.1, hs.2.trans ht.2⟩ (inside s ⟨hs.1, hs.2.trans ht.2⟩)
  exact ⟨h t ⟨ht.1, le_rfl⟩, est t ht h⟩

end ThreeBody

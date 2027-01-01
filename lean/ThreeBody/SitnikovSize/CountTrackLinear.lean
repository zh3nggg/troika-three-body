import ThreeBody.SitnikovSize.CountTrackDimension
import ThreeBody.SitnikovSize.RareFlightSpectrum

/-!
Prescribing the actual limit, including all real cutoffs. The dimension
excess at an exact positive level has the same exponential order as at
the corresponding sublevel.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight
open scoped ENNReal

variable {S : System} {d a c l : ℝ} {F : Request} {u : Bool}
    {N : ℝ → ℕ} {U A : Set (ℝ × ℝ)} {x : ℝ × ℝ}

def linear (hl : 0 < l) : Request where
  val t := l*t
  low := l
  high := l
  pos := hl
  slope := by intro s t _; rw [mul_sub]; exact ⟨le_rfl,le_rfl⟩

def exactLevel (S : System) (d l : ℝ) :=
  {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧
    Tendsto (fun T => (count S d x T:ℝ)/clock T) atTop (𝓝 l)}

theorem Upper.close (h : Upper F N c a) :
    Tendsto (fun T => (N T:ℝ)/clock T-F (clock T)/clock T) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [h (a+1) (by linarith),clock_large.eventually (eventually_gt_atTop 0),
    clock_large.eventually (eventually_gt_atTop ((a+1+|c|)/ε))] with T ht hT hh
  rw [Real.dist_eq,sub_zero,← sub_div,abs_div,abs_of_pos hT,div_lt_iff₀ hT]
  unfold error at ht
  have he := abs_add_le ((N T:ℝ)-c-F (clock T)) c
  rw [show (N T:ℝ)-c-F (clock T)+c = (N T:ℝ)-F (clock T) by ring] at he
  linarith only [he,ht,(div_lt_iff₀ hε).mp hh]

lemma Upper.limit (hl : 0 < l) (h : Upper (linear hl) N c a) :
    Tendsto (fun T => (N T:ℝ)/clock T) atTop (𝓝 l) := by
  have hh := h.close.add_const l
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [clock_large.eventually (eventually_gt_atTop 0)] with T ht
  change _ - l*clock T/clock T + l = _
  rw [mul_div_cancel_right₀ _ ht.ne',sub_add_cancel]

lemma exact_sublevel (hl : 0 ≤ l) :
    exactLevel S d l ⊆ level S d l := by
  rintro x ⟨hx,hh⟩
  refine ⟨hx,(frequency_le_iff hl).mpr ?_⟩
  intro u hu
  refine Eventually.frequently ?_
  filter_upwards [hh.eventually (gt_mem_nhds hu),
    clock_large.eventually (eventually_gt_atTop 0)] with T ht hT
  exact ((div_lt_iff₀ hT).mp ht).le

lemma family_exact (hl : 0 < l) (hx : x ∈ family S (linear hl) u d) :
    x ∈ exactLevel S d l ∧ (u = true → preferred S d x) := by
  obtain ⟨ho,⟨c,hc⟩,hh⟩ := hx
  exact ⟨⟨ho,hc.1.limit hl⟩,hh⟩

theorem exact_lower (g : S.Gates) (h : S.Symmetric) (hl : 0 < l) (u : Bool) (d : ℝ)
    (hu : IsOpen U) (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1 + 3/5 * Real.exp (-(RareDigit.stride u/l))) ≤
      dimH (U ∩ (exactLevel S d l ∩ {x | u = true → preferred S d x})) :=
  (on_plane g h (linear hl) u d hu hn).trans
    (dimH_mono (inter_subset_inter (Subset.refl _) (fun _ hx => family_exact hl hx)))

theorem exact_limit (g : S.Gates) (h : S.Symmetric) (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    Tendsto (fun l : ℝ => l*Real.log ((dimH (U ∩ exactLevel S d l)).toReal - 1))
      (𝓝[>] 0) (𝓝 (-1)) := by
  apply RareDigit.log_limit (F := fun l => dimH (U ∩ exactLevel S d l)) (a := 1)
    (c := 3/5) (C := 384) (by norm_num) (by norm_num)
  · filter_upwards [self_mem_nhdsWithin] with l hl
    simpa [RareDigit.stride] using exact_lower g h hl false d hu hn
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/192))] with l hl hl'
    exact (dimH_mono (inter_subset_inter (Subset.refl _) (exact_sublevel (le_of_lt hl)))).trans
      (free_bounds g h hl hl' d hu hn).2

theorem exact_end_limit (g : S.Gates) (h : S.Symmetric) (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty)
    (h₁ : {x | preferred S d x} ⊆ A) (h₂ : A ⊆ {x | visits S d x}) :
    Tendsto (fun l : ℝ => l*Real.log ((dimH (U ∩ (exactLevel S d l ∩ A))).toReal - 1))
      (𝓝[>] 0) (𝓝 (-2)) := by
  apply RareDigit.log_limit (F := fun l => dimH (U ∩ (exactLevel S d l ∩ A))) (a := 2)
    (c := 3/5) (C := 384) (by norm_num) (by norm_num)
  · filter_upwards [self_mem_nhdsWithin] with l hl
    refine le_trans (exact_lower g h hl true d hu hn) (dimH_mono ?_)
    exact inter_subset_inter (Subset.refl _) (inter_subset_inter (Subset.refl _)
      (fun x hx => h₁ (hx rfl)))
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/192))] with l hl hl'
    refine le_trans (dimH_mono ?_) (end_bounds g h hl hl' d hu hn h₁ h₂).2
    exact inter_subset_inter (Subset.refl _)
      (inter_subset_inter (exact_sublevel (le_of_lt hl)) (Subset.refl _))

end ThreeBody.SitnikovSize.CountTrack

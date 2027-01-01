import ThreeBody.SitnikovSize.CountTrackAbsolute
import ThreeBody.SitnikovSize.CountTrackJoint
import ThreeBody.SitnikovSize.CountTrackFrontier

/-!
Physical counting from the exact observation date. We include sharp
linear tracking levels in addition to the unrestricted frequency
levels and the two independent nonlinear targets.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight
open scoped ENNReal

def sharpLevel (S : System) (d l : ℝ) (u : Bool) :=
  {x | ∃ hl : 0 < l, x ∈ anchoredPlane S (linear hl) u d}

variable {S : System} {d l : ℝ} {U : Set (ℝ × ℝ)}

lemma sharp_subset (u : Bool) : sharpLevel S d l u ⊆
    exactLevel S d l ∩ {x | u = true → preferred S d x} := by
  rintro x ⟨hl,ho,hh,hp⟩
  exact ⟨⟨ho,hh.1.limit hl⟩,hp⟩

theorem sharp_bounds (g : S.Gates) (h : S.Symmetric) (hl : 0 < l) (hl' : l < 1/192)
    (u : Bool) (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1 + 3/5 * Real.exp (-(RareDigit.stride u/l))) ≤
      dimH (U ∩ sharpLevel S d l u) ∧
    dimH (U ∩ sharpLevel S d l u) ≤
      ENNReal.ofReal (1 + 384 * Real.exp (-(RareDigit.stride u/l))) := by
  refine ⟨(fixed_plane g h (linear hl) u d hu hn).trans
    (dimH_mono (inter_subset_inter (Subset.refl _) (fun x hx => ⟨hl,hx⟩))),?_⟩
  cases u with
  | false =>
    refine (dimH_mono ?_).trans (free_bounds g h hl hl' d hu hn).2
    exact inter_subset_inter (Subset.refl _) ((sharp_subset false).trans
      (inter_subset_left.trans (exact_sublevel hl.le)))
  | true =>
    refine (dimH_mono ?_).trans (end_bounds g h hl hl' d hu hn (Subset.refl _)
      (fun _ hx => preferred_visits hx)).2
    exact inter_subset_inter (Subset.refl _) ((sharp_subset true).trans
      (inter_subset_inter (exact_sublevel hl.le) (fun _ hx => hx rfl)))

theorem sharp_limit (g : S.Gates) (h : S.Symmetric) (u : Bool) (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    Tendsto (fun l : ℝ => l*Real.log ((dimH (U ∩ sharpLevel S d l u)).toReal - 1))
      (𝓝[>] 0) (𝓝 (-RareDigit.stride u)) := by
  have hh : ∀ᶠ l : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (1 + 3/5 * Real.exp (-(RareDigit.stride u/l))) ≤
        dimH (U ∩ sharpLevel S d l u) ∧
      dimH (U ∩ sharpLevel S d l u) ≤
        ENNReal.ofReal (1 + 384 * Real.exp (-(RareDigit.stride u/l))) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/192))] with l hl hl'
    exact sharp_bounds g h hl hl' u d hu hn
  exact RareDigit.log_limit (F := fun l => dimH (U ∩ sharpLevel S d l u))
    (a := RareDigit.stride u) (c := 3/5) (C := 384) (by norm_num) (by norm_num)
    (hh.mono fun _ he => he.1) (hh.mono fun _ he => he.2)

structure Laws (S : System) : Prop where
  plane : ∀ (F : Request) (u : Bool) (d : ℝ) (U : Set (ℝ × ℝ)), IsOpen U →
    (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty →
    ENNReal.ofReal (1+margin F u) ≤ dimH (U ∩ anchoredPlane S F u d)
  speeds : ∀ (F : Request) (u : Bool) (a ε : ℝ), 0 < ε →
    ENNReal.ofReal (margin F u) ≤ dimH
      (anchoredLine S F u a ∩ Ioo (S.speed a-ε) (S.speed a))
  joint : ∀ (d : ℝ) (F G : Request) (u v : Bool) (a b : ℝ),
    (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
    ENNReal.ofReal (margin F u + margin G v) ≤ dimH (pairedPlane S d a b F G u v)
  spectrum : ∀ (u : Bool) (d : ℝ) (U : Set (ℝ × ℝ)), IsOpen U →
    (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty →
    Tendsto (fun l : ℝ => l*Real.log ((dimH (U ∩ sharpLevel S d l u)).toReal - 1))
      (𝓝[>] 0) (𝓝 (-RareDigit.stride u))

theorem laws (g : S.Gates) (h : S.Symmetric) : Laws S where
  plane F u d _ := fixed_plane g h F u d
  speeds F u a _ := fixed_line g h F u a
  joint d F G u v _ _ := independent g h d F G u v
  spectrum u d _ := sharp_limit g h u d

theorem tilted_count (h : S.Symmetric) (ht : S.Tilted) (hM : S.M ≤ 7) : Laws S := by
  obtain ⟨φ,hφ,hv⟩ := h.speed_lt ht hM
  obtain ⟨g,_,_⟩ := gates_of_speed_lt hφ hv
  exact laws g h

theorem kepler_count {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) : Laws K.system := by
  obtain ⟨g,_,_⟩ := K.exists_gates
  exact laws g K.symmetric

end ThreeBody.SitnikovSize.CountTrack

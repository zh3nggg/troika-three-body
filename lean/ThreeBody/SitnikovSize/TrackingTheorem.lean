import ThreeBody.SitnikovSize.TrackingTarget

/-!
Square-root approximation of arbitrary admissible time records.
Every schedule is fixed before the corresponding initial state is chosen.
The balanced schedule obstructs any uniform improvement in the error order.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour
open scoped ENNReal

def TrackingBounds (S : System) : Prop :=
  ∀ F : Target,
  (∀ a ε : ℝ, 0 < ε →
    ENNReal.ofReal (3/5) ≤ dimH (speeds S a F ∩ Ioo (S.speed a-ε) (S.speed a))) ∧
  (∀ d : ℝ, ∀ U : Set (ℝ × ℝ), IsOpen U →
    (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty →
    ENNReal.ofReal (8/5) ≤ dimH (U ∩ forwardSet S d F)) ∧
  (∀ d : ℝ, ∀ G : Target, ENNReal.ofReal (6/5) ≤ dimH (both S d F G))

variable {S : System} {H V : ℝ}

theorem tracking_bounds (g : S.Gates) (h : S.Symmetric) : TrackingBounds S :=
  fun F => ⟨fun a _ hε => speed_bound g h F a hε,
    fun d _ hu hn => local_bound g h F d hu hn,fun d G => both_bound g h F G d⟩

theorem tilted_tracking (h : S.Symmetric) (ht : S.Tilted) (hM : S.M ≤ 7) :
    TrackingBounds S := by
  obtain ⟨φ,hφ,hv⟩ := h.speed_lt ht hM
  obtain ⟨g,_,_⟩ := gates_of_speed_lt hφ hv
  exact tracking_bounds g h

theorem kepler_tracking {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    TrackingBounds K.system := by
  obtain ⟨g,_,_⟩ := K.exists_gates
  exact tracking_bounds g K.symmetric

/-- On every state tracking half time, the square-root order is attained
along a subsequence and is an eventual upper bound at arbitrary real times.
The lower constant works on the whole state plane. -/
theorem sharp_half (S : System) (hH : 0 < H) (hV : 0 < V) :
    ∃ c > 0, ∀ (d : ℝ) (x : ℝ × ℝ) (dir : ℝ), |dir| = 1 →
      let E := region S d x dir 1 H V
      let G := region S d x dir (-1) H V
      (∃ᶠ n : ℕ in atTop, c*n ≤ halfError E G ((n:ℝ)^2)) ∧
      (records S d x dir half → ∃ C ≥ 0, ∀ᶠ T in atTop, halfError E G T ≤ C * √T) := by
  obtain ⟨c,hc,h⟩ := physical_obstruction S hH hV
  exact ⟨c,hc,fun d x dir hd => ⟨h d x dir hd,fun hh => half_upper hh hH hV⟩⟩

end ThreeBody.SitnikovSize.Tracking

import ThreeBody.SitnikovSize.RareFlightBoth
import ThreeBody.SitnikovSize.RareFlightSpectrum

/-!
Physical frequency, the local double-logarithmic transition, and
two-sided occupation with independent choices of the preferred end.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking
open scoped ENNReal

structure LocalLaws (S : System) (d : ℝ) (U : Set (ℝ × ℝ)) : Prop where
  zero :
    let E := {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧ frequency S d x = 0}
    dimH (U ∩ E) = 1 ∧ FineTrack.NonSigmaFinite 1 (U ∩ E)
  prescribed : ∀ f : ℝ → ℝ, Tendsto f atTop atTop →
    dimH (U ∩ (slow S d f ∩ slow S d gauge)) = 1 ∧
    FineTrack.NonSigmaFinite 1 (U ∩ (slow S d f ∩ slow S d gauge))
  threshold : ENNReal.ofReal (8/5) ≤ dimH
    (U ∩ {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧ exactEnd S d x 1})
  unrestricted :
    Tendsto (fun l : ℝ => l*Real.log ((dimH (U ∩ level S d l)).toReal - 1))
      (𝓝[>] 0) (𝓝 (-1))
  restricted : ∀ A : Set (ℝ × ℝ), {x | preferred S d x} ⊆ A → A ⊆ {x | visits S d x} →
    Tendsto (fun l : ℝ => l*Real.log ((dimH (U ∩ (level S d l ∩ A))).toReal - 1))
      (𝓝[>] 0) (𝓝 (-2))

structure Laws (S : System) : Prop where
  cutoffs : ∀ d : ℝ, ∀ H > 0, ∀ V > 0, rarePlane S d H V = level S d 0
  local_laws : ∀ d : ℝ, ∀ U : Set (ℝ × ℝ), IsOpen U →
    (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty → LocalLaws S d U
  speeds : ∀ a ε : ℝ, 0 < ε → ENNReal.ofReal (3/5) ≤ dimH
    (RareDigit.Block.speeds S a ∩ Ioo (S.speed a-ε) (S.speed a))
  joint : ∀ d a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
    ENNReal.ofReal (6/5) ≤ dimH {x | x ∈ bothPlane S.c d ∧
      exactEnd S d x a ∧ exactEnd S (-d) (reflect x) b}

theorem laws {S : System} (g : S.Gates) (h : S.Symmetric) : Laws S where
  cutoffs d _ hH _ hV := (rare_eq S d hH hV).trans (sparsePlane_eq S d (le_refl 0))
  local_laws d _ hu hn :=
    ⟨zero_frequency g h d hu hn,fun _ hf => slow_local g h hf d hu hn,
      precise_local g h d hu hn,free_limit g h d hu hn,fun _ => end_limit g h d hu hn⟩
  speeds a _ hε := RareDigit.Block.speed_threshold g h a hε
  joint d _ _ := precise_both g h d

theorem tilted_rare {S : System} (h : S.Symmetric) (ht : S.Tilted) (hM : S.M ≤ 7) :
    Laws S := by
  obtain ⟨φ,hφ,hv⟩ := h.speed_lt ht hM
  obtain ⟨g,_,_⟩ := gates_of_speed_lt hφ hv
  exact laws g h

theorem kepler_rare {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) : Laws K.system := by
  obtain ⟨g,_,_⟩ := K.exists_gates
  exact laws g K.symmetric

end ThreeBody.SitnikovSize.RareFlight

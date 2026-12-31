import ThreeBody.SitnikovSize.NeighbourLocal

/-!
A common exponent, chosen before either probability and either date.
The explicit primary-law criterion is the tilted-speed test from ShiftGates.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real Set MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System
open scoped ENNReal

/-- Uniform lower bounds for the launch line, every local forward level set
in the fixed-date plane, and the global two-sided level sets in that plane. -/
def ProfileBounds (S : System) : Prop :=
  ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ α ∈ Icc (0:ℝ) 1,
    (∀ t ε : ℝ, 0 < ε →
      ENNReal.ofReal s ≤ dimH (profileSpeeds S t α ∩ Ioo (S.speed t-ε) (S.speed t))) ∧
    (∀ d : ℝ, ∀ U : Set (ℝ × ℝ), IsOpen U →
      (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty →
      ENNReal.ofReal (1+s) ≤ dimH (U ∩ oneProfile S d α)) ∧
    (∀ d : ℝ, ∀ β ∈ Icc (0:ℝ) 1,
      ENNReal.ofReal (2*s) ≤ dimH (twoProfiles S d α β))

variable {S : System}

theorem profile_bounds (g : S.Gates) (h : S.Symmetric) : ProfileBounds S := by
  obtain ⟨a,ha,h₁⟩ := profile_dimension g h
  obtain ⟨b,hb,h₂⟩ := local_profile_dimension g h
  obtain ⟨c,hc,h₃⟩ := two_profiles_dimension g h
  let s := min a (min (b-1) (c/2))
  have hs : 3/5 < s := lt_min ha.1 (lt_min (by linarith only [hb.1]) (by linarith only [hc.1]))
  have hsa : s ≤ a := min_le_left _ _
  have hsb : s ≤ b-1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsc : s ≤ c/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s,⟨hs,hsa.trans_lt ha.2⟩,fun α hα => ⟨?_,?_,?_⟩⟩
  · intro t ε hε
    exact (ENNReal.ofReal_le_ofReal hsa).trans (h₁ α hα t ε hε)
  · intro d U ho hn
    exact (ENNReal.ofReal_le_ofReal (show 1+s ≤ b by linarith only [hsb])).trans
      (h₂ α hα d U ho hn)
  · intro d β hβ
    exact (ENNReal.ofReal_le_ofReal (show 2*s ≤ c by linarith only [hsc])).trans
      (h₃ d α hα β hβ)

/-- Even periodic squared distance of a primary from the barycentre, tilted on the half-period.
The bound by seven is only used to verify the existence of the gates. -/
theorem tilted_profiles (h : S.Symmetric) (ht : S.Tilted) (hM : S.M ≤ 7) :
    ProfileBounds S := by
  obtain ⟨φ,hφ,hv⟩ := h.speed_lt ht hM
  obtain ⟨g,_,_⟩ := gates_of_speed_lt hφ hv
  exact profile_bounds g h

theorem kepler_profiles {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ProfileBounds K.system := by
  obtain ⟨g,_,_⟩ := K.exists_gates
  exact profile_bounds g K.symmetric

end ThreeBody.SitnikovSize.Neighbour

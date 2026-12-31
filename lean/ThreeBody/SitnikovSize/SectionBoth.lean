import ThreeBody.SitnikovSize.Section
import ThreeBody.SitnikovSize.Both

/-!
Physical states on a fixed date. The forward and backward conditions use the same
solution with elapsed time counted from that date. No uniformity of the crossing
speed away from zero over the oscillatory set is assumed.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System
open scoped ENNReal
namespace ThreeBody.SitnikovSize

/-- States (height, velocity) on a fixed date, of motions unbounded but repeatedly
at the plane in both directions. -/
def bothPlane (c : ℝ → ℝ) (d : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ z v, Motion c d z v ∧ (z 0, v 0) = x ∧
    ((∀ R T, ∃ t, T ≤ t ∧ R < |z t|) ∧ ∀ T, ∃ t, T ≤ t ∧ z t = 0) ∧
    ((∀ R T, ∃ t, T ≤ t ∧ R < |z (-t)|) ∧ ∀ T, ∃ t, T ≤ t ∧ z (-t) = 0)}

variable {S : System} {d : ℝ} {p : Start} {x : ℝ × ℝ}

theorem mem_bothPlane_iff : x ∈ bothPlane S.c d ↔
    x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧
      (∀ R T, ∃ t, T ≤ t ∧ R < |(S.state d x (-t)).1|) ∧
        ∀ T, ∃ t, T ≤ t ∧ (S.state d x (-t)).1 = 0 := by
  rw [mem_Oscillatory_iff]
  exact exists_motion_iff (P := fun z =>
    ((∀ R T, ∃ t, T ≤ t ∧ R < |z t|) ∧ ∀ T, ∃ t, T ≤ t ∧ z t = 0) ∧
    ((∀ R T, ∃ t, T ≤ t ∧ R < |z (-t)|) ∧ ∀ T, ∃ t, T ≤ t ∧ z (-t) = 0))

/-- The change of time origin enters with the opposite sign in backward time. -/
theorem mem_bothPlane_of_trace (hx : x ∈ S.trace d {p}) :
    x ∈ bothPlane S.c d ↔ S.Oscillatory p ∧ PastOsc S p := by
  have hh := abs_state_of_trace hx
  rw [mem_bothPlane_iff, mem_Oscillatory_of_trace hx, mem_oscillatory_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨hl,hz⟩
    constructor
    · intro R T
      obtain ⟨s,hs,hr⟩ := hl R (T + (d-p.1.1))
      refine ⟨s - (d-p.1.1), by linarith, ?_⟩
      rw [show -(s-(d-p.1.1)) = d-p.1.1 + -s by ring, hh]
      exact hr
    · intro T
      obtain ⟨s,hs,h⟩ := hz (T + (d-p.1.1))
      refine ⟨s - (d-p.1.1), by linarith, abs_eq_zero.mp ?_⟩
      rw [show -(s-(d-p.1.1)) = d-p.1.1 + -s by ring, hh, h, abs_zero]
  · rintro ⟨hl,hz⟩
    constructor
    · intro R T
      obtain ⟨s,hs,hr⟩ := hl R (T - (d-p.1.1))
      refine ⟨s + (d-p.1.1), by linarith, ?_⟩
      rw [← hh, show d-p.1.1 + -(s+(d-p.1.1)) = -s by ring]
      exact hr
    · intro T
      obtain ⟨s,hs,h⟩ := hz (T - (d-p.1.1))
      refine ⟨s + (d-p.1.1), by linarith, abs_eq_zero.mp ?_⟩
      rw [← hh, show d-p.1.1 + -(s+(d-p.1.1)) = -s by ring, h, abs_zero]

theorem dimH_oscillatory_coordinates (S : System) (d : ℝ) :
    dimH (ThreeBody.Sitnikov.Oscillatory S.c d) = dimH S.oscillatorySet := by
  have he : S.oscillatorySet = Subtype.val '' S.oscillatory := by
    ext x
    constructor
    · rintro ⟨h,hp⟩
      exact ⟨⟨x,h⟩,mem_oscillatory_iff.mpr hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.2,mem_oscillatory_iff.mp hp⟩
  rw [he, start_val_isometry.dimH_image, dimH_oscillatory_plane]

theorem dimH_bothPlane (S : System) (d : ℝ) :
    dimH (bothPlane S.c d) = dimH (bothSet S univ) := by
  let A := {p : Start | S.Oscillatory p ∧ PastOsc S p}
  have he : bothPlane S.c d = S.trace d A := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp⟩ := exists_start_of_Oscillatory (mem_bothPlane_iff.mp hx).1
      have ha : p ∈ A := (mem_bothPlane_of_trace hp).mp hx
      exact trace_mono (singleton_subset_iff.mpr ha) hp
    · intro hx
      obtain ⟨p,hp,hx'⟩ := exists_of_trace hx
      exact (mem_bothPlane_of_trace hx').mpr hp
  have hi : bothSet S univ = Subtype.val '' A := by
    ext x
    constructor
    · rintro ⟨_,h,hp⟩
      exact ⟨⟨x,h⟩,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨mem_univ _,p.2,hp⟩
  rw [he,hi,dimH_trace,start_val_isometry.dimH_image]

theorem both_plane_dimension (g : S.Gates) (H : S.Symmetric) (d : ℝ) :
    ENNReal.ofReal (6 / 5) < dimH (bothPlane S.c d) := by
  rw [dimH_bothPlane]
  refine (both_dimension g H).trans_le (dimH_mono ?_)
  exact fun _ hx => ⟨mem_univ _,hx.2⟩

/-- At every physical date the two-way oscillatory set has dimension strictly
above 6/5, for every elliptic Kepler eccentricity in (0,1). -/
theorem kepler_both_plane {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) (d : ℝ) :
    ENNReal.ofReal (6 / 5) < dimH (bothPlane K.system.c d) := by
  obtain ⟨g,_,_⟩ := K.exists_gates
  exact both_plane_dimension g K.symmetric d

end ThreeBody.SitnikovSize

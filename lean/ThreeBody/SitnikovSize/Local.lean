import ThreeBody.SitnikovSize.Patch
import ThreeBody.SitnikovSize.SectionLand
import ThreeBody.SitnikovSize.SectionBoth

/-!
For a fixed system the strict improvement in the exponent is uniform over
the date, the vertical interval, and the open part of the oscillatory boundary.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open scoped ENNReal
namespace ThreeBody.SitnikovSize

variable {S : System} {U : Set Start} {p q : Start} {t s : ℝ}

/-- Speeds at an exact launch date with a genuinely oscillatory orbit. -/
def velocities (S : System) (t : ℝ) : Set ℝ :=
  {v | ∃ hv : 0 < v, S.Oscillatory (start t v hv)}

lemma Patch.area_bound (P : Patch S U t s) (hs : 0 < s) :
    ENNReal.ofReal (1+s) ≤ dimH (U ∩ S.oscillatory) := by
  refine dimension_square (by norm_num : (0:ℝ) < 1) hs
    (inv_pos.mpr P.length_pos) P.C_pos P.point P.inside ?_ P.decode
  intro i j
  rw [Real.rpow_one, le_inv_mul_iff₀ P.length_pos]
  have hh : dist (P.point i).1.1 (P.point j).1.1 ≤ dist (P.point i) (P.point j) := by
    change _ ≤ dist (P.point i).1 (P.point j).1
    rw [Prod.dist_eq]
    exact le_max_left _ _
  rw [P.date, P.date, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_pos P.length_pos] at hh
  exact hh

lemma Patch.slice_bound (P : Patch S U t s) (hs : 0 < s) {E : Set ℝ}
    (hu : ∀ q ∈ U, q.1.1 = t → q ∈ S.oscillatory → q.1.2 ∈ E) :
    ENNReal.ofReal s ≤ dimH E := by
  let z : UnitI := ⟨0,le_rfl,zero_lt_one⟩
  let f (i : UnitI) := P.point (z,i)
  have he (i : UnitI) : (f i).1.1 = t := by simp [f,P.date,z]
  refine dimension_interval hs P.C_pos (fun i => (f i).1.2)
    (fun i => hu _ (P.inside _).1 (he i) (P.inside _).2) ?_
  intro i j
  have hd : dist (f i) (f j) = dist (f i).1.2 (f j).1.2 := by
    change dist (f i).1 (f j).1 = _
    rw [Prod.dist_eq, he, he,dist_self,max_eq_right dist_nonneg]
  rw [← hd]
  exact P.decode (z,i) (z,j)

lemma speed_slice (hp : p ∈ parabolicAt S 0)
    (hu : ∀ V ∈ 𝓝 p, Nonempty (Patch S V p.1.1 s)) (hs : 0 < s)
    {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal s ≤ dimH
      (velocities S p.1.1 ∩ Ioo (p.1.2-ε) p.1.2) := by
  let V := {q : Start | p.1.2-ε < q.1.2}
  have hv : V ∈ 𝓝 p :=
    (by fun_prop : Continuous fun q : Start => q.1.2).continuousAt
      (lt_mem_nhds (show p.1.2-ε < p.1.2 by linarith))
  obtain ⟨P⟩ := hu V hv
  apply P.slice_bound hs
  intro q hq he ho
  have hr : Returns S.Z q := ho.1 0
  have hv' : q.1.2 < p.1.2 := by
    by_contra! h
    exact (mem_parabolicAt_zero.mp hp).1 (returns_of_slower he.symm h hr).1
  refine ⟨⟨q.2,?_⟩,hq,hv'⟩
  rw [show start p.1.1 q.1.2 q.2 = q from Subtype.ext (Prod.ext he.symm rfl)]
  exact mem_oscillatory_iff.mp ho

lemma orbit_at (S : System) (t : ℝ) : S.orbit t ∈ parabolicAt S 0 := by
  apply mem_parabolicAt_zero.mpr
  refine ⟨not_returns_orbit _,parabolic_not_hyperbolic ?_⟩
  rw [orbit_date]
  exact parabolic_orbit _

/-- Uniform exponent on every fixed date and arbitrarily near the critical
speed from below. No lower bound is assumed on the interval length. -/
theorem velocity_dimension (g : S.Gates) (H : S.Symmetric) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ t ε : ℝ, 0 < ε →
      ENNReal.ofReal s ≤ dimH (velocities S t ∩ Ioo (S.speed t-ε) (S.speed t)) := by
  obtain ⟨s,hs,h⟩ := patches g H
  refine ⟨s,hs,fun t ε hε => ?_⟩
  have hh := speed_slice (orbit_at S t) (h _ (orbit_at S t))
    (show 0 < s by linarith [hs.1]) hε
  rw [orbit_date] at hh
  exact hh

/-- Pull a full patch back through a guarded finite chain of landings. -/
lemma lift_patch (H : S.Symmetric)
    (h : ∀ q : Start, q ∈ parabolicAt S 0 → ∀ V ∈ 𝓝 q, Nonempty (Patch S V q.1.1 s))
    (hs : 0 < s) {n : ℕ} (hp : p ∈ parabolicAt S n) (hu : U ∈ 𝓝 p) :
    ENNReal.ofReal (1+s) ≤ dimH (U ∩ S.oscillatory) := by
  obtain ⟨hn,he⟩ := mem_parabolicAt_iff.mp hp
  have hv := H.image_iterate_mem_nhds hn (inter_mem hu ((isOpen_through S n).mem_nhds hn))
  obtain ⟨P⟩ := h _ he _ hv
  rw [← dimH_iterate_land S (U ∩ S.oscillatory) n]
  refine (P.area_bound hs).trans (dimH_mono ?_)
  rintro _ ⟨⟨q,⟨hq,hr⟩,rfl⟩,ho⟩
  exact ⟨q,⟨hq,oscillatory_of_tail hr ho⟩,rfl⟩

theorem section_local (g : S.Gates) (H : S.Symmetric)
    (hU : IsOpen U) (hne : (U ∩ closure S.oscillatory).Nonempty) :
    ENNReal.ofReal (8/5) < dimH (U ∩ S.oscillatory) := by
  obtain ⟨p,hp,hpc⟩ := hne
  obtain ⟨n,⟨q,hq,hn⟩,_⟩ := (all_late_counts g H hpc (hU.mem_nhds hp)).exists
  obtain ⟨s,hs,h⟩ := patches g H
  have h₀ : 0 < s := by linarith [hs.1]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 1+s)).mpr
    (by linarith [hs.1])) (lift_patch H h h₀ hn (hU.mem_nhds hq))

theorem physical_local (g : S.Gates) (H : S.Symmetric) (d : ℝ)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hne : (V ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (8/5) < dimH (V ∩ ThreeBody.Sitnikov.Oscillatory S.c d) := by
  apply plane_local S d _ hV hne
  rintro U hu ⟨q,hq,ho⟩
  exact section_local g H hu ⟨q,hq,subset_closure ho⟩

variable {e : ℝ} {E : ℝ → ℝ}

theorem kepler_slice (K : Kepler e E) (t ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (3/5) < dimH (velocities K.system t ∩
      Ioo (K.system.speed t-ε) (K.system.speed t)) := by
  obtain ⟨g,_⟩ := K.exists_gates
  obtain ⟨s,hs,h⟩ := velocity_dimension g K.symmetric
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
    (show 0 < s by linarith [hs.1])).mpr hs.1) (h t ε hε)

theorem kepler_local (K : Kepler e E) (d : ℝ) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hne : (V ∩ closure (ThreeBody.Sitnikov.Oscillatory K.system.c d)).Nonempty) :
    ENNReal.ofReal (8/5) < dimH (V ∩ ThreeBody.Sitnikov.Oscillatory K.system.c d) := by
  obtain ⟨g,_⟩ := K.exists_gates
  exact physical_local g K.symmetric d hV hne

end ThreeBody.SitnikovSize

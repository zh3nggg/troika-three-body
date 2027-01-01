import ThreeBody.SitnikovSize.RareDigitPreferred
import ThreeBody.SitnikovSize.TrackingDimension

/-!
Pass the alphabet estimates to speed fibres and to the plane at a fixed
absolute date. The landing and patch argument follows EdgeTrackDimension.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour Tracking RareFlight
open scoped ENNReal

def controlled (S : System) (l : ℝ) (u : Bool) : Set Start :=
  {p | Sparse S l p ∧ (u = true → ∀ d : ℝ, preferred S d (S.stateAt d p))}

def speeds (S : System) (a l : ℝ) (u : Bool) : Set ℝ :=
  {v | ∃ hv : 0 < v, S.Oscillatory (start a v hv) ∧ start a v hv ∈ controlled S l u}

variable {S : System} {R W : ℝ} {p : Start} {x : UnitI} {u : Bool} {b : ℕ}

lemma realized (w : Window S R W) (hb : 2 ≤ b) (F : Plan w.A b u)
    (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) (F.F.code x)) :
    p ∈ controlled S (ratio b u) u ∩ S.oscillatory := by
  refine ⟨⟨sparse w hb hp tr,?_⟩,oscillatory_of_tail (n := 1) ?_ ?_⟩
  · intro hu d
    subst u
    exact preferred_of_plan w hb hp tr d
  · intro j hj
    rw [show j = 0 by omega,Function.iterate_zero_apply]
    exact hp
  · rw [Function.iterate_one]
    exact mem_oscillatory_iff.mpr (tracks_oscillatory tr w.R_pos (F.F.unbounded _))

lemma entry_patch (g : S.Gates) (h : S.Symmetric) (hb : 2 ≤ b) (u : Bool)
    {U : Set Start} (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) :
    Nonempty (Patch S (U ∩ controlled S (ratio b u) u) p.1.1 (exponent b)) := by
  obtain ⟨z⟩ := setup g h
  obtain ⟨F⟩ := plan z.w.A_ge hb u
  have hs := exponent_pos hb
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus h
  obtain ⟨δ,hδ,M,hM,he⟩ := patch_entry g h z.gap hp hU T
  choose f hf hdate hr hl hu ht using fun i : UnitI × UnitI => he i.1 (F.F.code i.2)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  have hc := zero_lt_one.trans_le F.F.constant_ge
  refine ⟨⟨δ,hδ,F.F.constant*(L*cost M)^(exponent b),by positivity,f,hdate,?_,?_⟩⟩
  · intro i
    have hh := realized z.w hb F (hr i) (ht i)
    exact ⟨⟨hf i,hh.1⟩,hh.2⟩
  · intro i j
    have hi := z.w.inverse_holder hs F.F (ht i) (ht j)
    have hm := hmod _ _ (hr i) (hr j) (hl i) (hl j) M (hu i) (hu j)
    have hm' : truncated (S.land (f i)) (S.land (f j)) ≤
        dist (f i) (f j) * (L*cost M) :=
      hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)
    have hb' := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) hm' hs.le) hc.le
    rw [Real.mul_rpow dist_nonneg hB.le] at hb'
    exact hi.trans (hb'.trans_eq (by ring))

theorem speed_bound (g : S.Gates) (h : S.Symmetric) (hb : 2 ≤ b) (u : Bool)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (exponent b) ≤ dimH
      (speeds S a (ratio b u) u ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  let U := {q : Start | S.speed a-ε < q.1.2}
  have hu : U ∈ 𝓝 (S.orbit a) :=
    (by fun_prop : Continuous fun q : Start => q.1.2).continuousAt
      (lt_mem_nhds (show S.speed a-ε < S.speed a by linarith))
  obtain ⟨P⟩ := entry_patch g h hb u (orbit_at S a) hu
  rw [orbit_date] at P
  apply P.slice_bound (exponent_pos hb)
  intro q hq he ho
  have hr : Returns S.Z q := ho.1 0
  have hv : q.1.2 < S.speed a := by
    by_contra! h
    have he' : (S.orbit a).1.1 = q.1.1 := by rw [he,orbit_date]
    exact (mem_parabolicAt_zero.mp (orbit_at S a)).1 (returns_of_slower he' h hr).1
  refine ⟨⟨q.2,?_⟩,hq.1,hv⟩
  rw [show start a q.1.2 q.2 = q from Subtype.ext (Prod.ext he.symm rfl)]
  exact ⟨mem_oscillatory_iff.mp ho,hq.2⟩

theorem local_bound (g : S.Gates) (h : S.Symmetric) (hb : 2 ≤ b) (u : Bool) (d : ℝ)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1+exponent b) ≤ dimH (U ∩
      (sparsePlane S d (ratio b u) ∩ {x | u = true → preferred S d x})) := by
  obtain ⟨p,hp,hpv⟩ := physical_seed g h hu hn
  have he : S.stateAt d ⁻¹' U ∈ 𝓝 p := (hu.preimage (S.continuous_stateAt d)).mem_nhds hpv
  obtain ⟨P⟩ := entry_patch g h hb u hp he
  refine (P.area_bound (exponent_pos hb)).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
  rintro _ ⟨q,⟨⟨hq,hq'⟩,ho⟩,rfl⟩
  exact ⟨hq,⟨q,⟨ho,hq'.1⟩,rfl⟩,fun e => hq'.2 e d⟩

theorem free_lower (g : S.Gates) (h : S.Symmetric) (hb : 2 ≤ b) (d : ℝ)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1+exponent b) ≤ dimH (U ∩ sparsePlane S d (1/log b)) := by
  simpa [ratio,stride] using local_bound g h hb false d hu hn

theorem preferred_lower (g : S.Gates) (h : S.Symmetric) (hb : 2 ≤ b) (d : ℝ)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1+exponent b) ≤ dimH
      (U ∩ (sparsePlane S d (2/log b) ∩ {x | preferred S d x})) := by
  simpa [ratio,stride] using local_bound g h hb true d hu hn

end ThreeBody.SitnikovSize.RareDigit

import ThreeBody.SitnikovSize.CountTrackPad

/-!
Sharp absolute tracking on exact speed lines and in every open part
of the physical oscillatory closure. There is no integer correction
in either counting function.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour Tracking RareFlight
open scoped ENNReal

def calibrated (S : System) (F : Request) (u : Bool) (z : ℕ) :=
  {p : Start | ∀ d : ℝ, Offset S d p z → absolute S F u d (S.stateAt d p)}

def anchoredLine (S : System) (F : Request) (u : Bool) (a : ℝ) :=
  {v | ∃ hv : 0 < v, S.Oscillatory (start a v hv) ∧
    absolute S F u a (S.stateAt a (start a v hv))}

def anchoredPlane (S : System) (F : Request) (u : Bool) (d : ℝ) :=
  {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧ absolute S F u d x}

variable {S : System} {s : ℝ} {F : Request} {u : Bool} {p : Start}

lemma at_launch (hp : p ∈ S.oscillatory) : Offset S p.1.1 p 0 := by
  intro T n _ hl hu
  have hr : All S p := hp.1
  have hh := hr.count_from_launch _ hl hu
  rw [sub_self] at hh
  rw [Int.cast_zero,add_zero]
  exact_mod_cast hh

lemma absolute_entry (g : S.Gates) (h : S.Symmetric) (hs : 0 < s) (hu' : s < margin F u)
    (z : ℕ) {U : Set Start} (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) :
    Nonempty (Patch S (U ∩ calibrated S F u z) p.1.1 s) := by
  obtain ⟨v⟩ := setup g h
  obtain ⟨D⟩ := calibrate v.w.A_ge hs hu' z false
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus h
  obtain ⟨δ,hδ,M,hM,he⟩ := patch_entry g h v.gap hp hU T
  choose f hf hdate hr hl hu ht using fun i : UnitI × UnitI => he i.1 (D.code i.2)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  have hc := D.constant_pos
  refine ⟨⟨δ,hδ,D.constant*(L*cost M)^s,by positivity,f,hdate,?_,?_⟩⟩
  · intro i
    have hh := D.realize (hr i) (ht i)
    exact ⟨⟨hf i,hh.2⟩,hh.1⟩
  · intro i j
    have hi := D.inverse hs (ht i) (ht j)
    have hm := hmod _ _ (hr i) (hr j) (hl i) (hl j) M (hu i) (hu j)
    have hm' : truncated (S.land (f i)) (S.land (f j)) ≤
        dist (f i) (f j) * (L*cost M) :=
      hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)
    have hb' := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) hm' hs.le) hc.le
    rw [Real.mul_rpow dist_nonneg hB.le] at hb'
    exact hi.trans (hb'.trans_eq (by ring))

lemma absolute_slice (g : S.Gates) (h : S.Symmetric) (hs : 0 < s) (hu' : s < margin F u)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal s ≤ dimH (anchoredLine S F u a ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  let U := {q : Start | S.speed a-ε < q.1.2}
  have hu : U ∈ 𝓝 (S.orbit a) :=
    (by fun_prop : Continuous fun q : Start => q.1.2).continuousAt
      (lt_mem_nhds (show S.speed a-ε < S.speed a by linarith))
  obtain ⟨P⟩ := absolute_entry g h hs hu' 0 (orbit_at S a) hu
  rw [orbit_date] at P
  apply P.slice_bound hs
  intro q hq he ho
  have hr : Returns S.Z q := ho.1 0
  have hv : q.1.2 < S.speed a := by
    by_contra! h
    have he' : (S.orbit a).1.1 = q.1.1 := by rw [he,orbit_date]
    exact (mem_parabolicAt_zero.mp (orbit_at S a)).1 (returns_of_slower he' h hr).1
  refine ⟨⟨q.2,?_⟩,hq.1,hv⟩
  rw [show start a q.1.2 q.2 = q from Subtype.ext (Prod.ext he.symm rfl)]
  exact ⟨mem_oscillatory_iff.mp ho,hq.2 a (by rw [Nat.cast_zero,←he]; exact at_launch ho)⟩

lemma absolute_local (g : S.Gates) (h : S.Symmetric) (hs : 0 < s) (hu' : s < margin F u)
    (d : ℝ) {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1+s) ≤ dimH (U ∩ anchoredPlane S F u d) := by
  obtain ⟨z,_,p,hp,hpv,hz⟩ := late_seed g h hu hn 0
  have he : S.stateAt d ⁻¹' U ∈ 𝓝 p := (hu.preimage (S.continuous_stateAt d)).mem_nhds hpv
  have hw : {q | q ∈ S.oscillatory → Offset S d q z} ∈ 𝓝 p := hz
  obtain ⟨P⟩ := absolute_entry g h hs hu' z hp (inter_mem he hw)
  refine (P.area_bound hs).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
  rintro _ ⟨q,⟨⟨⟨hq,hzq⟩,hq'⟩,ho⟩,rfl⟩
  exact ⟨hq,osc_state ho d,hq' d (hzq ho)⟩

theorem fixed_line (g : S.Gates) (h : S.Symmetric) (F : Request) (u : Bool)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (margin F u) ≤ dimH (anchoredLine S F u a ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  rw [← zero_add (margin F u)]
  apply RareDigit.Block.at_limit le_rfl (margin_pos F u)
  intro t ht hb
  rw [zero_add]
  exact absolute_slice g h ht hb a hε

theorem fixed_plane (g : S.Gates) (h : S.Symmetric) (F : Request) (u : Bool)
    (d : ℝ) {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1+margin F u) ≤ dimH (U ∩ anchoredPlane S F u d) :=
  RareDigit.Block.at_limit zero_le_one (margin_pos F u)
    (fun _ ht hb => absolute_local g h ht hb d hu hn)

end ThreeBody.SitnikovSize.CountTrack

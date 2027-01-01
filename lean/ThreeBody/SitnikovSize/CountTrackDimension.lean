import ThreeBody.SitnikovSize.CountTrackPreferred
import ThreeBody.SitnikovSize.CountTrackObstacle

/-!
Sharp tracking on each speed fibre and near the entire oscillatory
closure in the physical plane.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour Tracking RareFlight
open scoped ENNReal

def selected (S : System) (F : Request) (u : Bool) :=
  {p : Start | ∀ d : ℝ, controls S F u d (S.stateAt d p)}

variable {S : System} {R W s : ℝ} {F : Request} {u : Bool} {p : Start} {x : UnitI}

lemma realized (w : Window S R W) {G : Grid F u w.A s} (P : Plan G)
    (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) (P.schedule.code x)) :
    p ∈ selected S F u ∩ S.oscillatory := by
  have ho : p ∈ S.oscillatory := by
    refine oscillatory_of_tail (n := 1) ?_ ?_
    · intro j hj
      rw [show j = 0 by omega,Function.iterate_zero_apply]
      exact hp
    · rw [Function.iterate_one]
      exact mem_oscillatory_iff.mpr (tracks_oscillatory tr w.R_pos (P.schedule.unbounded _))
  refine ⟨?_,ho⟩
  intro d
  obtain ⟨c,hc⟩ := (phase w P hp tr).at_date ho d
  cases u with
  | false => exact ⟨⟨c,hc,integer_obstruction F _ _⟩,by simp⟩
  | true =>
    have hv := preferred_end w P hp tr d
    exact ⟨⟨c,hc,paired_obstruction F (osc_state ho d) (preferred_visits hv) _⟩,fun _ => hv⟩

lemma entry (g : S.Gates) (h : S.Symmetric) (hs : 0 < s) (hu' : s < margin F u)
    {U : Set Start} (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) :
    Nonempty (Patch S (U ∩ selected S F u) p.1.1 s) := by
  obtain ⟨z⟩ := setup g h
  obtain ⟨G⟩ := grid z.w.A_ge hs hu'
  obtain ⟨P⟩ := plan G
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus h
  obtain ⟨δ,hδ,M,hM,he⟩ := patch_entry g h z.gap hp hU T
  choose f hf hdate hr hl hu ht using fun i : UnitI × UnitI => he i.1 (P.schedule.code i.2)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  have hc := zero_lt_one.trans_le P.schedule.constant_ge
  refine ⟨⟨δ,hδ,P.schedule.constant*(L*cost M)^s,by positivity,f,hdate,?_,?_⟩⟩
  · intro i
    have hh := realized z.w P (hr i) (ht i)
    exact ⟨⟨hf i,hh.1⟩,hh.2⟩
  · intro i j
    have hi := z.w.inverse_holder hs P.schedule (ht i) (ht j)
    have hm := hmod _ _ (hr i) (hr j) (hl i) (hl j) M (hu i) (hu j)
    have hm' : truncated (S.land (f i)) (S.land (f j)) ≤
        dist (f i) (f j) * (L*cost M) :=
      hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)
    have hb' := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) hm' hs.le) hc.le
    rw [Real.mul_rpow dist_nonneg hB.le] at hb'
    exact hi.trans (hb'.trans_eq (by ring))

lemma speed_bound (g : S.Gates) (h : S.Symmetric) (hs : 0 < s) (hu' : s < margin F u)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal s ≤ dimH (line S F u a ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  let U := {q : Start | S.speed a-ε < q.1.2}
  have hu : U ∈ 𝓝 (S.orbit a) :=
    (by fun_prop : Continuous fun q : Start => q.1.2).continuousAt
      (lt_mem_nhds (show S.speed a-ε < S.speed a by linarith))
  obtain ⟨P⟩ := entry g h hs hu' (orbit_at S a) hu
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
  exact ⟨mem_oscillatory_iff.mp ho,hq.2⟩

lemma local_bound (g : S.Gates) (h : S.Symmetric) (hs : 0 < s) (hu' : s < margin F u)
    (d : ℝ) {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1+s) ≤ dimH (U ∩ family S F u d) := by
  obtain ⟨p,hp,hpv⟩ := physical_seed g h hu hn
  have he : S.stateAt d ⁻¹' U ∈ 𝓝 p := (hu.preimage (S.continuous_stateAt d)).mem_nhds hpv
  obtain ⟨P⟩ := entry g h hs hu' hp he
  refine (P.area_bound hs).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
  rintro _ ⟨q,⟨⟨hq,hq'⟩,ho⟩,rfl⟩
  exact ⟨hq,osc_state ho d,hq' d⟩

theorem on_line (g : S.Gates) (h : S.Symmetric) (F : Request) (u : Bool)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (margin F u) ≤ dimH (line S F u a ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  rw [← zero_add (margin F u)]
  apply RareDigit.Block.at_limit le_rfl (margin_pos F u)
  intro t ht hb
  rw [zero_add]
  exact speed_bound g h ht hb a hε

theorem on_plane (g : S.Gates) (h : S.Symmetric) (F : Request) (u : Bool)
    (d : ℝ) {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1+margin F u) ≤ dimH (U ∩ family S F u d) :=
  RareDigit.Block.at_limit zero_le_one (margin_pos F u)
    (fun _ ht hb => local_bound g h ht hb d hu hn)

end ThreeBody.SitnikovSize.CountTrack

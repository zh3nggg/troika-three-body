import ThreeBody.SitnikovSize.FineTrackRectangle
import ThreeBody.SitnikovSize.FineTrackChart
import ThreeBody.SitnikovSize.TrackingDimension

/-! The cover obstruction on fixed-date launch slices and in open sets. -/
noncomputable section
namespace ThreeBody.SitnikovSize.FineTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour Tracking

structure FinePatch (S : System) (U : Set Start) (t s : ℝ) where
  length : ℝ
  length_pos : 0 < length
  point : UnitI × UnitI → Start
  date : ∀ i, (point i).1.1 = t+length*i.1.val
  inside : ∀ i, point i ∈ U ∩ S.oscillatory
  decode : Fine point Prod.snd s

variable {S : System} {U : Set Start} {p : Start} {t s : ℝ} {g : S.Gates}

lemma FinePatch.area_bound (P : FinePatch S U t s) (hs : 0 < s) :
    NonSigmaFinite (1+s) (U ∩ S.oscillatory) := by
  refine rectangle (by norm_num : (0:ℝ) < 1) hs
    (inv_pos.mpr P.length_pos) P.point P.inside ?_ P.decode
  intro i j
  rw [Real.rpow_one, le_inv_mul_iff₀ P.length_pos]
  have hh : dist (P.point i).1.1 (P.point j).1.1 ≤ dist (P.point i) (P.point j) := by
    change _ ≤ dist (P.point i).1 (P.point j).1
    rw [Prod.dist_eq]
    exact le_max_left _ _
  rw [P.date, P.date, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_pos P.length_pos] at hh
  exact hh

lemma FinePatch.slice_bound (P : FinePatch S U t s) (hs : 0 < s) {E : Set ℝ}
    (hu : ∀ q ∈ U, q.1.1 = t → q ∈ S.oscillatory → q.1.2 ∈ E) :
    NonSigmaFinite s E := by
  let z : UnitI := ⟨0,le_rfl,zero_lt_one⟩
  let f (i : UnitI) := P.point (z,i)
  have he (i : UnitI) : (f i).1.1 = t := by simp [f,P.date,z]
  refine interval hs (fun i => (f i).1.2)
    (fun i => hu _ (P.inside _).1 (he i) (P.inside _).2) ?_
  intro ε hε
  obtain ⟨r,hr,hh⟩ := P.decode _ hε
  refine ⟨r,hr,?_⟩
  intro i j hij
  have hd : dist (f i) (f j) = dist (f i).1.2 (f j).1.2 := by
    change dist (f i).1 (f j).1 = _
    rw [Prod.dist_eq, he, he,dist_self,max_eq_right dist_nonneg]
  rw [← hd] at hij ⊢
  exact hh (z,i) (z,j) hij

lemma fine_patch (h : S.Symmetric) (u : Setup g) (F : Target)
    {U : Set Start} (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) :
    Nonempty (FinePatch S (U ∩ controlled S F) p.1.1 exponent) := by
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus h
  obtain ⟨δ,hδ,M,hM,he⟩ := patch_entry g h u.gap hp hU T
  choose f hf hdate hr hl hu ht using fun i : UnitI × UnitI => he i.1 (word u.B F (2*π*u.K) i.2)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  refine ⟨⟨δ,hδ,f,hdate,?_,?_⟩⟩
  · intro i
    have hh := controlled_launch u.w u.B (hr i) (ht i)
    exact ⟨⟨hf i,hh.1⟩,hh.2⟩
  · refine fine_of_track u.w u.B F f Prod.snd (fun i => S.land (f i)) ht hB ?_
    intro i j
    rw [mul_comm]
    exact (hmod _ _ (hr i) (hr j) (hl i) (hl j) M (hu i) (hu j)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)

theorem speed_measure (g : S.Gates) (h : S.Symmetric) (F : Target) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    NonSigmaFinite (3/5) (speeds S a F ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  obtain ⟨u⟩ := setup g h
  let U := {q : Start | S.speed a-ε < q.1.2}
  have hu : U ∈ 𝓝 (S.orbit a) :=
    (by fun_prop : Continuous fun q : Start => q.1.2).continuousAt
      (lt_mem_nhds (show S.speed a-ε < S.speed a by linarith))
  obtain ⟨P⟩ := fine_patch h u F (orbit_at S a) hu
  rw [orbit_date] at P
  apply P.slice_bound exponent_pos
  intro q hq he ho
  have hr : Returns S.Z q := ho.1 0
  have hv : q.1.2 < S.speed a := by
    by_contra! h
    have he' : (S.orbit a).1.1 = q.1.1 := by rw [he,orbit_date]
    exact (mem_parabolicAt_zero.mp (orbit_at S a)).1 (returns_of_slower he' h hr).1
  refine ⟨⟨q.2,?_⟩,hq.1,hv⟩
  rw [show start a q.1.2 q.2 = q from Subtype.ext (Prod.ext he.symm rfl)]
  exact ⟨mem_oscillatory_iff.mp ho,hq.2⟩

theorem local_measure (g : S.Gates) (h : S.Symmetric) (F : Target) (d : ℝ)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    NonSigmaFinite (8/5) (U ∩ forwardSet S d F) := by
  obtain ⟨u⟩ := setup g h
  obtain ⟨p,hp,hpv⟩ := physical_seed g h hu hn
  have he : S.stateAt d ⁻¹' U ∈ 𝓝 p := (hu.preimage (S.continuous_stateAt d)).mem_nhds hpv
  obtain ⟨P⟩ := fine_patch h u F hp he
  rw [show (8/5:ℝ) = 1+exponent by norm_num [exponent]]
  refine ((P.area_bound exponent_pos).observe (S := S) (by linarith only [exponent_pos]) d).mono ?_
  rintro _ ⟨q,⟨⟨hq,hθq⟩,ho⟩,rfl⟩
  have hx : S.stateAt d q ∈ S.trace d {q} := Or.inl ⟨q,rfl,rfl⟩
  exact ⟨hq,(mem_Oscillatory_of_trace hx).mpr ho,forward_records hθq d⟩

end ThreeBody.SitnikovSize.FineTrack

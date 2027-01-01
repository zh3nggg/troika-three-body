import ThreeBody.SitnikovSize.LogTrackFlights
import ThreeBody.SitnikovSize.TrackingDimension

/-! Tracking a full cumulative record with logarithmically enlarged error,
at a uniform dimension exponent strictly above the critical one. -/
noncomputable section
namespace ThreeBody.SitnikovSize.LogTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour Tracking
open scoped ENNReal

def controlled (S : System) (F : Target) : Set Start :=
  {p | ∀ H > 0, ∀ V > 0, Follows (sector S p 1 H V) F ∧ Follows (sector S p (-1) H V) F.flip}

def speeds (S : System) (a : ℝ) (F : Target) : Set ℝ :=
  {v | ∃ hv : 0 < v, S.Oscillatory (start a v hv) ∧ start a v hv ∈ controlled S F}

def records (S : System) (d : ℝ) (x : ℝ × ℝ) (dir : ℝ) (F : Target) : Prop :=
  ∀ H > 0, ∀ V > 0,
    Follows (region S d x dir 1 H V) F ∧ Follows (region S d x dir (-1) H V) F.flip

def forwardSet (S : System) (d : ℝ) (F : Target) : Set (ℝ × ℝ) :=
  {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧ records S d x 1 F}

variable {S : System} {R W : ℝ} {p q : Start} {F : Target} {x y : UnitI} {g : S.Gates}

lemma forward_records (hp : p ∈ controlled S F) (d : ℝ) :
    records S d (S.stateAt d p) 1 F := by
  intro H hH V hV
  obtain ⟨hu,hl⟩ := hp H hH V hV
  exact ⟨translated (forward_region S d p 1 H V) hu,
    translated (forward_region S d p (-1) H V) hl⟩

variable {T : Target} {s : ℝ} {U : Set Start}

lemma guided_orbit (w : Window S R W) {P : ℕ → ℝ} {F : Plan P T R} {x : UnitI}
    (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) :
    p ∈ controlled S T ∩ S.oscillatory := by
  refine ⟨fun _ hH _ hV => guided_follows w hp tr hH hV,
    oscillatory_of_tail (n := 1) ?_ ?_⟩
  · intro j hj
    rw [show j = 0 by omega,Function.iterate_zero_apply]
    exact hp
  · rw [Function.iterate_one]
    exact mem_oscillatory_iff.mpr (tracks_oscillatory tr w.R_pos (F.F.unbounded _))

lemma log_patch (g : S.Gates) (H : S.Symmetric) {K : ℕ}
    (hK : g.threshold+(g.β-g.α) < 2*π*K)
    (w : Window S (2*π*K) (g.β-g.α)) (hs : 0 < s)
    (F : Plan (fun i => factor w.A i ^ s) T (2*π*K))
    (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) :
    Nonempty (Patch S (U ∩ controlled S T) p.1.1 s) := by
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus H
  obtain ⟨δ,hδ,M,hM,h⟩ := patch_entry g H hK hp hU T
  choose f hf hdate hr hl hu ht using fun i : UnitI × UnitI => h i.1 (F.F.code i.2)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  have hc := zero_lt_one.trans_le F.F.constant_ge
  refine ⟨⟨δ,hδ,F.F.constant*(L*cost M)^s,by positivity,f,hdate,?_,?_⟩⟩
  · intro i
    have hh := guided_orbit w (hr i) (ht i)
    exact ⟨⟨hf i,hh.1⟩,hh.2⟩
  · intro i j
    have hi := w.inverse_holder hs F.F (ht i) (ht j)
    have hm := hmod _ _ (hr i) (hr j) (hl i) (hl j) M (hu i) (hu j)
    have hm' : truncated (S.land (f i)) (S.land (f j)) ≤
        dist (f i) (f j) * (L*cost M) :=
      hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)
    have hb := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) hm' hs.le) hc.le
    rw [Real.mul_rpow dist_nonneg hB.le] at hb
    exact hi.trans (hb.trans_eq (by ring))

theorem speed_bound (h : S.Symmetric) (u : Setup g) (hs : 0 < s) {F : Target}
    (P : Plan (fun i => factor u.w.A i ^ s) F (2*π*u.K)) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal s ≤ dimH (speeds S a F ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  let U := {q : Start | S.speed a-ε < q.1.2}
  have hu : U ∈ 𝓝 (S.orbit a) :=
    (by fun_prop : Continuous fun q : Start => q.1.2).continuousAt
      (lt_mem_nhds (show S.speed a-ε < S.speed a by linarith))
  obtain ⟨P⟩ := log_patch g h u.gap u.w hs P (orbit_at S a) hu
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

theorem local_bound (h : S.Symmetric) (u : Setup g) (hs : 0 < s) {F : Target}
    (P : Plan (fun i => factor u.w.A i ^ s) F (2*π*u.K)) (d : ℝ)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1+s) ≤ dimH (U ∩ forwardSet S d F) := by
  obtain ⟨p,hp,hpv⟩ := physical_seed g h hu hn
  have he : S.stateAt d ⁻¹' U ∈ 𝓝 p := (hu.preimage (S.continuous_stateAt d)).mem_nhds hpv
  obtain ⟨P⟩ := log_patch g h u.gap u.w hs P hp he
  refine (P.area_bound hs).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
  rintro _ ⟨q,⟨⟨hq,hθq⟩,ho⟩,rfl⟩
  have hx : S.stateAt d q ∈ S.trace d {q} := Or.inl ⟨q,rfl,rfl⟩
  exact ⟨hq,(mem_Oscillatory_of_trace hx).mpr ho,forward_records hθq d⟩

end ThreeBody.SitnikovSize.LogTrack

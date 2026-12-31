import ThreeBody.SitnikovSize.TrackingFlights
import ThreeBody.SitnikovSize.TrackingInverse
import ThreeBody.SitnikovSize.NeighbourLocal

/-!
Prescribing an entire cumulative signal at the square-root error scale
on each exact launch date and in every relevant physical neighbourhood.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour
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

lemma controlled_launch (w : Window S R W) (B : Family w.A) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (word B F R x)) :
    p ∈ controlled S F ∩ S.oscillatory := by
  have hh := word_valid B F R x
  refine ⟨fun _ hH _ hV => valid_follows w hp tr hh hH hV,
    oscillatory_of_tail (n := 1) ?_ ?_⟩
  · intro j hj
    rw [show j = 0 by omega,Function.iterate_zero_apply]
    exact hp
  · rw [Function.iterate_one]
    exact mem_oscillatory_iff.mpr (tracks_oscillatory tr w.R_pos (hh.large w.R_pos))

structure Setup (g : S.Gates) where
  K : ℕ
  gap : g.threshold+(g.β-g.α) < 2*π*K
  w : Window S (2*π*K) (g.β-g.α)
  B : Family w.A
  realise : ∀ u v : ℕ → ℕ, ∃ p : Start, Tracks S (2*π*K) (g.β-g.α) p u ∧
    Tracks S (2*π*K) (g.β-g.α) (rev p) v

lemma setup (g : S.Gates) (h : S.Symmetric) : Nonempty (Setup g) := by
  obtain ⟨k,hk⟩ := g.prescribed_two_sided h
  obtain ⟨R₀,hR⟩ := window_exists h (sub_nonneg.mpr g.lt.le)
  obtain ⟨K,hK⟩ := exists_nat_gt (max (k:ℝ) (max R₀ (g.threshold+(g.β-g.α)) / (2*π)))
  have hkK : k ≤ K := by exact_mod_cast (le_max_left _ _).trans hK.le
  have hu := (div_lt_iff₀ two_pi_pos).mp ((le_max_right _ _).trans_lt hK)
  have he : g.threshold+(g.β-g.α) < 2*π*K := by
    linarith only [hu,le_max_right R₀ (g.threshold+(g.β-g.α))]
  obtain ⟨w⟩ := hR (2*π*K) (by linarith only [hu,le_max_left R₀ (g.threshold+(g.β-g.α))])
  obtain ⟨B⟩ := family w.A_ge
  refine ⟨⟨K,he,w,B,fun u v => ?_⟩⟩
  obtain ⟨p,_,hh,ht⟩ := both_realise g h hkK hk u v
  exact ⟨p,hh,ht⟩

lemma tracking_patch (h : S.Symmetric) (u : Setup g) (F : Target)
    {U : Set Start} (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) :
    Nonempty (Patch S (U ∩ controlled S F) p.1.1 exponent) := by
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus h
  obtain ⟨δ,hδ,M,hM,he⟩ := patch_entry g h u.gap hp hU T
  choose f hf hdate hr hl hu ht using fun i : UnitI × UnitI => he i.1 (word u.B F (2*π*u.K) i.2)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  have hc := zero_lt_one.trans_le (decoder_ge u.B u.w.A_ge)
  refine ⟨⟨δ,hδ,u.B.decoder*(L*cost M)^exponent,by positivity,f,hdate,?_,?_⟩⟩
  · intro i
    have hh := controlled_launch u.w u.B (hr i) (ht i)
    exact ⟨⟨hf i,hh.1⟩,hh.2⟩
  · intro i j
    have hi := inverse u.w u.B F (ht i) (ht j)
    have hm := hmod _ _ (hr i) (hr j) (hl i) (hl j) M (hu i) (hu j)
    have hm' : truncated (S.land (f i)) (S.land (f j)) ≤
        dist (f i) (f j) * (L*cost M) :=
      hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)
    have hb := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) hm' exponent_pos.le) hc.le
    rw [Real.mul_rpow dist_nonneg hB.le] at hb
    exact hi.trans (hb.trans_eq (by ring))

theorem speed_bound (g : S.Gates) (h : S.Symmetric) (F : Target) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (3/5) ≤ dimH (speeds S a F ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  obtain ⟨u⟩ := setup g h
  let U := {q : Start | S.speed a-ε < q.1.2}
  have hu : U ∈ 𝓝 (S.orbit a) :=
    (by fun_prop : Continuous fun q : Start => q.1.2).continuousAt
      (lt_mem_nhds (show S.speed a-ε < S.speed a by linarith))
  obtain ⟨P⟩ := tracking_patch h u F (orbit_at S a) hu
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

theorem local_bound (g : S.Gates) (h : S.Symmetric) (F : Target) (d : ℝ)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (8/5) ≤ dimH (U ∩ forwardSet S d F) := by
  obtain ⟨u⟩ := setup g h
  obtain ⟨p,hp,hpv⟩ := physical_seed g h hu hn
  have he : S.stateAt d ⁻¹' U ∈ 𝓝 p := (hu.preimage (S.continuous_stateAt d)).mem_nhds hpv
  obtain ⟨P⟩ := tracking_patch h u F hp he
  rw [show (8/5:ℝ) = 1+exponent by norm_num [exponent]]
  refine (P.area_bound exponent_pos).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
  rintro _ ⟨q,⟨⟨hq,hθq⟩,ho⟩,rfl⟩
  have hx : S.stateAt d q ∈ S.trace d {q} := Or.inl ⟨q,rfl,rfl⟩
  exact ⟨hq,(mem_Oscillatory_of_trace hx).mpr ho,forward_records hθq d⟩

end ThreeBody.SitnikovSize.Tracking

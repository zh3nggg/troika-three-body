import ThreeBody.SitnikovSize.RareDigitBlockPreferred
import ThreeBody.SitnikovSize.TrackingDimension

/-!
Arbitrary exponents below 3/5 give a 3/5 lower bound on launch speeds
and an 8/5 lower bound locally in the physical plane. The coefficient in
the occupation estimate can depend on the exponent of the construction.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit.Block
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour Tracking RareFlight
open scoped ENNReal

def controlled (S : System) : Set Start :=
  {p | ∀ d : ℝ, preferred S d (S.stateAt d p)}

def speeds (S : System) (a : ℝ) : Set ℝ :=
  {v | ∃ hv : 0 < v, S.Oscillatory (start a v hv) ∧ start a v hv ∈ controlled S}

variable {S : System} {R W s : ℝ} {p : Start} {x : UnitI}

lemma realized (w : Window S R W) (F : Plan w.A s)
    (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) (F.F.code x)) :
    p ∈ controlled S ∩ S.oscillatory := by
  refine ⟨preferred_of_plan w hp tr,oscillatory_of_tail (n := 1) ?_ ?_⟩
  · intro j hj
    rw [show j = 0 by omega,Function.iterate_zero_apply]
    exact hp
  · rw [Function.iterate_one]
    exact mem_oscillatory_iff.mpr (tracks_oscillatory tr w.R_pos (F.F.unbounded _))

lemma entry_patch (g : S.Gates) (h : S.Symmetric) (hs : 0 < s) (hs' : s < 3/5)
    {U : Set Start} (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) :
    Nonempty (Patch S (U ∩ controlled S) p.1.1 s) := by
  obtain ⟨z⟩ := setup g h
  obtain ⟨F⟩ := plan z.w.A_ge hs hs'
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus h
  obtain ⟨δ,hδ,M,hM,he⟩ := patch_entry g h z.gap hp hU T
  choose f hf hdate hr hl hu ht using fun i : UnitI × UnitI => he i.1 (F.F.code i.2)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  have hc := zero_lt_one.trans_le F.F.constant_ge
  refine ⟨⟨δ,hδ,F.F.constant*(L*cost M)^s,by positivity,f,hdate,?_,?_⟩⟩
  · intro i
    have hh := realized z.w F (hr i) (ht i)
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

theorem speed_bound (g : S.Gates) (h : S.Symmetric) (hs : 0 < s) (hs' : s < 3/5)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal s ≤ dimH
      (speeds S a ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  let U := {q : Start | S.speed a-ε < q.1.2}
  have hu : U ∈ 𝓝 (S.orbit a) :=
    (by fun_prop : Continuous fun q : Start => q.1.2).continuousAt
      (lt_mem_nhds (show S.speed a-ε < S.speed a by linarith))
  obtain ⟨P⟩ := entry_patch g h hs hs' (orbit_at S a) hu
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

theorem local_bound (g : S.Gates) (h : S.Symmetric) (hs : 0 < s) (hs' : s < 3/5) (d : ℝ)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1+s) ≤ dimH (U ∩
      {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧ preferred S d x}) := by
  obtain ⟨p,hp,hpv⟩ := physical_seed g h hu hn
  have he : S.stateAt d ⁻¹' U ∈ 𝓝 p := (hu.preimage (S.continuous_stateAt d)).mem_nhds hpv
  obtain ⟨P⟩ := entry_patch g h hs hs' hp he
  refine (P.area_bound hs).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
  rintro _ ⟨q,⟨⟨hq,hq'⟩,ho⟩,rfl⟩
  have hx : S.stateAt d q ∈ S.trace d {q} := Or.inl ⟨q,rfl,rfl⟩
  exact ⟨hq,(mem_Oscillatory_of_trace hx).mpr ho,hq' d⟩

lemma at_limit {d : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ t : ℝ, 0 < t → t < b → ENNReal.ofReal (a+t) ≤ d) :
    ENNReal.ofReal (a+b) ≤ d := by
  by_contra! hc
  have hd : d ≠ ∞ := ne_top_of_lt hc
  have h₀ : d.toReal < a+b := by
    have := (ENNReal.toReal_lt_toReal hd ENNReal.ofReal_ne_top).mpr hc
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  obtain ⟨t,h₁,h₂⟩ := exists_between (show max 0 (d.toReal-a) < b from
    max_lt hb (by linarith))
  have ht := (le_max_left _ _).trans_lt h₁
  have hu := ENNReal.toReal_mono hd (h t ht h₂)
  rw [ENNReal.toReal_ofReal (by positivity)] at hu
  linarith only [hu,(le_max_right _ _).trans_lt h₁]

theorem speed_threshold (g : S.Gates) (h : S.Symmetric) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (3/5) ≤ dimH
      (speeds S a ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  rw [← zero_add (3/5:ℝ)]
  apply at_limit le_rfl (by norm_num)
  intro t ht ht'
  rw [zero_add]
  exact speed_bound g h ht ht' a hε

theorem local_threshold (g : S.Gates) (h : S.Symmetric) (d : ℝ)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (8/5) ≤ dimH
      (U ∩ {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧ preferred S d x}) := by
  rw [show (8/5:ℝ) = 1+3/5 by norm_num]
  exact at_limit zero_le_one (by norm_num) (fun _ ht ht' => local_bound g h ht ht' d hu hn)

end ThreeBody.SitnikovSize.RareDigit.Block

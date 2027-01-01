import ThreeBody.SitnikovSize.RareFlightCode
import ThreeBody.SitnikovSize.RareFlightOccupation
import ThreeBody.SitnikovSize.TrackingLower

/-!
Sharp local lower bound for arbitrarily sparse returns. Each open
piece carries a set of infinite, non-sigma-finite length on which one
end is missed less often than any preassigned divergent scale allows.
The scale may oscillate and need not be measurable.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour Tracking FineTrack
open scoped ENNReal

def slowStart (S : System) (f : ℝ → ℝ) :=
  {p : Start | ∀ H > 0, ∀ V > 0, ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
    T-occupation (sector S p 1 H V) T ≤ ε*f T}

def slow (S : System) (d : ℝ) (f : ℝ → ℝ) :=
  {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧
    ∀ H > 0, ∀ V > 0, ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
      T-occupation (region S d x 1 1 H V) T ≤ ε*f T}

variable {S : System} {g : S.Gates} {p : Start} {d H V : ℝ}
    {f : ℝ → ℝ} {U : Set (ℝ × ℝ)}

lemma slow_patch (h : S.Symmetric) (u : Setup g) (hf : Tendsto f atTop atTop)
    {A : Set Start} (hp : p ∈ parabolicAt S 0) (hU : A ∈ 𝓝 p) :
    Nonempty (FinePatch S (A ∩ slowStart S f) p.1.1 0) := by
  obtain ⟨B,J,hh⟩ := schedule hf
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus h
  obtain ⟨δ,hδ,M,hM,he⟩ := patch_entry g h u.gap hp hU T
  choose q hq hdate hr hl hu ht using fun i : UnitI × UnitI =>
    he i.1 (TrackThreshold.sequence B J i.2)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  refine ⟨⟨δ,hδ,q,hdate,?_,?_⟩⟩
  · intro i
    refine ⟨⟨hq i,fun H _ _ hv _ hε =>
      (hh i.2).slow u.w (TrackProduct.after_entry (hr i) (ht i)) H hv hε⟩,
      oscillatory_of_tail (n := 1) ?_ ?_⟩
    · intro j hj
      rw [show j = 0 by omega,Function.iterate_zero_apply]
      exact hr i
    · rw [Function.iterate_one]
      exact mem_oscillatory_iff.mpr (tracks_oscillatory (ht i) u.w.R_pos (hh i.2).large)
  · refine uniform_decode u.w B J q Prod.snd (fun i => S.land (q i)) ht hB ?_
    intro i j
    rw [mul_comm]
    exact (hmod _ _ (hr i) (hr j) (hl i) (hl j) M (hu i) (hu j)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)

lemma observe_slow (hf : Tendsto f atTop atTop) (hp : p ∈ slowStart S f ∩ S.oscillatory)
    (d : ℝ) : S.stateAt d p ∈ slow S d f := by
  have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
  refine ⟨(mem_Oscillatory_of_trace hx).mpr hp.2,?_⟩
  intro H hh V hv ε hε
  filter_upwards [hp.1 H hh V hv (ε/2) (by positivity),
    hf.eventually (eventually_ge_atTop (4*|d-p.1.1|/ε))] with T ht hu
  linarith only [ht,(div_le_iff₀ hε).mp hu,
    (abs_le.mp (occ_translated (forward_region S d p 1 H V) T)).1]

theorem slow_length (g : S.Gates) (h : S.Symmetric) (hf : Tendsto f atTop atTop)
    (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    NonSigmaFinite 1 (U ∩ slow S d f) := by
  obtain ⟨u⟩ := setup g h
  obtain ⟨p,hp,hpv⟩ := physical_seed g h hu hn
  have he : S.stateAt d ⁻¹' U ∈ 𝓝 p := (hu.preimage (S.continuous_stateAt d)).mem_nhds hpv
  obtain ⟨P⟩ := slow_patch h u hf hp he
  refine ((length_obstruction P).observe (S := S) zero_le_one d).mono ?_
  rintro _ ⟨q,⟨⟨hq,hr⟩,ho⟩,rfl⟩
  exact ⟨hq,observe_slow hf ⟨hr,ho⟩ d⟩

lemma slow_sub (hH : 0 < H) (hV : 0 < V) :
    slow S d gauge ⊆ rarePlane S d H V := by
  intro x hx
  refine ⟨hx.1,fun ε hε => Eventually.frequently ?_⟩
  filter_upwards [hx.2 H hH V hV ε hε,eventually_ge_atTop (0:ℝ)] with T ht hT
  have h₀ := total_time ((regions_apart S hH hV d x (by norm_num : |(1:ℝ)| = 1)).disjoint
      (separation_pos S hH hV)) (measurable_region _ _ _ _ _ _ _)
      (measurable_region _ _ _ _ _ _ _) hT
  linarith only [h₀,ht,occ_nonneg (region S d x 1 (-1) H V) T]

lemma slow_sparse (S : System) (d : ℝ) : slow S d gauge ⊆ sparsePlane S d 0 :=
  fun _ hx => thin_sub S d ⟨1,one_pos,1,one_pos,slow_sub one_pos one_pos hx⟩

end ThreeBody.SitnikovSize.RareFlight

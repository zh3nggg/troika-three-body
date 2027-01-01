import ThreeBody.SitnikovSize.CountTrackPin

/-!
Arbitrarily late parabolic seeds within each physical open set.
The crossing index of the seed is inherited by nearby launches.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour RareFlight
open scoped ENNReal

variable {S : System} {d : ℝ} {U : Set (ℝ × ℝ)}

lemma off_zero (g : S.Gates) (h : S.Symmetric) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ∃ x ∈ U ∩ ThreeBody.Sitnikov.Oscillatory S.c d, x.1 ≠ 0 := by
  by_contra! hzero
  let f (v : ℝ) : ℝ × ℝ := (0,v)
  have hl : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp [f,Prod.dist_eq,dist_nonneg]
  have hs : U ∩ ThreeBody.Sitnikov.Oscillatory S.c d ⊆ range f :=
    fun x hx => ⟨x.2,Prod.ext (hzero x hx).symm rfl⟩
  have hh := (physical_local g h d hu hn).trans_le ((dimH_mono hs).trans hl.dimH_range_le)
  rw [Real.dimH_univ_eq_finrank] at hh
  norm_num at hh

lemma indexed_launch (g : S.Gates) (h : S.Symmetric) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ∃ p ∈ S.oscillatory, S.stateAt d p ∈ U ∧ ∃ z, Pinned S d p z := by
  obtain ⟨x,⟨hx,hx'⟩,hz⟩ := off_zero g h hu hn
  obtain ⟨p,hp,he⟩ := positive_launch hx'
  have hr : All S p := hp.1
  obtain ⟨k,hk⟩ := (hr.arrival_large.eventually (eventually_gt_atTop (d-p.1.1))).exists
  have hl := hk.trans_le (arrival_mono hr (show k ≤ 2*k by omega))
  let q := S.land^[2*k] p
  have hq : S.stateAt d q = x := (state_even d k (p := p) (S := S) (fun i _ => hr i)).symm.trans he
  have hd : d < q.1.1 := by
    change d-p.1.1 < q.1.1-p.1.1 at hl
    linarith only [hl]
  obtain ⟨N,hN⟩ := exists_nat_gt ((q.1.1-d)/spacing S)
  exact ⟨q,(mem_Oscillatory_of_trace (Or.inl ⟨q,rfl,hq⟩)).mp hx',
    by rwa [hq],pin_before h hd (by rwa [hq]) ((div_lt_iff₀ (spacing_pos S)).mp hN)⟩

lemma late_seed (g : S.Gates) (h : S.Symmetric) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) (M : ℕ) :
    ∃ z ≥ M, ∃ p ∈ parabolicAt S 0, S.stateAt d p ∈ U ∧ Pinned S d p z := by
  obtain ⟨p,hp,hpv,z,hz⟩ := indexed_launch g h hu hn
  let A := {q : Start | q ∈ S.oscillatory → Offset S d q z}
  have hw : A ∈ 𝓝 p := hz
  have hv : S.stateAt d ⁻¹' U ∈ 𝓝 p := (hu.preimage (S.continuous_stateAt d)).mem_nhds hpv
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (all_late_counts g h (subset_closure hp) (inter_mem hv (interior_mem_nhds.mpr hw)))
  obtain ⟨q,⟨hq,hqa⟩,hqn⟩ := (hN (2*(N+M)) (by omega)).1
  obtain ⟨hr,h₀⟩ := mem_parabolicAt_iff.mp hqn
  have hpin : Pinned S d q z := mem_interior_iff_mem_nhds.mp hqa
  exact ⟨_,by omega,_,h₀,by rw [← state_even d (N+M) hr]; exact hq,hpin.iterate h hr⟩

end ThreeBody.SitnikovSize.CountTrack

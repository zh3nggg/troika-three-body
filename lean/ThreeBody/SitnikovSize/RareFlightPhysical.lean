import ThreeBody.SitnikovSize.RareFlightRatio
import ThreeBody.SitnikovSize.RareFlightLocal

/-!
Physical interpretation of the launch spectrum. At any fixed
observation date the defining condition is precisely the liminf
of the number of zeros in elapsed time (0,T], divided by log log T.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking
open scoped ENNReal

variable {S : System} {d l : ℝ} {p : Start} {x : ℝ × ℝ} {U : Set (ℝ × ℝ)}

lemma osc_state (hp : p ∈ S.oscillatory) (d : ℝ) :
    S.stateAt d p ∈ ThreeBody.Sitnikov.Oscillatory S.c d := by
  have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
  exact (mem_Oscillatory_of_trace hx).mpr hp

lemma low_of_sparse (hp : p ∈ S.oscillatory) (hl : 0 ≤ l) (d : ℝ)
    (hs : Sparse S l p) : Low S d (S.stateAt d p) l := by
  let a := p.1.1-d
  let x := S.stateAt d p
  let C := (crossings S d x 0 a).ncard
  have hr : All S p := hp.1
  intro u hu
  obtain ⟨v,hv,hu'⟩ := exists_between hu
  have hu₀ := hl.trans_lt hu
  refine frequently_atTop.2 ?_
  intro B
  obtain ⟨n,hn,⟨_,hg,_⟩,hB,ht⟩ := ((hs v hv).and_eventually
    (hr.arrival_large.eventually ((compare_gauges a).and
      ((eventually_ge_atTop (B-a)).and (gauge_growth.eventually
        (eventually_ge_atTop ((6*u+C)/(u-v)))))))).exists
  let T := a + arrival S p n
  have h₀ : (crossings S d x a T).ncard = n := hr.count_from_launch d le_rfl
    (add_lt_add_right (hr.arrival_strict (Nat.lt_succ_self n)) _)
  have hc : count S d x T ≤ n+C :=
    (crossings_compare (osc_state hp d) 0 a T).trans (by rw [h₀])
  have hc' : (count S d x T:ℝ) ≤ n+(C:ℝ) := by exact_mod_cast hc
  refine ⟨T,by unfold T; linarith only [hB],?_⟩
  change (count S d x T:ℝ) ≤ u*Real.log (Real.log (a + arrival S p n))
  linarith only [hn,hc',(div_le_iff₀ (sub_pos.mpr hu')).mp ht,
    mul_le_mul_of_nonneg_left hg hu₀.le]

lemma sparse_of_low (hp : p ∈ S.oscillatory) (hl : 0 ≤ l)
    (hs : Low S d (S.stateAt d p) l) : Sparse S l p := by
  let a := p.1.1-d
  let x := S.stateAt d p
  let C := (crossings S d x a 0).ncard
  have hr : All S p := hp.1
  have ht : Tendsto (fun t : ℝ => t-a) atTop atTop :=
    by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b+a)] with t h
      linarith only [h]
  intro u hu
  obtain ⟨v,hv,hu'⟩ := exists_between hu
  have hv₀ := hl.trans_lt hv
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨T,hT,⟨h₁,_,hg⟩,⟨n,hn,h₀,h₂⟩,h₃⟩ := ((hs v hv).and_eventually
    (ht.eventually ((compare_gauges a).and ((hr.bracket N).and
      (gauge_growth.eventually (eventually_ge_atTop ((v+C+1)/(u-v)))))))).exists
  rw [add_sub_cancel] at hg
  have he : (crossings S d x a T).ncard = n := hr.count_from_launch d
    (by change a+_ ≤ _; linarith only [h₀]) (by change _ < a+_; linarith only [h₂])
  have hc : n ≤ count S d x T+C := by
    rw [← he]
    exact crossings_compare (osc_state hp d) a 0 T
  have hc' : (n:ℝ) ≤ (count S d x T:ℝ)+(C:ℝ) := by exact_mod_cast hc
  refine ⟨n+1,by omega,?_⟩
  rw [Nat.cast_succ]
  change (count S d x T:ℝ) ≤ _ at hT
  linarith only [hT,hc',(div_le_iff₀ (sub_pos.mpr hu')).mp h₃,
    mul_le_mul_of_nonneg_left hg hv₀.le,
    mul_le_mul_of_nonneg_left (gauge_mono (zero_le_one.trans h₁) h₂.le) (hl.trans hu.le)]

theorem sparsePlane_eq (S : System) (d : ℝ) (hl : 0 ≤ l) :
    sparsePlane S d l = {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧
      frequency S d x ≤ ENNReal.ofReal l} := by
  ext x
  constructor
  · rintro ⟨p,⟨hp,hs⟩,rfl⟩
    exact ⟨osc_state hp d,(frequency_le_iff hl).mpr (low_of_sparse hp hl d hs)⟩
  · rintro ⟨hx,hh⟩
    obtain ⟨p,hp,rfl⟩ := positive_launch hx
    exact ⟨p,⟨hp,sparse_of_low hp hl ((frequency_le_iff hl).mp hh)⟩,rfl⟩

theorem zero_frequency (g : S.Gates) (h : S.Symmetric) (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    let E := {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧ frequency S d x = 0}
    dimH (U ∩ E) = 1 ∧ FineTrack.NonSigmaFinite 1 (U ∩ E) := by
  simpa only [sparsePlane_eq S d (le_refl 0),ENNReal.ofReal_zero,nonpos_iff_eq_zero]
    using sparse_local g h d hu hn

end ThreeBody.SitnikovSize.RareFlight

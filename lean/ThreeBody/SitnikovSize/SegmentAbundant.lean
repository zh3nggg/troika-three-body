import ThreeBody.SitnikovSize.SegmentObserved
import ThreeBody.SitnikovSize.HistoryTheorem

/-!
One exponent and one nested marked family. Each proper set of observation
intervals and each signed count can be realized on a new sequence of
compact pieces, simultaneously in every relative patch.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {S : System} {s : ℝ} {h N : ℕ} {D : Schedule} {F : Count}

theorem abundant_pieces (hs : S.Symmetric) (c : Carrier S) (hc : calibratedCarrier c)
    (hs₀ : 0 < s) (hw : pressure c.win.A s h N) {t : ℝ} (ht : t ≤ s)
    (hv : valid D) (hd : proper D) (F : Count) :
    ∃ C, abundant S (trim S c.Y) t C ∧ ∀ j, faithfully S (C j) D F := by
  obtain ⟨g,hg⟩ := hd.grid c.win.R_pos h N
  obtain ⟨Q,hQ,hcover⟩ := patch_basis c
  let C := fun j => g.piece (Q j) (g.target F) (g.target F.back.other)
  have hc' (j) : C j ⊆ c.Y := fun _ hp => hQ j hp.1
  have hbase : ∀ p ∈ c.Y, ∀ U ∈ 𝓝 p, ∃ j, C j ⊆ c.Y ∩ U := by
    intro p hp U hu
    obtain ⟨j,hj⟩ := hcover p hp U hu
    exact ⟨j,fun q hq => ⟨hc' j hq,hj hq.1⟩⟩
  have hlocal := trim_basis (S := S) hbase
  refine ⟨C,⟨fun j => ?_,hlocal,?_⟩,fun j => g.faithful_piece hs hg hv (Q j) F⟩
  · have hcompact : IsCompact (C j) := g.compact_piece (Q j) _ _
    have hdim : ENNReal.ofReal (2*t) ≤ dimH (C j) :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))).trans
        (dimension_piece c hc g (Q j) (hQ j) hs₀ hw (g.target_legal F) (g.target_legal F.back.other))
    refine ⟨by rw [trim_zero S c.compact]; exact hc' j,hcompact,hdim,
      fun d => ⟨?_,hcompact.image (S.continuous_stateAt d),hdim.trans (dimH_stateAt S d _)⟩⟩
    rintro _ ⟨p,hp,rfl⟩
    have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
    exact (mem_bothPlane_of_trace hx).mpr
      ⟨mem_oscillatory_iff.mp (g.onTime_osc hp.2.1),
        past_rev hs (mem_oscillatory_iff.mp (g.onTime_osc hp.2.2))⟩
  · rintro T d V ho ⟨_,hv,q,hq,rfl⟩
    obtain ⟨j,hj⟩ := hlocal T _ hq _ ((ho.preimage (S.continuous_stateAt d)).mem_nhds hv)
    refine ⟨j,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(hj hp).2,mem_image_of_mem _ (hj hp).1⟩

def movable (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ D, valid D → proper D → ∀ F, ∃ C, abundant S Y s C ∧ ∀ j, faithfully S (C j) D F

theorem movable_gates (g : S.Gates) (hs : S.Symmetric) :
    ∃ s Y, geometry S (Icc g.α g.β) s Y ∧ movable S s Y := by
  obtain ⟨c,hc,_,hi⟩ := pinned_carrier g hs 0
  obtain ⟨s,h₀,hb⟩ := c.delay_bounds
  obtain ⟨t,ht,h,N,hw⟩ := pressure_exists c.win.A_ge
  have hu : 3/5 < min s t := lt_min h₀.1 ht.1
  exact ⟨min s t,trim S c.Y,
    c.geometry_of_bounds hs hi ⟨hu,(min_le_left _ _).trans_lt h₀.2⟩ (min_le_left _ _) hb,
    fun _ hv hd => abundant_pieces hs c hc (by linarith only [ht.1] : 0 < t)
      hw (min_le_right _ _) hv hd⟩

theorem kepler_movable {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ∃ s Y, geometry K.system (Icc (-(π/2)) (π/2)) s Y ∧ movable K.system s Y := by
  obtain ⟨g,ha,hb⟩ := K.exists_gates
  rw [← ha,← hb]
  exact movable_gates g K.symmetric

end ThreeBody.SitnikovSize.Twin.Segment

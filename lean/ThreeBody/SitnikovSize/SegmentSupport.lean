import ThreeBody.SitnikovSize.SegmentYears

/-!
Select the compact carrier inside the closure of the trajectories with
absolute calibration. The existing relative-cylinder argument then
retains that calibration for every infinite continuation.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {S : System}

def calibratedCarrier (c : Carrier S) :=
  ∀ p ∈ c.Y, ∀ u v, Tracks S c.R c.W p u → Tracks S c.R c.W (rev p) v →
    Pinned S c.R c.W p u ∧ Pinned S c.R c.W (rev p) v

theorem pinned_carrier (g : S.Gates) (H : S.Symmetric) (T : ℝ) :
    ∃ c : Carrier S, calibratedCarrier c ∧ T < c.R - c.W ∧
      ∀ p ∈ c.Y, p.1.1 ∈ Icc g.α g.β ∧ c.W = g.β-g.α := by
  obtain ⟨w,hw,B,hB⟩ := exists_slow H
  obtain ⟨k,hk⟩ := g.prescribed_two_sided H
  obtain ⟨R₀,hR⟩ := window_exists H (sub_nonneg.mpr g.lt.le)
  let W := g.β-g.α
  obtain ⟨M,hM⟩ := exists_nat_gt (max (k:ℝ) (max R₀ (max T B + W)/(2*π)))
  have hkM : k ≤ M := by exact_mod_cast ((le_max_left _ _).trans hM.le)
  have he := (div_lt_iff₀ two_pi_pos).mp ((le_max_right _ _).trans_lt hM)
  obtain ⟨V⟩ := hR (2*π*M) (by linarith only [he,le_max_left R₀ (max T B + W)])
  have hlarge : max T B + W < 2*π*M := by
    linarith only [he,le_max_right R₀ (max T B + W)]
  let Box := {p : Start | p.1 ∈ Icc g.α g.β ×ˢ Icc w (1/√S.m+1)}
  have hBox : IsCompact Box := isCompact_box hw
  let Z := {p ∈ Box | ∃ u v, Pinned S (2*π*M) W p u ∧ Pinned S (2*π*M) W (rev p) v}
  let K := closure Z
  have hKB : K ⊆ Box := hBox.isClosed.closure_subset_iff.mpr (fun _ hp => hp.1)
  have hK : IsCompact K := hBox.of_isClosed_subset isClosed_closure hKB
  have full (u : Seq) : ∃ p ∈ K, reads S (2*π*M) W p u := by
    obtain ⟨p,hp,ha,hb⟩ := both_pinned g H hkM hk (fun n => (u n).1) (fun n => (u n).2)
    have h₀ : Fits S (2*π*M) W p (u 0).1 := ha.1 0
    have hl : w ≤ p.1.2 := by
      by_contra! h
      have hpos : 0 ≤ (2*π*M)*((u 0).1:ℝ) := by positivity
      linarith only [hpos,(hB p h.le).2,(abs_le.mp h₀.2).1,hlarge,le_max_right T B]
    exact ⟨p,subset_closure ⟨⟨hp,hl,speed_le_of_returns h₀.1⟩,_,_,ha,hb⟩,ha.1,hb.1⟩
  have hfull (u : Seq) : ∃ p ∈ support S (2*π*M) W K, reads S (2*π*M) W p u := by
    have hu : ∃ᶠ n in atTop, carries S (2*π*M) W K u n :=
      (Eventually.of_forall fun n => ⟨u,n,le_rfl,fun _ _ => rfl,fun v _ => full v⟩).frequently
    obtain ⟨p,⟨hp,_⟩,ht⟩ := in_support hK (Subset.refl _) hu
    exact ⟨p,hp,ht⟩
  refine ⟨⟨_,_,V,_,compact_support hK,hfull,fun _ hp _ hu => support_carries hK hp hu⟩,
    ?_,?_,fun _ hp => ⟨(hKB hp.1).1,rfl⟩⟩
  · intro p hp u v ht hs
    have hc : p ∈ closure Z := hp.1
    obtain ⟨f,hf,hl⟩ := mem_closure_iff_seq_limit.mp hc
    choose a b ha hb using fun n => (hf n).2
    exact ⟨pinned_limit V ht hl ha,
      pinned_limit V hs (continuous_rev.continuousAt.tendsto.comp hl) hb⟩
  change T < 2*π*M - W
  linarith only [hlarge,le_max_left T B]

end ThreeBody.SitnikovSize.Twin.Segment

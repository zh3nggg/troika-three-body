import ThreeBody.SitnikovSize.SegmentFamily
import ThreeBody.SitnikovSize.SegmentSupport

/-!
Compactness and dimension of the sets of synchronized launches.
The two codes are independent. The finite prefix in a patch fixes the
time and phase cost of entering both tails.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {S : System} {R W s : ℝ} {h N j : ℕ} {u r z : ℕ → ℕ} {p : Start}

namespace Grid
variable (g : Grid R h N)

lemma onTime_closed (S : System) (W : ℝ) (u : ℕ → ℕ) (j : ℕ) (r : ℕ → ℕ) :
    IsClosed {p | g.onTime S W u j r p} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f p hf hp
  have hh (i : ℕ) : Tendsto (fun n => S.land^[i] (f n)) atTop (𝓝 (S.land^[i] p)) ∧
      Returns S.Z (S.land^[i] p) := by
    induction i with
    | zero =>
      refine ⟨hp,returns_of_tendsto hp (Eventually.of_forall fun n => (hf n).1 0)⟩
    | succ i ih =>
      have ht : Tendsto (fun n => S.land^[i+1] (f n)) atTop (𝓝 (S.land^[i+1] p)) := by
        simp only [Function.iterate_succ',Function.comp_apply]
        exact (continuousAt_land ih.2).tendsto.comp ih.1
      exact ⟨ht,returns_of_tendsto ht (Eventually.of_forall fun n => (hf n).1 (i+1))⟩
  have hr (i : ℕ) : Tendsto (fun n => returnTime S.Z (S.land^[i] (f n)))
      atTop (𝓝 (returnTime S.Z (S.land^[i] p))) :=
    (S.launch.continuousAt_returnTime (hh i).2).tendsto.comp (hh i).1
  refine ⟨fun i => ⟨(hh i).2,le_of_tendsto (hr i)
    (Eventually.of_forall fun n => ((hf n).1 i).2)⟩,fun k => ?_⟩
  have hd : Continuous (fun p : Start => p.1.1) := by fun_prop
  have ha (i : ℕ) : Tendsto (fun n => arrival S (f n) i) atTop (𝓝 (arrival S p i)) :=
    (hd.continuousAt.tendsto.comp (hh i).1).sub (hd.continuousAt.tendsto.comp hp)
  exact ⟨le_of_tendsto ((ha _).sub_const _).abs (Eventually.of_forall fun n => ((hf n).2 k).1),
    ge_of_tendsto (hr _) (Eventually.of_forall fun n => ((hf n).2 k).2.1),
    ge_of_tendsto (hr _) (Eventually.of_forall fun n => ((hf n).2 k).2.2)⟩

def piece (A : Flex.Patch S R W) (r z : ℕ → ℕ) :=
  {p ∈ A.Y | g.onTime S W (fun i => (A.w i).1) A.k r p ∧
    g.onTime S W (fun i => (A.w i).2) A.k z (rev p)}

lemma compact_piece (A : Flex.Patch S R W) (r z : ℕ → ℕ) :
    IsCompact (g.piece A r z) :=
  A.compact.inter_right ((g.onTime_closed _ _ _ _ _).inter
    ((g.onTime_closed _ _ _ _ _).preimage continuous_rev))

end Grid

theorem dimension_piece (c : Carrier S) (hc : calibratedCarrier c)
    (g : Grid c.R h N) (A : Flex.Patch S c.R c.W) (hA : A.Y ⊆ c.Y)
    (hs : 0 < s) (hw : pressure c.win.A s h N)
    (hr : g.legal r) (hz : g.legal z) :
    ENNReal.ofReal (2*s) ≤ dimH (g.piece A r z) := by
  obtain ⟨F,hF⟩ := hw g _ hr
  obtain ⟨G,hG⟩ := hw g _ hz
  let a := fun i => (A.w i).1
  let b := fun i => (A.w i).2
  let v (x : UnitI × UnitI) : Seq := fun i =>
    (join a (2*A.k) (g.adjust (F.code x.1)) i,join b (2*A.k) (g.adjust (G.code x.2)) i)
  have he (x) : same (v x) A.w A.k := by
    intro i hi
    simp only [v,join,ite_eq_left (show i < 2*A.k by omega),a,b]
  choose f hf ht using fun x => A.full (v x) (he x)
  obtain ⟨L,hL,h₁⟩ := g.prefixed c.win hs F hr hF a (2*A.k)
  obtain ⟨M,hM,h₂⟩ := g.prefixed c.win hs G hz hG b (2*A.k)
  rw [two_mul]
  refine dimension_square hs hs hL hM f (fun x => ?_) (fun x y => ?_) (fun x y => ?_)
  · obtain ⟨hp,hq⟩ := hc _ (hA (hf x)) _ _ (ht x).1 (ht x).2
    exact ⟨hf x,g.onTime_of_pinned hp hr (hF x.1),g.onTime_of_pinned hq hz (hG x.2)⟩
  · have hh := h₁ x.1 y.1 _ _ (ht x).1 (ht y).1
    exact hh.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hL.le)
  · have hh := h₂ x.2 y.2 _ _ (ht x).2 (ht y).2
    rw [truncated_rev] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hM.le)

end ThreeBody.SitnikovSize.Twin.Segment

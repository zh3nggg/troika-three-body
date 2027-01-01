import ThreeBody.SitnikovSize.FlexGraph

/-!
For every sequence of targets, keep all realizations in a compact patch.
The free symbols still decode an entire square. In particular compactness
and dimension survive any subsequent selection of the target sequence.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {P : ℕ → ℝ}

variable {w : Seq} {z : ℕ → ℝ}

def family (S : System) (R W : ℝ) (h N : ℕ) (w : Seq) (k : ℕ) (θ z : ℕ → ℝ)
    (Y : Set Start) := {p ∈ Y | coupled S R W h N w k θ z p}

lemma family_compact (hc : IsCompact Y) : IsCompact (family S R W h N w k θ z Y) := by
  refine hc.inter_right (t := {p | coupled S R W h N w k θ z p}) ?_
  apply isSeqClosed_iff_isClosed.mp
  intro f p hf hp
  exact coupled_limit hp hf

def supported (S : System) (R W : ℝ) (Y : Set Start) (w : Seq) (k : ℕ) :=
  ∀ v, same v w k → ∃ p ∈ Y, reads S R W p v

lemma carrier_patch (c : Carrier S) (hp : p ∈ c.Y) (hu : U ∈ 𝓝 p) :
    ∃ K ⊆ c.Y ∩ U, IsCompact K ∧ ∃ w k, supported S c.R c.W K w k := by
  obtain ⟨V,hv,hc,hm⟩ := exists_mem_nhds_isClosed_subset hu
  obtain ⟨_,w,k,_,_,h⟩ := c.patch _ hp _ hv
  exact ⟨c.Y ∩ V,inter_subset_inter_right _ hm,c.compact.inter_right hc,w,k,h⟩

def works (A s : ℝ) (h N : ℕ) :=
  ∀ θ, legal θ → ∃ F : Schedule (fun i => factor A i ^ s), realizes F h N θ

lemma prefix_decode (win : Window S R W) (hs : 0 < s)
    (F : Schedule (fun i => factor win.A i ^ s)) (u : ℕ → ℕ) (m : ℕ) :
    ∃ C > 0, ∀ x y p q, Tracks S R W p (join u m (F.code x)) →
      Tracks S R W q (join u m (F.code y)) →
      gap x y ≤ C * truncated p q ^ s := by
  obtain ⟨L,hL,hl⟩ := prefix_lip win u m
  have hD := zero_lt_one.trans_le F.constant_ge
  refine ⟨_,mul_pos hD (rpow_pos_of_pos hL s),fun x y p q hp hq => ?_⟩
  obtain ⟨hp',ht⟩ := split_track hp
  obtain ⟨hq',hu⟩ := split_track hq
  have h := rpow_le_rpow (truncated_nonneg _ _) (hl p q hp' hq') hs.le
  rw [mul_rpow hL.le (truncated_nonneg _ _)] at h
  rw [mul_assoc]
  exact (win.inverse_holder hs F ht hu).trans (mul_le_mul_of_nonneg_left h hD.le)

theorem family_dimension (win : Window S R W) (hs : 0 < s) (hw : works win.A s h N)
    (hY : supported S R W Y w k) (hθ : legal θ) (hz : legal z) :
    ENNReal.ofReal (2*s) ≤ dimH (family S R W h N w k θ z Y) := by
  obtain ⟨F,hF⟩ := hw θ hθ
  obtain ⟨G,hG⟩ := hw z hz
  let a := fun i => (w i).1
  let b := fun i => (w i).2
  let v (x : UnitI × UnitI) : Seq := fun i =>
    (join a (2*k+1) (F.code x.1) i,join b (2*k+1) (G.code x.2) i)
  have he (x) : same (v x) w k := by
    intro i hi
    simp only [v,join,ite_eq_left (by omega : i < 2*k+1),a,b]
  choose f hf ht using fun x => hY (v x) (he x)
  obtain ⟨A,hA,h₁⟩ := prefix_decode win hs F a (2*k+1)
  obtain ⟨B,hB,h₂⟩ := prefix_decode win hs G b (2*k+1)
  rw [two_mul]
  refine dimension_square hs hs hA hB f (fun x => ?_) (fun x y => ?_) (fun x y => ?_)
  · exact ⟨hf x,aligned_of_schedule (u := a) (k := k) (x := x.1) hF (ht x).1,
      aligned_of_schedule (u := b) (k := k) (x := x.2) hG (ht x).2⟩
  · have hh := h₁ x.1 y.1 _ _ (ht x).1 (ht y).1
    exact hh.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hA.le)
  · have hh := h₂ x.2 y.2 _ _ (ht x).2 (ht y).2
    rw [truncated_rev] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hB.le)

structure Patch (S : System) (R W : ℝ) where
  Y : Set Start
  w : Seq
  k : ℕ
  compact : IsCompact Y
  full : supported S R W Y w k

def Patch.slice (A : Patch S R W) (h N : ℕ) (θ z : ℕ → ℝ) :=
  family S R W h N A.w A.k θ z A.Y

lemma patch_basis (c : Carrier S) :
    ∃ A : ℕ → Patch S c.R c.W, (∀ j, (A j).Y ⊆ c.Y) ∧
      ∀ p ∈ c.Y, ∀ U ∈ 𝓝 p, ∃ j, (A j).Y ⊆ U := by
  obtain ⟨B,hB⟩ := TopologicalSpace.exists_seq_basis Start
  have available (n : ℕ) : ∃ A : Patch S c.R c.W,
      A.Y ⊆ c.Y ∧ ((B n ∩ c.Y).Nonempty → A.Y ⊆ B n) := by
    by_cases hn : (B n ∩ c.Y).Nonempty
    · obtain ⟨p,hp,hq⟩ := hn
      obtain ⟨K,hK,hc,w,k,h⟩ := carrier_patch c hq
        ((hB.isOpen (mem_range_self n)).mem_nhds hp)
      exact ⟨⟨K,w,k,hc,h⟩,hK.trans inter_subset_left,fun _ => hK.trans inter_subset_right⟩
    · exact ⟨⟨c.Y,fun _ => (0,0),0,c.compact,fun v _ => c.full v⟩,
        Subset.refl _,fun h => (hn h).elim⟩
  choose A ha hb using available
  refine ⟨A,ha,fun p hp U hu => ?_⟩
  obtain ⟨_,⟨j,rfl⟩,hj,hju⟩ := hB.mem_nhds_iff.mp hu
  exact ⟨j,(hb j ⟨p,hj,hp⟩).trans hju⟩

end ThreeBody.SitnikovSize.Twin.Flex

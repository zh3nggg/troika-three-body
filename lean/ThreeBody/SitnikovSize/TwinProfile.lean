import ThreeBody.SitnikovSize.TwinLocal

/-!
Preserving the exponent after a common finite flight prefix. The parity of
the prefix matters for signs of the physical ends, so we always fix an even
number of digits before appending each directed itinerary.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W θ α β s : ℝ} {p q : Start} {m : ℕ}

def join (u : ℕ → ℕ) (m : ℕ) (v : ℕ → ℕ) (i : ℕ) :=
  if i < m then u i else v (i-m)

def prefixFits (S : System) (R W : ℝ) (u : ℕ → ℕ) (m : ℕ) (p : Start) :=
  ∀ i < m, Fits S R W (S.land^[i] p) (u i)

lemma split_track {u v : ℕ → ℕ} (h : Tracks S R W p (join u m v)) :
    prefixFits S R W u m p ∧ Tracks S R W (S.land^[m] p) v := by
  constructor
  · intro i hi
    simpa only [join,ite_eq_left hi] using h i
  · intro i
    have hh := h (i+m)
    simpa only [join,ite_eq_right (by omega : ¬ i+m < m),Nat.add_sub_cancel,
      Function.iterate_add_apply] using hh

lemma prefix_lip (w : Window S R W) (u : ℕ → ℕ) (m : ℕ) :
    ∃ L > 0, ∀ p q, prefixFits S R W u m p → prefixFits S R W u m q →
      truncated (S.land^[m] p) (S.land^[m] q) ≤ L * truncated p q := by
  induction m with
  | zero => exact ⟨1,one_pos,fun _ _ _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨L,hL,h⟩ := ih
    have ha := zero_lt_one.trans_le (factor_ge w.A_ge (u m))
    refine ⟨_,mul_pos ha hL,fun p q hp hq => ?_⟩
    have hh := w.step _ _ _ _ (hp m m.lt_succ_self) (hq m m.lt_succ_self)
    rw [max_self] at hh
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (h p q
      (fun i hi => hp _ (hi.trans m.lt_succ_self))
      (fun i hi => hq _ (hi.trans m.lt_succ_self))) ha.le)

lemma even_phase (hp : p ∈ through S (2*m))
    (h : S.land^[2*m] p ∈ directed S θ ∩ S.oscillatory) :
    p ∈ directed S θ ∩ S.oscillatory := by
  refine ⟨fun H hH V hV => ?_,oscillatory_of_tail hp h.2⟩
  have hh := forward_statistics h.1 p.1.1 H hH V hV
  rw [← state_even _ _ hp] at hh
  simpa only [region,sector,shifted_state,sub_self,one_mul,zero_add] using hh

lemma coded (w : Window S R W) {P : ℕ → ℝ} {F : Plan P θ} {x : UnitI} {u : ℕ → ℕ}
    (hθ : θ ∈ Icc (0:ℝ) 1) (h : Tracks S R W p (join u (2*m) (prepend (F.F.code x)))) :
    p ∈ directed S θ ∩ S.oscillatory := by
  obtain ⟨hf,ht⟩ := split_track h
  exact even_phase (m := m) (fun i hi => (hf i hi).1) (prepend_directed w hθ ht)

lemma decode_join (w : Window S R W) (hs : 0 < s)
    (F : Plan (fun i => factor w.A i ^ s) θ) (u : ℕ → ℕ) (m : ℕ) :
    ∃ C > 0, ∀ x y p q, Tracks S R W p (join u m (prepend (F.F.code x))) →
      Tracks S R W q (join u m (prepend (F.F.code y))) →
      gap x y ≤ C * truncated p q ^ s := by
  obtain ⟨L,hL,hl⟩ := prefix_lip w u m
  have hD := mul_pos (zero_lt_one.trans_le F.F.constant_ge)
    (rpow_pos_of_pos (zero_lt_one.trans_le (factor_ge w.A_ge 0)) s)
  refine ⟨_,mul_pos hD (rpow_pos_of_pos hL s),fun x y p q hp hq => ?_⟩
  obtain ⟨hp',ht⟩ := split_track hp
  obtain ⟨hq',hu⟩ := split_track hq
  have h := rpow_le_rpow (truncated_nonneg _ _) (hl p q hp' hq') hs.le
  rw [mul_rpow hL.le (truncated_nonneg _ _)] at h
  rw [mul_assoc]
  exact (prepend_inverse w hs F ht hu).trans (mul_le_mul_of_nonneg_left h hD.le)

/-- Every patch admitting a full cylinder supports all pairs of profiles,
with a common exponent independent of those prefixes and profiles. -/
theorem patch_dimension (w : Window S R W) (hs : 0 < s)
    (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1)
    (F : Plan (fun i => factor w.A i ^ s) α)
    (G : Plan (fun i => factor w.A i ^ s) (1-β)) {U : Set Start}
    (hu : ∃ t, carries S R W U t 0) :
    ENNReal.ofReal (s+s) ≤ dimH (U ∩ paired S α β) := by
  obtain ⟨_,u,k,_,_,h⟩ := hu
  let a := fun i => (u i).1
  let b := fun i => (u i).2
  let v (x : UnitI × UnitI) : Seq := fun i =>
    (join a (2*k) (prepend (F.F.code x.1)) i,join b (2*k) (prepend (G.F.code x.2)) i)
  have he (x) : same (v x) u k := by
    intro i hi
    simp only [v,join,ite_eq_left (by omega : i < 2*k),a,b]
  choose f hf ht using fun x => h (v x) (he x)
  obtain ⟨A,hA,h₁⟩ := decode_join w hs F a (2*k)
  obtain ⟨B,hB,h₂⟩ := decode_join w hs G b (2*k)
  have hb : 1-β ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hβ.2,sub_le_self _ hβ.1⟩
  refine dimension_square hs hs hA hB f (fun x => ?_) (fun x y => ?_) (fun x y => ?_)
  · exact ⟨hf x,coded w (m := k) (u := a) (F := F) (x := x.1) hα (ht x).1,
      coded w (m := k) (u := b) (F := G) (x := x.2) hb (ht x).2⟩
  · have hh := h₁ x.1 y.1 _ _ (ht x).1 (ht y).1
    exact hh.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hA.le)
  · have hh := h₂ x.2 y.2 _ _ (ht x).2 (ht y).2
    rw [truncated_rev] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hB.le)

end ThreeBody.SitnikovSize.Twin

import ThreeBody.SitnikovSize.TrackProductTime
import ThreeBody.SitnikovSize.EdgeTrackGoal

/-!
Sharp physical discrepancy for targets that increase on both sides
at a positive rate up to bounded error. The logarithmic cylinder
condition applies to the parameters, with no regularity of selection.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackProduct
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking TrackCost
open scoped ENNReal

variable {E G : Set ℝ} {a b c C : ℝ} {F : Target}

theorem Product.missing (h : Product F E G c a) (hc : 0 < C)
    (hu : ∀ᶠ T in atTop, deviation F E G T ≤ C*LogTrack.scale T) :
    ∀ᶠ T in atTop, c*a/C*LogTrack.scale T ≤ occupation (E ∪ G)ᶜ T := by
  filter_upwards [h,peak_bound hc hu,eventually_gt_atTop (0:ℝ)] with T ht hp ht0
  have hh := ht.trans (mul_le_mul_of_nonneg_right hp (occ_nonneg _ _))
  apply le_of_mul_le_mul_left _ (mul_pos hc (TrackCost.scale_pos ht0))
  rw [← TrackCost.scale_sq ht0.le] at hh
  refine le_trans (le_of_eq ?_) hh
  field_simp

theorem Product.record (h : Product F E G c a) (hc : 0 < c) (ha : 0 < a)
    (hu : LogTrack.Follows E F) (hv : LogTrack.Follows G F.flip) :
    EdgeTrack.Record (.general F) E G := by
  refine ⟨hu,hv,?_⟩
  obtain ⟨A,hA,h₁⟩ := hu
  obtain ⟨B,hB,h₂⟩ := hv
  have hC : 0 < A+B+1 := by positivity
  refine ⟨c*a/(A+B+1),by positivity,h.missing hC ?_⟩
  filter_upwards [h₁,h₂] with t ht ht'
  have ht0 : 0 ≤ LogTrack.scale t := Real.sqrt_nonneg _
  exact max_le (ht.trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) ht0))
    (ht'.trans (mul_le_mul_of_nonneg_right (by linarith only [hA]) ht0))

theorem Product.frequently (h : Product F E G c a) (hc : 0 < c) (ha : 0 < a)
    (hd : Disjoint E G) (he : MeasurableSet E) (hg : MeasurableSet G) :
    ∃ᶠ T in atTop, √(c*a)/2*LogTrack.scale T ≤ deviation F E G T := by
  let C := √(c*a)/2
  have hC : 0 < C := by unfold C; positivity
  by_contra! hcon
  have hu : ∀ᶠ T in atTop, deviation F E G T ≤ C*LogTrack.scale T :=
    hcon.mono fun _ ht => ht.le
  obtain ⟨T,ht,hu',ht0⟩ := ((h.missing hC hu).and
    (hu.and (eventually_gt_atTop (0:ℝ)))).exists
  have hh : c*a/C ≤ 2*C := by
    apply le_of_mul_le_mul_right _ (TrackCost.scale_pos ht0)
    linarith only [ht,hu',loss_le F hd he hg ht0.le]
  have hx := (div_le_iff₀ hC).mp hh
  unfold C at hx
  linarith only [hx,Real.sq_sqrt (mul_pos hc ha).le,mul_pos hc ha]

variable {S : System} {R W H V : ℝ} {p : Start} {i : ℕ → ℕ}

lemma direct (tr : Tracks S R W p i) : Tail S R W p 0 i :=
  ⟨fun n => (tr n).1,by simpa only [Function.iterate_zero_apply] using tr⟩

lemma after_entry (hr : Returns S.Z p) (tr : Tracks S R W (S.land p) i) :
    Tail S R W p 1 i :=
  ⟨returns_all hr tr,by simpa only [Function.iterate_one] using tr⟩

/-- Almost every parameter works for every realization of its word,
after any finite prefix, and for all interior targets simultaneously. -/
theorem paid_product {X : Type} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    {k : X → ℕ → ℕ} {u : ℝ} {B : ℝ≥0∞}
    (w : Window S R W) (hH : 0 < H) (hV : 0 < V)
    (hu : 1 < u) (hB : B ≠ ⊤) (hp : Pays μ A k u B) :
    ∃ c > 0, ∀ᵐ x ∂μ, x ∈ A → ∀ (p : Start) (r : ℕ), Tail S R W p r (k x) →
      ∀ (F : Target) (a b : ℝ), Interior F a b →
        Product F (sector S p 1 H V) (sector S p (-1) H V) c a := by
  obtain ⟨L,hL,h⟩ := hp.bounded hu hB
  have hc := coefficient_pos (separation_pos S hH hV) hL (add_pos_of_pos_of_nonneg w.R_pos w.W_nonneg)
  refine ⟨_,hc,?_⟩
  filter_upwards [h] with x hx
  intro ha p r ht F a b hi
  exact ht.product w hH hV hL (hx ha) hi

end ThreeBody.SitnikovSize.TrackProduct

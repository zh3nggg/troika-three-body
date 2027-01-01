import ThreeBody.SitnikovSize.TrackCostPassage
import ThreeBody.SitnikovSize.TrackCostTime
import ThreeBody.SitnikovSize.TrackCostCover

/-!
Physical lower error at actual crossing times for all parameter families
satisfying the stated prefix-mass bound.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackCost
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking LogTrack
open scoped ENNReal

variable {S : System} {R W H V b c L : ℝ} {p : Start} {i : ℕ → ℕ}

lemma arrival_upper (w : Window S R W) (tr : Tracks S R W p i) (n : ℕ) :
    arrival S p n ≤ (R+W)*(∑ j, ((digits i n j:ℝ)+1)) := by
  induction n with
  | zero => simp [arrival_zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [digits,Fin.val_castSucc,Fin.val_last] at ih ⊢
    linarith only [ih,(duration w tr n).2]

lemma arrival_large (w : Window S R W) (tr : Tracks S R W p i) :
    Tendsto (arrival S p) atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
  intro n
  induction n with
  | zero => simp [arrival_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih,(duration w tr n).1,Nat.cast_nonneg (α := ℝ) (i n)]

lemma running {e f : ℕ → ℝ} (hm : Monotone f) (hf : Tendsto f atTop atTop)
    (he : ∀ᶠ n in atTop, e n < f n) :
    ∀ᶠ n in atTop, ∀ j ≤ n, e j ≤ f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  obtain ⟨M,hM⟩ := ((Set.finite_Iic N).image e).bddAbove
  filter_upwards [hf.eventually (eventually_ge_atTop M)] with n hn
  intro j hj
  rcases le_total N j with h|h
  · exact (hN j h).le.trans (hm hj)
  · exact (hM ⟨j,h,rfl⟩).trans hn

lemma scale_grows (w : Window S R W) (tr : Tracks S R W p i) (hc : 0 < c) :
    Monotone (fun n => c*LogTrack.scale (arrival S p n)) ∧
    Tendsto (fun n => c*LogTrack.scale (arrival S p n)) atTop atTop := by
  have hr := fun k => (tr k).1
  have ht := arrival_nonneg hr
  constructor
  · intro j k hj
    have hu := arrival_mono hr hj
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hu (ell_mono (ht j) hu)
      (zero_le_one.trans (ell_ge (ht j))) (ht k))) hc.le
  · refine Tendsto.const_mul_atTop hc ?_
    rw [tendsto_atTop]
    intro B
    filter_upwards [(arrival_large w tr).eventually (eventually_ge_atTop (B^2))] with n hn
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    change B^2 ≤ LogTrack.scale (arrival S p n) ^ 2
    rw [scale_sq (ht n)]
    exact hn.trans (le_mul_of_one_le_right (ht n) (ell_ge (ht n)))

lemma many_or_long (w : Window S R W) (tr : Tracks S R W p i)
    (hH : 0 < H) (hV : 0 < V) (hb : 0 < b) (n : ℕ)
    (he : ∀ j ≤ n, err S p H V (arrival S p j) ≤
      (separation S H V*b/4)*LogTrack.scale (arrival S p n)) :
    (n:ℝ) ≤ b*LogTrack.scale (arrival S p n) ∧
      ∀ j, (digits i n j:ℝ)+1 ≤ b*LogTrack.scale (arrival S p n) := by
  have hd := separation_pos S hH hV
  have hr := fun k => (tr k).1
  have hm : 0 ≤ LogTrack.scale (arrival S p n) := Real.sqrt_nonneg _
  constructor
  · apply le_of_mul_le_mul_right _ hd
    linarith only [crossing_loss w tr hH hV n,he n le_rfl,mul_nonneg (mul_pos hd hb).le hm]
  · intro j
    have hδ : separation S H V ≤ 1 := min_le_left _ _
    change (i j:ℝ)+1 ≤ _
    have hl := flight_length (V := V) hr hH j
    have hs := mul_le_mul_of_nonneg_right hδ (mul_nonneg hb.le hm)
    linarith only [hl,(duration w tr j).1,hs,he j j.isLt.le,he (j.val+1) j.isLt]

theorem crossing_obstruction (w : Window S R W) (hH : 0 < H) (hV : 0 < V)
    (hL : 0 < L) :
    ∃ c > 0, ∀ (p : Start) (i : ℕ → ℕ), Tracks S R W p i →
    (∀ᶠ n in atTop, load (digits i n) < L*n) →
    ∃ᶠ n in atTop, c*LogTrack.scale (arrival S p n) ≤ err S p H V (arrival S p n) := by
  obtain ⟨b,hb,hb'⟩ := obstruction (add_pos_of_pos_of_nonneg w.R_pos w.W_nonneg) hL
  let c := separation S H V*b/4
  have hc : 0 < c := by have := separation_pos S hH hV; unfold c; positivity
  refine ⟨c,hc,fun p i tr hi => ?_⟩
  by_contra! hcon
  obtain ⟨hm,ht⟩ := scale_grows w tr hc
  obtain ⟨n,hn,hu,hl⟩ := ((running hm ht hcon).and
    (((arrival_large w tr).eventually hb').and hi)).exists
  obtain ⟨ha,hd⟩ := many_or_long w tr hH hV hb n hn
  exact hl.not_ge (hu n (digits i n) (arrival_upper w tr n) ha hd).le

theorem balanced_obstruction {X : Type} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    {k : X → ℕ → ℕ} {a : ℝ} {C : ℝ≥0∞}
    (w : Window S R W) (hH : 0 < H) (hV : 0 < V)
    (ha : 1 < a) (hC : C ≠ ∞) (h : Pays μ A k a C) :
    ∃ c > 0, ∀ᵐ x ∂μ, x ∈ A → ∀ p : Start, Tracks S R W p (k x) →
      ∃ᶠ n in atTop, c*LogTrack.scale (arrival S p n) ≤ err S p H V (arrival S p n) := by
  obtain ⟨L,hL,hh⟩ := h.bounded ha hC
  obtain ⟨c,hc,hu⟩ := crossing_obstruction w hH hV hL
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with x hx
  exact fun ha p tr => hu p _ tr (hx ha)

end ThreeBody.SitnikovSize.TrackCost

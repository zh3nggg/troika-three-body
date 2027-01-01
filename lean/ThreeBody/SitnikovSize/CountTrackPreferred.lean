import ThreeBody.SitnikovSize.CountTrackUpper
import ThreeBody.SitnikovSize.RareDigitBlockPreferred
import ThreeBody.SitnikovSize.RareDigitSigned

/-!
The uniform count estimate and the bounded negative flights imply
the preferred-end deficit bound at all real cutoffs.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight RareDigit

variable {F : Request} {S : System} {R W s : ℝ} {p : Start} {x : UnitI} {c : ℤ}

lemma phase_cost (hr : All S p) (hh : Phase S p F c 1) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, (n:ℝ)+1 ≤ B*gauge (arrival S p n) := by
  let B := |F 0| + |(c:ℝ)| + 3 + 2*F.high
  have hF := F.high_pos
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [hh 1 one_pos,hr.arrival_large.eventually (eventually_gt_atTop 1),
    (clock_large.comp hr.arrival_large).eventually (eventually_ge_atTop (0:ℝ))]
    with n hn ht h₀
  let t := arrival S p n
  have hg := RareFlight.gauge_ge (zero_le_one.trans ht.le)
  have he := log_vs_gauge ht.le ht (by linarith only [ht])
  change clock t ≤ gauge t+1 at he
  have ha := (F.slope (show 0 ≤ clock t from h₀)).2
  have hb : (n:ℝ)+1 ≤ |F 0| + |(c:ℝ)| + 3 + 2*F.high*gauge t := by
    linarith only [ha,hn.1,le_abs_self (F 0),le_abs_self (c:ℝ),
      mul_le_mul_of_nonneg_left he hF.le,mul_le_mul_of_nonneg_left hg hF.le]
  unfold B
  exact hb.trans (by
    linarith only [le_mul_of_one_le_right
      (show 0 ≤ |F 0| + |(c:ℝ)| + 3 by positivity) hg])

lemma start_preferred (w : Window S R W) {G : Grid F true w.A s} (P : Plan G)
    (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) (P.schedule.code x))
    (H : ℝ) {V : ℝ} (hV : 0 < V) :
    RareDigit.Block.loss (sector S p 1 H V) := by
  have hr : All S p := Tracking.returns_all hp tr
  let m := size (G.r 0)
  let D := debit S m R W H V
  have hD : 0 < D := by
    have := w.R_pos
    have := w.W_nonneg
    have := discard_pos S H V
    unfold D debit
    positivity
  let E := sector S p 1 H V
  let f (k : ℕ) := pairs S p k-occupation E (pairs S p k)
  have hg (k : ℕ) : f (k+1) ≤ f k + D :=
    RareDigit.Block.pair_debit w hp (P.short x) tr H hV k
  have hl := phase w P hp tr
  obtain ⟨B,hB,hb⟩ := phase_cost hr hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  have h₀ : 0 ≤ pairs S p 0 := arrival_nonneg hr _
  refine ⟨pairs S p 0 + B*D,by positivity,?_⟩
  filter_upwards [hr.bracket N] with T ht
  obtain ⟨n,hn,hu,hh⟩ := ht
  have hT : T ≤ pairs S p (n+1) := hh.le.trans (arrival_mono hr (show n+1 ≤ 2*(n+1)+1 by omega))
  have hs := (Tracking.occupation_step E (sector_measurable _ _ _ _ _) hT).2
  have ha := RareDigit.Block.add_losses hg 0 (n+1)
  rw [zero_add,Nat.cast_succ] at ha
  have hm := (hN n hn).trans (mul_le_mul_of_nonneg_left
    (gauge_mono (arrival_nonneg hr _) hu) hB.le)
  have h₁ := le_mul_of_one_le_right h₀ (RareFlight.gauge_ge ((arrival_nonneg hr n).trans hu))
  unfold f at ha
  change T-occupation E T ≤ _
  linarith only [hs,ha,occ_nonneg E (pairs S p 0),mul_le_mul_of_nonneg_right hm hD.le,h₁]

theorem preferred_end (w : Window S R W) {G : Grid F true w.A s} (P : Plan G)
    (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) (P.schedule.code x)) (d : ℝ) :
    preferred S d (S.stateAt d p) := by
  intro H _ V hV
  exact (start_preferred w P hp tr H hV).translated (forward_region S d p 1 H V)

end ThreeBody.SitnikovSize.CountTrack

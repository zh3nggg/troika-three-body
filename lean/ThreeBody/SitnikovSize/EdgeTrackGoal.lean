import ThreeBody.SitnikovSize.EdgeTrackAccuracy
import ThreeBody.SitnikovSize.LogTrackTheorem

/-!
Two physical error scales. A general cumulative target uses the square
root of T times a logarithm. A single preferred end uses a logarithm.
In both cases we also bound the time outside both sectors from below.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.EdgeTrack
open Real Set Filter Topology MeasureTheory Neighbour Tracking

inductive Goal where
  | general (F : Target)
  | endpoint (positive : Bool)

def Goal.request : Goal → ℝ → ℝ
  | .general F => F
  | .endpoint b => fun t => if b then t else 0

def Goal.gauge : Goal → ℝ → ℝ
  | .general _ => LogTrack.scale
  | .endpoint _ => LogTrack.ell

def Goal.flip : Goal → Goal
  | .general F => .general F.flip
  | .endpoint b => .endpoint (!b)

@[simp] lemma Goal.flip_flip (Q : Goal) : Q.flip.flip = Q := by
  cases Q <;> simp [Goal.flip]

@[simp] lemma Goal.gauge_flip (Q : Goal) : Q.flip.gauge = Q.gauge := by
  cases Q <;> rfl

lemma Goal.complement (Q : Goal) (t : ℝ) : Q.flip.request t = t-Q.request t := by
  cases Q with
  | general F => rfl
  | endpoint b => cases b <;> simp [Goal.request,Goal.flip]

lemma Goal.grows (Q : Goal) : Tendsto Q.gauge atTop atTop := by
  cases Q with
  | general F =>
    rw [tendsto_atTop]
    intro B
    filter_upwards [eventually_ge_atTop (B^2)] with t ht
    have ht' := (sq_nonneg _).trans ht
    apply le_of_sq_le_sq _ (show 0 ≤ LogTrack.scale t from Real.sqrt_nonneg _)
    rw [LogTrack.scale,Real.sq_sqrt (mul_nonneg ht' (zero_le_one.trans (LogTrack.ell_ge ht')))]
    exact ht.trans (le_mul_of_one_le_right ht' (LogTrack.ell_ge ht'))
  | endpoint b =>
    refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change Real.log t ≤ 1+Real.log (t+1)
    linarith only [Real.log_le_log ht (show t ≤ t+1 by linarith)]

def Upper (Q : Goal) (E : Set ℝ) : Prop :=
  ∃ D ≥ 0, ∀ᶠ t : ℝ in atTop, |occupation E t-Q.request t| ≤ D*Q.gauge t

def Record (Q : Goal) (E G : Set ℝ) : Prop :=
  Upper Q E ∧ Upper Q.flip G ∧
  ∃ c > 0, ∀ᶠ t : ℝ in atTop, c*Q.gauge t ≤ occupation (E ∪ G)ᶜ t

variable {Q : Goal} {E G E' G' : Set ℝ} {a : ℝ}

lemma Record.flip (h : Record Q E G) : Record Q.flip G E := by
  refine ⟨h.2.1,by simpa using h.1,?_⟩
  rw [Goal.gauge_flip,union_comm]
  exact h.2.2

lemma Upper.translate (h : Upper Q E) (he : ∀ t, t ∈ E' ↔ a+t ∈ E) : Upper Q E' := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*|a|+C,by positivity,?_⟩
  filter_upwards [h,Q.grows.eventually (eventually_ge_atTop 1)] with t ht h₁
  have hh := abs_le.mp (occ_translated he t)
  have he' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*|a| by positivity)
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [ht.1,ht.2,hh.1,hh.2,he']

lemma Record.translate (h : Record Q E G)
    (he : ∀ t, t ∈ E' ↔ a+t ∈ E) (hg : ∀ t, t ∈ G' ↔ a+t ∈ G) :
    Record Q E' G' := by
  refine ⟨h.1.translate he,h.2.1.translate hg,?_⟩
  obtain ⟨c,hc,h⟩ := h.2.2
  have hh (t : ℝ) : t ∈ (E' ∪ G')ᶜ ↔ a+t ∈ (E ∪ G)ᶜ := by
    simp only [mem_compl_iff,mem_union,he,hg]
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h,Q.grows.eventually (eventually_ge_atTop (4*|a|/c))] with t ht ha
  have he' := (div_le_iff₀ hc).mp ha
  linarith only [ht,he',(abs_le.mp (occ_translated hh t)).1]

lemma Record.estimates (h : Record Q E G)
    (hd : Disjoint E G) (he : MeasurableSet E) (hg : MeasurableSet G) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ t : ℝ in atTop,
      c*Q.gauge t ≤ t-occupation E t-occupation G t ∧
      t-occupation E t-occupation G t ≤ 2*max |occupation E t-Q.request t|
        |occupation G t-(t-Q.request t)| ∧
      max |occupation E t-Q.request t| |occupation G t-(t-Q.request t)| ≤ C*Q.gauge t := by
  obtain ⟨⟨A,hA,h₁⟩,⟨B,hB,h₂⟩,c,hc,h₃⟩ := h
  refine ⟨c,hc,A+B+1,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,eventually_ge_atTop (0:ℝ),
    Q.grows.eventually (eventually_ge_atTop 0)] with t ha hb hl ht hq
  rw [Goal.complement,Goal.gauge_flip] at hb
  refine ⟨by linarith only [hl,total_time hd he hg ht],?_,max_le ?_ ?_⟩
  · have hh := le_max_left |occupation E t-Q.request t| |occupation G t-(t-Q.request t)|
    have hk := le_max_right |occupation E t-Q.request t| |occupation G t-(t-Q.request t)|
    linarith only [(abs_le.mp hh).1,(abs_le.mp hk).1]
  · exact ha.trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) hq)
  · exact hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hA]) hq)

lemma endpoint_record (he : Preferred E) (hl : Central E G)
    (hd : Disjoint E G) (hg : MeasurableSet G) :
    Record (.endpoint true) E G := by
  obtain ⟨C,hC,h⟩ := he
  refine ⟨⟨C,hC.le,?_⟩,⟨C,hC.le,?_⟩,hl⟩
  · filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t hh ht
    change |occupation E t-t| ≤ C*LogTrack.ell t
    rw [abs_of_nonpos (sub_nonpos.mpr (occupation_le E ht))]
    unfold miss at hh
    linarith only [hh]
  · filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t hh ht
    change |occupation G t-0| ≤ C*LogTrack.ell t
    rw [sub_zero,abs_of_nonneg (occ_nonneg G t)]
    unfold miss at hh
    linarith only [hh,occ_pair hd hg ht]

end ThreeBody.SitnikovSize.EdgeTrack

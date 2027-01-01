import ThreeBody.SitnikovSize.RareDigitRate
import ThreeBody.SitnikovSize.TrackingTarget

/-!
The preferred sector loses only a bounded time per pair. Bracket each
real observation time between two completed pairs, then translate from
a launch to the prescribed absolute observation date.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking RareFlight

variable {b m : ℕ} {D A R W H V : ℝ} {S : System} {p : Start} {x : UnitI}

lemma gap_bound {t : ℕ → ℝ} {E : Set ℝ} (he : MeasurableSet E)
    (hb : 2 ≤ b) (hm : 3 ≤ m) (ht : 0 ≤ t 0) (hd : 0 < D)
    (hl : ∀ k, (radix m b (k+1):ℝ) ≤ t (k+1))
    (hu : ∀ k, t (k+1)-occupation E (t (k+1)) ≤ t k-occupation E (t k)+D) :
    ∃ C > 0, ∀ᶠ T : ℝ in atTop, T-occupation E T ≤ C*gauge T := by
  have hb' := log_pos_of_base hb
  have he' (k : ℕ) : t k-occupation E (t k) ≤ t 0+(k:ℝ)*D := by
    induction k with
    | zero => simp only [Nat.cast_zero,zero_mul,add_zero]; linarith only [occ_nonneg E (t 0)]
    | succ k ih => rw [Nat.cast_succ]; linarith only [hu k,ih]
  refine ⟨t 0 + (1/log b+1)*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (t 1),eventually_ge_atTop (0:ℝ)] with T ht₁ hT
  have hex : ∃ k : ℕ, T < t (k+1) := by
    obtain ⟨j,hj⟩ := exists_nat_gt T
    have hh : (j:ℝ) ≤ radix m b (j+1) :=
      by exact_mod_cast (Nat.le_succ j).trans (radix_index hb (by omega : 2 ≤ m) (j+1))
    exact ⟨j,hj.trans_le (hh.trans (hl j))⟩
  let k := Nat.find hex
  have hhi : T < t (k+1) := Nat.find_spec hex
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega] at hhi
    exact hhi.not_ge ht₁
  have hlo : ¬T < t (k-1+1) := Nat.find_min hex (show k-1 < k by omega)
  have hh := hl (k-1)
  rw [Nat.sub_add_cancel hk] at hlo hh
  have hl₁ := radix_clock hm hb (hh.trans (not_lt.mp hlo))
  have hl₂ : (k:ℝ) ≤ 1/log b*gauge T := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hb']
    exact hl₁
  have hl₃ : (k:ℝ)+1 ≤ (1/log b+1)*gauge T := by
    rw [add_mul,one_mul]
    exact add_le_add hl₂ (gauge_ge hT)
  have hu₁ := he' (k+1)
  rw [Nat.cast_succ] at hu₁
  have hc := (occupation_step E he hhi.le).2
  linarith only [hu₁,hc,mul_le_mul_of_nonneg_right hl₃ hd.le,
    le_mul_of_one_le_right ht (gauge_ge hT)]

def pairs (S : System) (p : Start) (k : ℕ) := arrival S p (2*k+1)
def debit (S : System) (m : ℕ) (R W H V : ℝ) := R*(2*m)+W+2*discard S H V

variable {F : Plan A b true}

lemma pair_debit (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x))
    (H : ℝ) (hV : 0 < V) (k : ℕ) :
    let E := sector S p 1 H V
    pairs S p (k+1)-occupation E (pairs S p (k+1)) ≤
      pairs S p k-occupation E (pairs S p k)+debit S F.m R W H V := by
  let i := 2*k+1
  have hr := returns_all hp tr
  have ht := arrival_step hr i
  have ht' := arrival_step hr (i+1)
  have he : (-1:ℝ)^(i+1) = 1 := by
    exact (show Even (i+1) from ⟨k+1,by unfold i; omega⟩).neg_one_pow
  have ho := occupied_flight hV hr (i+1) he H
  have h₀ := occ_mono (sector S p 1 H V) (arrival_mono hr (Nat.le_succ i))
  have hd := (abs_le.mp (match_duration tr (2*k))).2
  have hs : (F.F.code x (2*k):ℝ)+1 ≤ 2*F.m := by exact_mod_cast F.short rfl k x
  have hf : returnTime S.Z (S.land^[i] p) ≤ R*(2*F.m)+W := by
    unfold Tracking.length at hd
    unfold i
    linarith only [hd,mul_le_mul_of_nonneg_left hs w.R_pos.le]
  have hi : pairs S p (k+1) = arrival S p (i+1+1) := by
    unfold pairs i
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
  dsimp only
  rw [hi]
  change arrival S p (i+1+1)-_ ≤ arrival S p i-occupation _ (arrival S p i)+_
  unfold debit
  linarith only [ht,ht',ho,h₀,hf]

theorem preferred_of_plan (w : Window S R W) (hb : 2 ≤ b) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) (d : ℝ) :
    preferred S d (S.stateAt d p) := by
  intro H _ V hV
  have h₀ : 0 ≤ pairs S p 0 := arrival_nonneg (returns_all hp tr) _
  have hh (k : ℕ) : (radix F.m b (k+1):ℝ) ≤ pairs S p (k+1) := by
    have hi : slot true k + 2 = 2*(k+1)+1 := by simp [slot]; omega
    unfold pairs
    rw [← hi]
    exact slot_time w hp tr k
  have hδ : 0 < debit S F.m R W H V := by
    have := w.R_pos
    have := w.W_nonneg
    have := discard_pos S H V
    unfold debit
    positivity
  obtain ⟨C,hC,h⟩ := gap_bound (sector_measurable S p 1 H V) hb F.low h₀ hδ hh
    (pair_debit w hp tr H hV)
  refine ⟨C+2*|d-p.1.1|,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with T ht hT
  have hh' := (abs_le.mp (occ_translated (forward_region S d p 1 H V) T)).1
  have he := le_mul_of_one_le_right (show 0 ≤ 2*|d-p.1.1| by positivity) (gauge_ge hT)
  linarith only [ht,hh',he]

end ThreeBody.SitnikovSize.RareDigit

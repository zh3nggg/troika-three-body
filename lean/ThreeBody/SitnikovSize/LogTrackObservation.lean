import ThreeBody.SitnikovSize.LogTrackTargets
import ThreeBody.SitnikovSize.TrackingObservation

/-!
Physical observation at arbitrary real endpoints. Nominal block errors
are logarithmic and accumulate at the scale of a single final block.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.LogTrack
open Real Set Filter Topology MeasureTheory Neighbour Tracking

def Follows (E : Set ℝ) (F : Target) : Prop :=
  ∃ D ≥ 0, ∀ᶠ T in atTop, |occupation E T - F T| ≤ D * scale T

variable {E G : Set ℝ} {a D C R L : ℝ} {F : Target} {t : ℕ → ℝ}

lemma translated (h : ∀ t, t ∈ G ↔ a+t ∈ E) (he : Follows E F) : Follows G F := by
  obtain ⟨D,hD,he⟩ := he
  refine ⟨2*|a|+D,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with T ht hT
  have hh : 1 ≤ scale T := by
    have hg := one_le_mul_of_one_le_of_one_le hT (ell_ge (zero_le_one.trans hT))
    simpa [scale] using Real.sqrt_le_sqrt hg
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*|a| by positivity)
  have he' := abs_le.mp (occ_translated h T)
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [hh',ht.1,ht.2,he'.1,he'.2]

lemma follows_lower (F : Target) (hD : 0 ≤ D) (hd : Disjoint E G) (hg : MeasurableSet G)
    (he : ∀ᶠ T in atTop, F T - occupation E T ≤ D*scale T)
    (hf : ∀ᶠ T in atTop, F.flip T - occupation G T ≤ D*scale T) :
    Follows E F := by
  refine ⟨D,hD,?_⟩
  filter_upwards [he,hf,eventually_ge_atTop (0:ℝ)] with T ha hb ht
  rw [Target.flip_apply] at hb
  rw [abs_le]
  constructor <;> linarith only [ha,hb,occ_pair hd hg ht]

lemma nominal_zero (R : ℝ) : nominal R 0 = 0 := by simp [nominal,clock]

lemma nominal_step (R : ℝ) (n : ℕ) :
    nominal R (n+1)-nominal R n = R*pulse n := by
  rw [nominal,nominal,pulse,mul_sub]

lemma tick_bounds (hD : 0 ≤ D) (hC : C ≤ D) (h0 : 0 ≤ t 0) (hD0 : t 0 ≤ D)
    (ht : ∀ k, R*pulse k ≤ t (k+1)-t k ∧ t (k+1)-t k ≤ R*pulse k+C*ell k)
    (k : ℕ) :
    nominal R k ≤ t k ∧ t k ≤ nominal R k+D*budget k := by
  induction k with
  | zero => simpa [nominal_zero,budget,ell] using (And.intro h0 hD0)
  | succ k ih =>
    refine ⟨by linarith only [ih.1,(ht k).1,nominal_step R k],?_⟩
    linarith only [ih.2,(ht k).2,nominal_step R k,mul_le_mul_of_nonneg_left (budget_lo k) hD,
      mul_le_mul_of_nonneg_right hC (ell_pos k).le]

lemma mass_bounds (hD : 0 ≤ D) (hL : 2*L ≤ D)
    (he : ∀ k, increment F R k - 2*L ≤ occupation E (t (k+1)) - occupation E (t k))
    (k : ℕ) : F (nominal R k)-occupation E (t k) ≤ D*budget k := by
  induction k with
  | zero =>
    rw [nominal_zero,F.zero]
    linarith only [occ_nonneg E (t 0),mul_nonneg hD (budget_pos 0).le]
  | succ k ih =>
    have hh := he k
    unfold increment at hh
    linarith only [ih,hh,hL,mul_le_mul_of_nonneg_left ((ell_one k).trans (budget_lo k)) hD]

lemma lower_at_all (hR : 1 ≤ R) (hD : 0 ≤ D) (hm : Monotone t)
    (ht : ∀ k, nominal R k ≤ t k ∧ t k ≤ nominal R k+D*budget k)
    (he : ∀ k, F (nominal R k)-occupation E (t k) ≤ D*budget k) :
    ∀ᶠ T in atTop, F T - occupation E T ≤ 2*(6*R+5*D)*scale T := by
  have hR' := zero_lt_one.trans_le hR
  have hc (k : ℕ) : clock k ≤ nominal R k :=
    le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (ell_pos k).le) hR
  have hq (k : ℕ) : (k:ℝ)^2 ≤ 4*t k := by
    have hh := (le_mul_of_one_le_right (sq_nonneg (k:ℝ)) (ell_one k)).trans
      ((hc k).trans (ht k).1)
    linarith only [hh,sq_nonneg (k:ℝ)]
  filter_upwards [eventually_ge_atTop (t 1),eventually_ge_atTop (1:ℝ)] with T ht1 hT
  obtain ⟨k,hk,hk',_⟩ := index_bound hm hq ((hm (Nat.zero_le 1)).trans ht1) hT
  have hp : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega] at hk'
    exact hk'.not_ge ht1
  have hb := time_scale hp ((hc k).trans ((ht k).1.trans hk))
  have hl := (F.step ((ht k).1.trans hk)).2
  have hu := mul_le_mul_of_nonneg_left (pulse_hi k) hR'.le
  have hd := mul_le_mul_of_nonneg_left (budget_hi k) hD
  have hs := mul_le_mul_of_nonneg_left hb (show 0 ≤ 6*R+5*D by positivity)
  linarith only [hl,he k,occ_mono E hk,hk',(ht (k+1)).2,nominal_step R k,hu,hd,hs]

lemma follows_pair (hR : 1 ≤ R) (hC : 0 ≤ C) (hL : 0 ≤ L) (hm : Monotone t)
    (h0 : 0 ≤ t 0)
    (ht : ∀ k, R*pulse k ≤ t (k+1)-t k ∧ t (k+1)-t k ≤ R*pulse k+C*ell k)
    (hd : Disjoint E G) (me : MeasurableSet E) (mg : MeasurableSet G)
    (he : ∀ k, increment F R k - 2*L ≤ occupation E (t (k+1)) - occupation E (t k))
    (hg : ∀ k, increment F.flip R k - 2*L ≤ occupation G (t (k+1)) - occupation G (t k)) :
    Follows E F ∧ Follows G F.flip := by
  let D := t 0+C+2*L
  have hD : 0 ≤ D := by unfold D; positivity
  have hc : C ≤ D := by unfold D; linarith only [h0,hL]
  have hl : 2*L ≤ D := by unfold D; linarith only [h0,hC]
  have hd0 : t 0 ≤ D := by unfold D; linarith only [hC,hL]
  have hh := tick_bounds hD hc h0 hd0 ht
  have hp := lower_at_all hR hD hm hh (mass_bounds hD hl he)
  have hq := lower_at_all hR hD hm hh (mass_bounds hD hl hg)
  have hr := zero_lt_one.trans_le hR
  exact ⟨follows_lower F (by positivity) hd mg hp hq,
    follows_lower F.flip (by positivity) hd.symm me hq (by simpa using hp)⟩

end ThreeBody.SitnikovSize.LogTrack

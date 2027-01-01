import ThreeBody.SitnikovSize.RareFlightGrowth
import Mathlib.Analysis.PSeries

/-!
A countable limsup cover. The terminal crossing can have any of O(k)
indices and O(k) dates. Another O(k^D) choices record its transverse
coordinate. Each piece pulls back to diameter O(k^(1-D)).
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal

def radius (D : ℕ) (C : ℝ) (k : ℕ) := C*(((k:ℝ)+1)^(1-(D:ℝ)))

lemma radius_eq (D : ℕ) (C : ℝ) (k : ℕ) :
    radius D C k = C*(((k:ℝ)+1)/((k:ℝ)+1)^D) := by
  rw [radius,Real.rpow_sub (by positivity),Real.rpow_one,Real.rpow_natCast]

lemma radius_zero {D : ℕ} (hD : 1 < (D:ℝ)) (C : ℝ) :
    Tendsto (radius D C) atTop (𝓝 0) := by
  have hh : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hD)).comp hh).const_mul C
  unfold radius
  simpa only [mul_zero,neg_sub,Function.comp_def] using ht

lemma radius_anti {D : ℕ} (hD : 1 < (D:ℝ)) {C : ℝ} (hC : 0 ≤ C) :
    Antitone (radius D C) := by
  intro j k h
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _) (sub_nonpos.mpr hD.le)) hC

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : ℕ → Type} [∀ k, Fintype (ι k)] {E : Set X} {d : ℝ≥0} {C : ℝ} {D : ℕ}

lemma cover_sum (C : ℝ) (hC : 0 < C) (A : ℕ) (d : ℝ≥0)
    (he : (D:ℝ)+2+(1-(D:ℝ))*(d:ℝ) < -1) :
    Summable (fun k : ℕ => (A*(k+1)^(D+2):ℕ) * (radius D C k ^ (d:ℝ))) := by
  let e := (D:ℝ)+2+(1-(D:ℝ))*(d:ℝ)
  have hh := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^e) 1).mpr
    (Real.summable_nat_rpow.mpr he)
  apply (hh.mul_left ((A:ℝ)*C^(d:ℝ))).congr
  intro k
  unfold e radius
  push_cast
  rw [Real.rpow_add (by positivity),← show ((D+2:ℕ):ℝ) = (D:ℝ)+2 by push_cast; rfl,
    Real.rpow_natCast,Real.rpow_mul (by positivity),Real.mul_rpow hC.le (by positivity)]
  ring

theorem finite_cover (V : ∀ k, ι k → Set X) (A : ℕ)
    (hcard : ∀ k, Fintype.card (ι k) = A*(k+1)^(D+2))
    (hC : 0 < C) (hD : 1 < (D:ℝ))
    (he : (D:ℝ)+2+(1-(D:ℝ))*(d:ℝ) < -1)
    (hdiam : ∀ᶠ k in atTop, ∀ i, ediam (V k i) ≤ ENNReal.ofReal (radius D C k))
    (hcov : ∀ x ∈ E, ∃ᶠ k in atTop, ∃ i, x ∈ V k i) :
    μH[(d:ℝ)] E ≠ ∞ := by
  let U (n : ℕ) (p : Σ k, ι k) : Set X := if n ≤ p.1 then V p.1 p.2 else ∅
  let r (n : ℕ) := ENNReal.ofReal (radius D C n)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal (radius_zero hD C))
  have hd : ∀ᶠ n in atTop, ∀ p, ediam (U n p) ≤ r n := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hdiam
    filter_upwards [eventually_ge_atTop N] with n hn
    rintro ⟨k,i⟩
    by_cases h : n ≤ k
    · simpa only [U,ite_eq_left h] using
        (hN k (hn.trans h) i).trans (ENNReal.ofReal_le_ofReal (radius_anti hD hC.le h))
    · simp [U,h]
  have hc : ∀ᶠ n in atTop, E ⊆ ⋃ p, U n p := by
    apply Eventually.of_forall
    intro n x hx
    obtain ⟨k,⟨i,hi⟩,hk⟩ := ((hcov x hx).and_eventually (eventually_ge_atTop n)).exists
    exact mem_iUnion.mpr ⟨⟨k,i⟩,by simpa only [U,ite_eq_left hk] using hi⟩
  let f (k : ℕ) := ((A*(k+1)^(D+2):ℕ):ℝ) * (radius D C k ^ (d:ℝ))
  have hs : (∑' k, ENNReal.ofReal (f k)) ≠ ∞ := (cover_sum C hC A d he).tsum_ofReal_ne_top
  apply ne_top_of_le_ne_top hs
  apply le_trans (hausdorffMeasure_le_liminf_tsum _ E r hr U hd hc)
  refine liminf_le_of_le (by isBoundedDefault) ?_
  intro b hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 hdiam
  obtain ⟨n,hn,hNn⟩ := (hb.and (eventually_ge_atTop N)).exists
  apply hn.trans
  rw [tsum_sigma (fun k i => ediam (U n ⟨k,i⟩) ^ (d:ℝ))]
  apply tsum_le_tsum
  intro k
  have hu (i : ι k) : ediam (U n ⟨k,i⟩) ≤ ENNReal.ofReal (radius D C k) := by
    by_cases h : n ≤ k
    · simpa only [U,ite_eq_left h] using hN k (hNn.trans h) i
    · simp [U,h]
  apply le_trans (tsum_le_tsum (fun i => ENNReal.rpow_le_rpow (hu i) d.coe_nonneg))
  have h₀ : 0 ≤ radius D C k := by unfold radius; positivity
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg h₀ d.coe_nonneg]
  change _ ≤ ENNReal.ofReal (f k)
  unfold f
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

end ThreeBody.SitnikovSize.RareFlight

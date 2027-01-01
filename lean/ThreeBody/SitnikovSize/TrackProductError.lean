import ThreeBody.SitnikovSize.TrackProductScalar
import ThreeBody.SitnikovSize.TrackingTarget

/-!
Two-sided lower bounds on target increments, up to a bounded defect.
This includes all linear targets strictly between the endpoints.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackProduct
open Real Set Filter Topology MeasureTheory Neighbour Tracking

def Interior (F : Target) (a b : ℝ) : Prop :=
  a ∈ Ioc (0:ℝ) 1 ∧ 0 ≤ b ∧ ∀ u v : ℝ, 0 ≤ u → u ≤ v →
    a*(v-u)-b ≤ F v-F u ∧ a*(v-u)-b ≤ F.flip v-F.flip u

def deviation (F : Target) (E G : Set ℝ) (t : ℝ) :=
  max |occupation E t-F t| |occupation G t-F.flip t|

def peak (F : Target) (E G : Set ℝ) (T : ℝ) :=
  sSup (deviation F E G '' Icc 0 T)

variable {E G : Set ℝ} {a b T u v C : ℝ} {F : Target}

lemma one_error (F : Target) (E : Set ℝ) (ht : 0 ≤ T) :
    |occupation E T-F T| ≤ T := by
  obtain ⟨hl,hu⟩ := F.step ht
  rw [F.zero] at hl hu
  rw [abs_le]
  constructor <;> linarith only [hl,hu,occ_nonneg E T,occupation_le E ht]

lemma deviation_le (F : Target) (E G : Set ℝ) (ht : 0 ≤ T) :
    deviation F E G T ≤ T := max_le (one_error F E ht) (one_error F.flip G ht)

lemma le_peak (F : Target) (E G : Set ℝ) (hu : 0 ≤ u) (ht : u ≤ T) :
    deviation F E G u ≤ peak F E G T := by
  apply le_csSup _ (show deviation F E G u ∈ deviation F E G '' Icc 0 T from
    ⟨u,⟨hu,ht⟩,rfl⟩)
  refine ⟨T,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact (deviation_le F E G ht.1).trans ht.2

lemma peak_le (ht : 0 ≤ T) (hh : ∀ t : ℝ, 0 ≤ t → t ≤ T → deviation F E G t ≤ C) :
    peak F E G T ≤ C := by
  apply csSup_le
  · exact ⟨_,0,⟨le_rfl,ht⟩,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact hh _ ht.1 ht.2

lemma loss_le (F : Target) (hd : Disjoint E G) (he : MeasurableSet E)
    (hg : MeasurableSet G) (ht : 0 ≤ T) :
    occupation (E ∪ G)ᶜ T ≤ 2*deviation F E G T := by
  have ha : |occupation E T-F T| ≤ deviation F E G T := le_max_left _ _
  have hb : |occupation G T-F.flip T| ≤ deviation F E G T := le_max_right _ _
  rw [Target.flip_apply] at hb
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).1,total_time hd he hg ht]

lemma flight_product (hi : Interior F a b) (hu : 0 ≤ u) (hv : u ≤ v) (ht : v ≤ T)
    (h : occupation E v ≤ occupation E u ∨ occupation G v ≤ occupation G u) :
    a*(v-u) ≤ 2*peak F E G T+b := by
  have h₁ := le_peak F E G hu (hv.trans ht)
  have h₂ := le_peak F E G (hu.trans hv) ht
  unfold deviation at h₁ h₂
  rcases h with h|h
  · linarith only [h,(hi.2.2 u v hu hv).1,(abs_le.mp (max_le_iff.mp h₁).1).2,
      (abs_le.mp (max_le_iff.mp h₂).1).1]
  · linarith only [h,(hi.2.2 u v hu hv).2,(abs_le.mp (max_le_iff.mp h₁).2).2,
      (abs_le.mp (max_le_iff.mp h₂).2).1]

lemma peak_bound (hc : 0 < C)
    (hh : ∀ᶠ t in atTop, deviation F E G t ≤ C*LogTrack.scale t) :
    ∀ᶠ T in atTop, peak F E G T ≤ C*LogTrack.scale T := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 hh
  have hl : Tendsto (fun t => C*LogTrack.scale t) atTop atTop := by
    apply Tendsto.const_mul_atTop hc
    apply tendsto_atTop_mono' atTop _ Real.tendsto_sqrt_atTop
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_right ht (LogTrack.ell_ge ht))
  filter_upwards [hl.eventually (eventually_ge_atTop A),eventually_ge_atTop (0:ℝ)] with T ha ht
  apply peak_le ht
  intro u hu hu'
  rcases le_total A u with h|h
  · exact (hA u h).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul hu' (LogTrack.ell_mono hu hu') (zero_le_one.trans (LogTrack.ell_ge hu)) ht)) hc.le)
  · exact (deviation_le F E G hu).trans (h.trans ha)

lemma linear_interior {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hf : ∀ t, F t = r*t) :
    Interior F (min r (1-r)) 0 := by
  refine ⟨⟨lt_min hr.1 (sub_pos.mpr hr.2),(min_le_left _ _).trans hr.2.le⟩,le_rfl,?_⟩
  intro u v _ hv
  simp only [Target.flip_apply,hf]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (min_le_left r (1-r)) (sub_nonneg.mpr hv)]
  · linarith only [mul_le_mul_of_nonneg_right (min_le_right r (1-r)) (sub_nonneg.mpr hv)]

end ThreeBody.SitnikovSize.TrackProduct

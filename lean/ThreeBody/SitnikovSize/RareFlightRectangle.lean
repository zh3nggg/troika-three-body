import ThreeBody.SitnikovSize.FineTrackLocal

/-!
The endpoint rectangle test. At exponent one a Lipschitz first
coordinate and a uniformly continuous second coordinate suffice to
rule out every countable cover by sets of finite length.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set MeasureTheory MeasureTheory.Measure Metric FineTrack
open ThreeBody ThreeBody.Sitnikov
open scoped ENNReal NNReal

variable {S : System} {U : Set Start} {t : ℝ}

theorem length_obstruction (P : FinePatch S U t 0) :
    NonSigmaFinite 1 (U ∩ S.oscillatory) := by
  let p := Prod.map (fun x : UnitI => x.val) (fun x : UnitI => x.val)
  refine no_cover (d := 1) volume P.point p P.inside ?_ zero_le_one ?_
  · rw [show range p = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 by rw [← unit_range, ← range_prodMap],
      volume_eq_prod, prod_prod, Real.volume_Ico]
    simp
  intro C hc
  let B := C*P.length/4
  have hp := P.length_pos
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨R,hR,hk⟩ := P.decode _ hb
  refine ⟨R,hR,?_⟩
  intro E hE i hi
  let r := P.length⁻¹ * (ediam E).toReal ^ (1:ℝ)
  let l := B * (ediam E).toReal ^ (0:ℝ)
  have he (x y : UnitI × UnitI) :
      gap x.1 y.1 ≤ P.length⁻¹ * dist (P.point x) (P.point y) ^ (1:ℝ) := by
    rw [Real.rpow_one,le_inv_mul_iff₀ hp]
    have hh : dist (P.point x).1.1 (P.point y).1.1 ≤ dist (P.point x) (P.point y) := by
      change _ ≤ dist (P.point x).1 (P.point y).1
      rw [Prod.dist_eq]
      exact le_max_left _ _
    rw [P.date,P.date,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,
      abs_mul,abs_of_pos hp] at hh
    exact hh
  have hh : p '' (P.point ⁻¹' E) ⊆ Icc (i.1.val - r) (i.1.val + r) ×ˢ
      Icc (i.2.val - l) (i.2.val + l) := by
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨coordinate_small (p := fun x => x.1.val) zero_le_one (inv_pos.mpr hp).le hR
      (fun x y _ => he x y) hE hi hj,
      coordinate_small (p := fun x => x.2.val) le_rfl hb.le hR hk hE hi hj⟩
  refine (measure_mono hh).trans_eq ?_
  rw [volume_eq_prod,prod_prod,Real.volume_Icc,Real.volume_Icc]
  have hr : 0 ≤ r := by unfold r; positivity
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ i.1.val + r - (i.1.val - r))]
  congr 1
  unfold r l B
  rw [Real.rpow_zero,Real.rpow_one]
  field_simp
  ring

end ThreeBody.SitnikovSize.RareFlight

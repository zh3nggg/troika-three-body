import ThreeBody.SitnikovSize.RareFlightIndex
import ThreeBody.SitnikovSize.RareFlightCover

/-!
Physical Hausdorff upper bounds for sparse long flights. There is no
coding or parameter measure assumption. The previous flight times
need not be close on two trajectories in a common covering set.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory MeasureTheory.Measure Metric
open ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System Neighbour
open scoped ENNReal NNReal

variable {S : System} {B : ℝ} {D J K : ℕ}

lemma cover_diam (h : S.Symmetric) (J K : ℕ) (hD : 1 < (D:ℝ)) :
    ∀ᶠ k in atTop, ∀ i, ediam (cover S B J K D k i) ≤
      ENNReal.ofReal (radius D (distortion S B) k) := by
  filter_upwards [(radius_zero hD (distortion S B)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with k hk
  intro i
  apply ediam_le_of_forall_dist_le
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  have hh : distance S 0 p q ≤ radius D (distortion S B) k := by
    rw [radius_eq]
    exact Tile.close h hp hq
  exact (min_le_iff.mp hh).resolve_left (not_le.mpr hk)

lemma cover_frequent (hJ : 2*B+2 ≤ (J:ℝ)) (hK : 2*spread S < (K:ℝ))
    (x : ℝ × ℝ) (hx : x ∈ S.stateAt 0 '' {p | p ∈ fast S D ∧ |p.1.1| ≤ B}) :
    ∃ᶠ k in atTop, ∃ i, x ∈ cover S B J K D k i := by
  obtain ⟨p,⟨⟨hp,hf⟩,ha⟩,rfl⟩ := hx
  rw [frequently_atTop]
  intro m
  obtain ⟨n,hn,hh⟩ := frequently_atTop.mp hf m
  obtain ⟨k,hk,h⟩ := leap_tile hp ha hJ hK hh
  exact ⟨k,hn.trans hk,h⟩

lemma fast_piece (h : S.Symmetric) (B : ℝ) (hD : 1 < (D:ℝ)) :
    dimH {p | p ∈ fast S D ∧ |p.1.1| ≤ B} ≤ ENNReal.ofReal (1+4/((D:ℝ)-1)) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (2*B+2)
  obtain ⟨K,hK⟩ := exists_nat_gt (2*spread S)
  apply (dimH_stateAt S 0 _).trans
  apply dimH_le
  intro d hd
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hh
  have h₁ := (div_lt_iff₀ (sub_pos.mpr hD)).mp (show 4/((D:ℝ)-1) < (d:ℝ)-1 by
    linarith only [hh])
  have he : (D:ℝ)+2+(1-(D:ℝ))*(d:ℝ) < -1 := by linarith only [h₁]
  exact finite_cover (cover S B J K D) (J*K) (label_card J K D) (distortion_pos S B) hD he
    (cover_diam h J K hD) (cover_frequent hJ hK) hd

theorem fast_bound (h : S.Symmetric) (hD : 1 < (D:ℝ)) :
    dimH (fast S D) ≤ ENNReal.ofReal (1+4/((D:ℝ)-1)) := by
  have hu : fast S D ⊆ ⋃ j : ℕ, {p | p ∈ fast S D ∧ |p.1.1| ≤ (j:ℝ)} := by
    intro p hp
    obtain ⟨j,hj⟩ := exists_nat_ge |p.1.1|
    exact mem_iUnion.mpr ⟨j,hp,hj⟩
  apply (dimH_mono hu).trans
  rw [dimH_iUnion]
  exact iSup_le fun j => fast_piece h j hD

theorem all_bound (h : S.Symmetric) {E : Set Start} (hu : ∀ D, E ⊆ fast S D) :
    dimH E ≤ 1 := by
  apply dimH_le
  intro d hd
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hh
  obtain ⟨D,hD⟩ := exists_nat_gt (4/((d:ℝ)-1)+1)
  have he := sub_pos.mpr hh
  have h₁ : 1 < (D:ℝ) := by linarith only [hD,show 0 < 4/((d:ℝ)-1) by positivity]
  have h₂ := (div_lt_iff₀ he).mp (show 4/((d:ℝ)-1) < (D:ℝ)-1 by linarith only [hD])
  have h₃ : 4/((D:ℝ)-1) < (d:ℝ)-1 := (div_lt_iff₀ (sub_pos.mpr h₁)).mpr
    (by linarith only [h₂])
  have he' : (d:ℝ) ≤ 1+4/((D:ℝ)-1) := by
    have hu' := (le_dimH_of_hausdorffMeasure_eq_top hd).trans
      ((dimH_mono (hu D)).trans (fast_bound h h₁))
    rw [← ENNReal.ofReal_coe_nnreal] at hu'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu'
  linarith only [he',h₃]

theorem giant_bound (h : S.Symmetric) : dimH (giant S) ≤ 1 := by
  apply all_bound h
  rintro D p ⟨hp,hg⟩
  refine ⟨hp,?_⟩
  have hh := hg (3*D) (threshold S * 2^(3*D))
    (mul_pos (threshold_pos S) (by positivity))
  exact hh.mono (fun n hn => by simpa only [leap,mul_pow,← mul_assoc] using hn)

end ThreeBody.SitnikovSize.RareFlight

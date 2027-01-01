import ThreeBody.SitnikovSize.RareFlightMissing
import ThreeBody.SitnikovSize.RareDigitSigned

/-!
The double-logarithmic threshold. At dimensions at least 6/5 we can discard
one small exceptional set, after which even the lower coefficient of
the count is uniform. At frequency zero all cutoffs agree.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking
open scoped ENNReal

def exactEnd (S : System) (d : ℝ) (x : ℝ × ℝ) (a : ℝ) :=
  ∀ H > 0, ∀ V > 0, ∃ C > 0, ∀ᶠ T : ℝ in atTop,
    let L := Real.log (Real.log T)
    L/8 < (count S d x T:ℝ) ∧ (count S d x T:ℝ) ≤ C*L ∧
    charge S H V/16 * L ≤ missing S d x H V T ∧
    missing S d x H V T ≤ T-occupation (region S d x 1 a H V) T ∧
    T-occupation (region S d x 1 a H V) T ≤ C*L

variable {S : System} {d H V a : ℝ} {x : ℝ × ℝ} {U : Set (ℝ × ℝ)}

theorem rare_eq (S : System) (d : ℝ) (hH : 0 < H) (hV : 0 < V) :
    rarePlane S d H V = sparsePlane S d 0 := by
  apply Subset.antisymm (fun _ hx => thin_sub S d ⟨H,hH,V,hV,hx⟩)
  intro x hx
  rw [sparsePlane_eq S d (le_refl 0)] at hx
  have hh := (frequency_le_iff (le_refl 0)).mp hx.2
  have hD := discard_pos S H V
  refine ⟨hx.1,fun ε hε => ?_⟩
  refine ((hh (ε/(6*discard S H V)) (by positivity)).and_eventually
    ((missing_count hx.1 hH hV).and (eventually_gt_atTop (1:ℝ)))).mono ?_
  rintro T ⟨ht,hm,hT⟩
  have he := log_vs_gauge hT.le hT (by linarith only [hT])
  have hg := gauge_ge (zero_le_one.trans hT.le)
  have hc := (le_div_iff₀' (by positivity : 0 < 6*discard S H V)).mp
    (show (count S d x T:ℝ) ≤ ε*Real.log (Real.log T)/(6*discard S H V) by
      rwa [div_mul_eq_mul_div] at ht)
  change missing S d x H V T ≤ _
  linarith only [hc,hm.2,mul_le_mul_of_nonneg_left he hε.le,
    mul_le_mul_of_nonneg_left hg hε.le]

lemma cap_small (h : S.Symmetric) (d : ℝ) :
    dimH (sparsePlane S d (1/8)) < ENNReal.ofReal (6/5) := by
  have hh : exponent 32 < 8 := by
    have hu := Real.log_lt_log (by norm_num : (0:ℝ) < 6*↑(32:ℕ)+2)
      (by norm_num : (6:ℝ)*↑(32:ℕ)+2 < 2^8)
    rw [Real.log_pow] at hu
    unfold exponent
    norm_num at hu ⊢
    linarith only [hu,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (sparse_bound h (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : 1 < ((32:ℕ):ℝ))
    (by linarith only [hh]) d).trans_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 6/5)).mpr (by norm_num)

lemma retain {E B F : Set (ℝ × ℝ)} {b : ℝ≥0∞}
    (he : b ≤ dimH E) (hb : dimH B < b) (hf : ∀ x ∈ E, x ∉ B → x ∈ F) :
    b ≤ dimH F := by
  have hh : E ⊆ B ∪ F := fun x hx => or_iff_not_imp_left.mpr (hf x hx)
  have hu := he.trans (dimH_mono hh)
  rw [dimH_union] at hu
  exact (le_max_iff.mp hu).resolve_left hb.not_ge

lemma missing_le_end (ha : a = 1 ∨ a = -1) (hH : 0 < H) (hV : 0 < V)
    (S : System) (d : ℝ) (x : ℝ × ℝ) {T : ℝ} (ht : 0 ≤ T) :
    missing S d x H V T ≤ T-occupation (region S d x 1 a H V) T := by
  have hh := total_time ((regions_apart S hH hV d x (by norm_num : |(1:ℝ)| = 1)).disjoint
      (separation_pos S hH hV)) (measurable_region _ _ _ _ _ _ _)
      (measurable_region _ _ _ _ _ _ _) ht
  unfold missing
  rcases ha with rfl|rfl
  · linarith only [hh,occ_nonneg (region S d x 1 (-1) H V) T]
  · linarith only [hh,occ_nonneg (region S d x 1 1 H V) T]

lemma outside_cap (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d)
    (he : x ∉ sparsePlane S d (1/8)) :
    ∀ᶠ T : ℝ in atTop, Real.log (Real.log T)/8 < (count S d x T:ℝ) := by
  have hl : 0 ≤ (1/8:ℝ) := by norm_num
  have hh : ¬ Low S d x (1/8) := by
    intro hf
    apply he
    rw [sparsePlane_eq S d hl]
    exact ⟨hx,(frequency_le_iff hl).mpr hf⟩
  unfold Low at hh
  push Not at hh
  obtain ⟨u,hu,hh⟩ := hh
  filter_upwards [hh,(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (0:ℝ))] with T ht hT
  change 0 ≤ Real.log (Real.log T) at hT
  linarith only [ht,mul_le_mul_of_nonneg_right hu.le hT]

lemma precise_end (ha : a = 1 ∨ a = -1)
    (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d)
    (he : x ∉ sparsePlane S d (1/8))
    (hf : ∀ H > 0, ∀ V > 0, RareDigit.Block.loss (region S d x 1 a H V)) :
    exactEnd S d x a := by
  intro H hH V hV
  obtain ⟨C,hC,hh⟩ := hf H hH V hV
  let δ := charge S H V
  have hδ : 0 < δ := charge_pos S hH hV
  refine ⟨max (4*C/δ) (2*C),by positivity,?_⟩
  filter_upwards [hh,missing_count hx hH hV,outside_cap hx he,
    eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 6)]
    with T ht hm hc ht₀ ht₁ ht₂
  let L := Real.log (Real.log T)
  have hL : 6 ≤ L := ht₂
  have hL₀ : 0 ≤ L := by linarith only [hL]
  have hg := gauge_vs_log ht₀ (zero_le_one.trans ht₀) ht₁ (by linarith only [ht₀])
  have hm' := missing_le_end ha hH hV S d x (zero_le_one.trans ht₀)
  have hu : T-occupation (region S d x 1 a H V) T ≤ 2*C*L := by
    linarith only [ht,mul_le_mul_of_nonneg_left hg hC.le,mul_le_mul_of_nonneg_left hL hC.le]
  refine ⟨hc,?_,?_,hm',hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL₀)⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hL₀)
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith only [hm.1,hm',hu]
  · linarith only [hm.1,mul_le_mul_of_nonneg_left hc.le hδ.le]

theorem precise_local (g : S.Gates) (h : S.Symmetric) (d : ℝ) (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (8/5) ≤ dimH (U ∩ {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧
      exactEnd S d x 1}) := by
  refine retain (RareDigit.Block.local_threshold g h d hu hn) ((cap_small h d).trans ?_) ?_
  · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 8/5)).mpr (by norm_num)
  · rintro x ⟨hu,hx,hf⟩ he
    exact ⟨hu,hx,precise_end (Or.inl rfl) hx he hf⟩

end ThreeBody.SitnikovSize.RareFlight

import ThreeBody.SitnikovSize.HistoryThreshold

/-!
A formula for the optimal asymptotic error using only the two most
incompatible observations with the later one at time T. Empty sets of
observations contribute zero.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {D : Data} {η T : ℝ}

def defect (t d T c : ℝ) :=
  max 0 (max (t*d-T*c) (T*c-t*d-(T-t))) / (T+t)

def scores (D : Data) (T : ℝ) :=
  insert (0:ℝ) {v | ∃ c t d, (T,c) ∈ D ∧ (t,d) ∈ D ∧ t ≤ T ∧ v = defect t d T c}

def peak (D : Data) (T : ℝ) := sSup (scores D T)

lemma score_test (hv : valid D) (ht : 0 < T) (hq : 0 ≤ η) :
    (∀ v ∈ scores D T, v ≤ η) ↔
      ∀ c, (T,c) ∈ D → ∀ t d, (t,d) ∈ D → t ≤ T →
        T*c-t*d ∈ Icc (-(η*(T+t))) (T-t+η*(T+t)) := by
  constructor
  · intro h c hc t d hd hst
    have hu := h (defect t d T c) (Or.inr ⟨c,t,d,hc,hd,hst,rfl⟩)
    rw [defect,div_le_iff₀ (add_pos_of_pos_of_nonneg ht (hv _ _ hd).1),
      max_le_iff,max_le_iff] at hu
    constructor <;> linarith only [hu.2.1,hu.2.2]
  · intro h
    rintro v (rfl|⟨c,t,d,hc,hd,hst,rfl⟩)
    · exact hq
    · have hp := add_pos_of_pos_of_nonneg ht (hv _ _ hd).1
      have hh := h c hc t d hd hst
      rw [defect,div_le_iff₀ hp]
      exact max_le (mul_nonneg hq hp.le) (max_le
        (by linarith only [hh.1]) (by linarith only [hh.2]))

lemma half_score (hv : valid D) (ht : 0 < T) : ∀ v ∈ scores D T, v ≤ 1/2 := by
  refine (score_test hv ht (by norm_num : (0:ℝ) ≤ 1/2)).mpr ?_
  intro c hc t d hd hst
  obtain ⟨ht',hd₀,hd₁⟩ := hv _ _ hd
  obtain ⟨_,hc₀,hc₁⟩ := hv _ _ hc
  constructor <;> linarith only [hst,mul_nonneg ht.le hc₀,mul_nonneg ht' hd₀,
    mul_le_of_le_one_right ht.le hc₁,mul_le_of_le_one_right ht' hd₁]

lemma peak_le (hv : valid D) (ht : 0 < T) (hq : 0 ≤ η) :
    peak D T ≤ η ↔
      ∀ c, (T,c) ∈ D → ∀ t d, (t,d) ∈ D → t ≤ T →
        T*c-t*d ∈ Icc (-(η*(T+t))) (T-t+η*(T+t)) := by
  rw [← score_test hv ht hq]
  exact ⟨fun h _ hh => (le_csSup ⟨1/2,fun _ hu => half_score hv ht _ hu⟩ hh).trans h,
    fun h => csSup_le ⟨0,Or.inl rfl⟩ (fun _ hh => h _ hh)⟩

theorem dataCost_formula (hv : valid D) :
    dataCost D = limsup (peak D) atTop := by
  have hu : ∀ᶠ T in atTop, peak D T ≤ 1/2 := by
    filter_upwards [eventually_gt_atTop 0] with T ht
    exact csSup_le ⟨0,Or.inl rfl⟩ (fun _ hh => half_score hv ht _ hh)
  have hl : ∀ᶠ T in atTop, 0 ≤ peak D T := by
    filter_upwards [eventually_gt_atTop 0] with T ht
    exact le_csSup ⟨1/2,fun _ h => half_score hv ht _ h⟩ (Or.inl rfl)
  have hb := isBoundedUnder_of_eventually_le hu
  have hc := (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le
  let L := limsup (peak D) atTop
  have hL : 0 ≤ L := (le_limsup_iff hc hb).mpr fun _ hy =>
    (hl.mono (fun _ h => hy.trans_le h)).frequently
  apply le_antisymm
  · apply (hv.permits_iff hL).mp
    intro ε he
    have he' : L < L+ε/2 := lt_add_of_pos_right _ (half_pos he)
    filter_upwards [eventually_lt_of_limsup_lt he' hb,eventually_gt_atTop 0] with T ht hT
    intro c hx t d hd hst
    have h := (peak_le hv hT (hL.trans he'.le)).mp ht.le c hx t d hd hst
    change T*c-t*d ∈ Icc (-(L*(T+t)+ε*T)) (T-t+(L*(T+t)+ε*T))
    constructor <;> linarith only [h.1,h.2,mul_le_mul_of_nonneg_left hst he.le]
  · apply (limsup_le_iff' hc hb).mpr
    intro y hy
    have hf := (hv.permits_iff hv.cost_range.1).mpr le_rfl
    filter_upwards [hf _ (sub_pos.mpr hy),eventually_gt_atTop 0] with T ht hT
    apply (peak_le hv hT (hv.cost_range.1.trans hy.le)).mpr
    intro c hx t d hd hst
    have h := ht c hx t d hd hst
    constructor <;> linarith only [h.1,h.2,mul_le_mul_of_nonneg_right hy.le (hv _ _ hd).1]

end ThreeBody.SitnikovSize.Twin.Flex

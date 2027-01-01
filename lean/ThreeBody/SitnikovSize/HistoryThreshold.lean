import ThreeBody.SitnikovSize.HistoryEnvelope

/-!
The obstruction is sharp at its infimum. For each requested observation
the relevant defect compares it with all earlier requests. The natural
weight for two observations at t and T is t+T.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {D : Data} {η ξ : ℝ} {f : ℝ → ℝ}

def dataCost (D : Data) := sInf {η : ℝ | 0 ≤ η ∧ permits D η}

lemma valid.half (hv : valid D) : permits D (1/2) := by
  intro ε he
  filter_upwards [eventually_gt_atTop 0] with T ht
  intro c hc t d hd hst
  obtain ⟨ht',hd₀,hd₁⟩ := hv _ _ hd
  obtain ⟨_,hc₀,hc₁⟩ := hv _ _ hc
  constructor <;> linarith only [hst,mul_pos he ht,mul_nonneg ht.le hc₀,mul_nonneg ht' hd₀,
    mul_le_of_le_one_right ht.le hc₁,mul_le_of_le_one_right ht' hd₁]

lemma valid.cost_range (hv : valid D) : dataCost D ∈ Icc (0:ℝ) (1/2) := by
  have hh : (1/2:ℝ) ∈ {η : ℝ | 0 ≤ η ∧ permits D η} := ⟨by norm_num,hv.half⟩
  exact ⟨le_csInf ⟨_,hh⟩ fun _ h => h.1,csInf_le ⟨0,fun _ h => h.1⟩ hh⟩

lemma valid.permits_iff (hv : valid D) (hq : 0 ≤ η) : permits D η ↔ dataCost D ≤ η := by
  constructor
  · intro h
    exact csInf_le ⟨0,fun _ hh => hh.1⟩ ⟨hq,h⟩
  · intro h ε he
    have hh : (1/2:ℝ) ∈ {ξ : ℝ | 0 ≤ ξ ∧ permits D ξ} := ⟨by norm_num,hv.half⟩
    obtain ⟨ξ,⟨_,hξ⟩,hl⟩ := exists_lt_of_csInf_lt ⟨_,hh⟩
      (show dataCost D < η+ε/4 by linarith only [h,he])
    filter_upwards [hξ _ (half_pos he),eventually_ge_atTop 0] with T ht hT
    intro c hc t d hd hst
    have hu := ht c hc t d hd hst
    have ht' := (hv _ _ hd).1
    have hq' := mul_le_mul_of_nonneg_right hl.le (add_nonneg hT ht')
    constructor <;> linarith only [hu.1,hu.2,hq',mul_le_mul_of_nonneg_left hst he.le]

lemma permits_of_fit (hv : valid D) (hq : 0 ≤ η) (hf : admissible f) (h : fitsData D η f) :
    permits D η := by
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨U,hu⟩ := eventually_atTop.mp (h _ he')
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop U,eventually_ge_atTop (U/ε),
    hf _ he'] with T ht hU hl hi
  intro c hc t d hd hst
  obtain ⟨ht',hd₀,hd₁⟩ := hv _ _ hd
  obtain ⟨_,hc₀,hc₁⟩ := hv _ _ hc
  rcases le_total t (ε*T) with hs|hs
  · constructor <;> linarith only [hs,mul_nonneg ht.le hc₀,mul_nonneg ht' hd₀,
      mul_nonneg hq (add_nonneg ht.le ht'),mul_le_of_le_one_right ht.le hc₁,
      mul_le_of_le_one_right ht' hd₁]
  have huge : U ≤ t := ((div_le_iff₀' he).mp hl).trans hs
  have ha := abs_lt.mp (hu t huge d hd)
  have hb := abs_lt.mp (hu T hU c hc)
  have hh := hi t ⟨ht',hst⟩
  constructor <;> linarith only [hh.1,hh.2,mul_le_mul_of_nonneg_left hst he.le,
    mul_le_mul_of_nonneg_left ha.1.le ht',mul_le_mul_of_nonneg_left ha.2.le ht',
    mul_le_mul_of_nonneg_left hb.1.le ht.le,mul_le_mul_of_nonneg_left hb.2.le ht.le]

theorem occupied_cost (hv : valid D) (hq : 0 ≤ η) (E : Set ℝ)
    (h : fitsData D η (fun t => occupation E t/t)) : dataCost D ≤ η :=
  (hv.permits_iff hq).mp (permits_of_fit hv hq (occupation_admissible E) h)

end ThreeBody.SitnikovSize.Twin.Flex

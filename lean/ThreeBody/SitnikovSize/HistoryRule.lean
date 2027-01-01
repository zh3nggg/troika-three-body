import ThreeBody.SitnikovSize.TwinBaire

/-!
The obstruction to prescribing an entire asymptotic time fraction.
For A(t) = t f(t) each increment lies in [0,T-t], up to an error o(T)
uniform in t ≤ T. The fraction f itself need not be measurable.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {f : ℝ → ℝ}

abbrev square := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def fractions (f : ℝ → ℝ) := ∀ t, f t ∈ Icc (0:ℝ) 1

def admissible (f : ℝ → ℝ) :=
  ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (0:ℝ) T,
    T*f T-t*f t ∈ Icc (-(ε*T)) (T-t+ε*T)

def slow {X : Type*} [MetricSpace X] (g : ℝ → X) :=
  ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (ε*T) T, dist (g t) (g T) < ε

lemma fractions.flip (hf : fractions f) : fractions (fun t => 1-f t) :=
  fun t => ⟨sub_nonneg.mpr (hf t).2,sub_le_self _ (hf t).1⟩

lemma admissible.flip (h : admissible f) : admissible (fun t => 1-f t) := by
  intro ε he
  filter_upwards [h ε he] with T ht
  intro t hh
  constructor <;> linarith only [(ht t hh).1,(ht t hh).2]

lemma early_bounds (hf : fractions f) (ht : 0 ≤ T) {t : ℝ} (ht' : 0 ≤ t)
    (hu : t ≤ ε*T) : T*f T-t*f t ∈ Icc (-(ε*T)) (T-t+ε*T) := by
  have ha := mul_le_of_le_one_right ht (hf T).2
  have hb := mul_le_of_le_one_right ht' (hf t).2
  constructor <;> linarith only [ha,hb,hu,mul_nonneg ht (hf T).1,mul_nonneg ht' (hf t).1]

lemma slow.admissible (hs : slow f) (hf : fractions f) : admissible f := by
  intro ε he
  filter_upwards [hs ε he,eventually_ge_atTop 0] with T hT ht
  intro t hh
  rcases le_total t (ε*T) with h|h
  · exact early_bounds hf ht hh.1 h
  have hx := hT t ⟨h,hh.2⟩
  rw [Real.dist_eq,abs_lt] at hx
  have hl := sub_nonneg.mpr hh.2
  constructor <;> linarith only [mul_nonneg hl (hf T).1,mul_le_of_le_one_right hl (hf T).2,
    mul_le_mul_of_nonneg_left hx.1.le hh.1,mul_le_mul_of_nonneg_left hx.2.le hh.1,
    mul_le_mul_of_nonneg_left hh.2 he.le]

theorem admissible_of_occupation {E : Set ℝ} (hf : fractions f)
    (h : ∀ ε > 0, ∀ᶠ T in atTop, |occupation E T / T - f T| < ε) : admissible f := by
  intro ε he
  obtain ⟨U,hU⟩ := eventually_atTop.mp (h _ (half_pos he))
  have close (t : ℝ) (ht : 0 < t) (hu : U ≤ t) :
      |occupation E t - t*f t| ≤ (ε/2)*t := by
    have hh := hU t hu
    rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_lt_iff₀ ht] at hh
    exact hh.le
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop U,eventually_ge_atTop (U/ε)]
    with T ht hU' hlarge
  intro t hh
  rcases le_total t (ε*T) with h'|h'
  · exact early_bounds hf ht.le hh.1 h'
  have hu : U ≤ t := ((div_le_iff₀' he).mp hlarge).trans h'
  have ha := abs_le.mp (close t ((mul_pos he ht).trans_le h') hu)
  have hb := abs_le.mp (close T ht hU')
  have htime := occ_shrink E T t
  rw [abs_of_nonneg (sub_nonneg.mpr hh.2)] at htime
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,htime,occ_mono E hh.2,
    mul_le_mul_of_nonneg_left hh.2 he.le]

lemma occupation_admissible (E : Set ℝ) : admissible (fun t => occupation E t/t) := by
  intro ε he
  filter_upwards [eventually_gt_atTop 0] with T ht
  intro t hh
  have hx : t*(occupation E t/t) = occupation E t := by
    by_cases hz : t = 0
    · simp [hz,occupation]
    · exact mul_div_cancel₀ _ hz
  rw [mul_div_cancel₀ _ ht.ne',hx]
  have hu := occ_shrink E T t
  rw [abs_of_nonneg (sub_nonneg.mpr hh.2)] at hu
  constructor <;> linarith only [hu,occ_mono E hh.2,mul_pos he ht]

end ThreeBody.SitnikovSize.Twin.Flex

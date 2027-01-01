import ThreeBody.SitnikovSize.HistoryRule
import ThreeBody.SitnikovSize.FlexDigits

/-!
Project each requested cumulative time onto the interval reachable from
the previous one. At any horizon T the increment obstruction at T alone
bounds the discrepancy of the projected count at every earlier grid point.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {f : ℝ → ℝ}

def tick (R : ℝ) (k : ℕ) := R*(k:ℝ)^3

lemma tick_step (R : ℝ) (k : ℕ) : tick R (k+1) = tick R k + R*pulse k := by
  unfold tick pulse
  rw [Nat.cast_succ]
  ring

def projected (R : ℝ) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => max (projected R f k)
    (min (tick R (k+1) * f (tick R (k+1))) (projected R f k + R*pulse k))

def weights (R : ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  (projected R f (k+1) - projected R f k) / (R*pulse k)

lemma weights_legal (hR : 0 < R) (f : ℝ → ℝ) : legal (weights R f) := by
  intro k
  have hp := mul_pos hR (pulse_pos k)
  simp only [weights,projected,mem_Icc]
  refine ⟨div_nonneg (sub_nonneg.mpr (le_max_left _ _)) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  rw [one_mul,sub_le_iff_le_add,add_comm (R*pulse k)]
  exact max_le (le_add_of_nonneg_right hp.le) (min_le_right _ _)

lemma weights_step (hR : 0 < R) (f : ℝ → ℝ) (k : ℕ) :
    weights R f k * R * pulse k = projected R f (k+1) - projected R f k := by
  rw [weights,mul_assoc,div_mul_cancel₀ _ (mul_pos hR (pulse_pos k)).ne']

lemma projected_bounds (hR : 0 < R) (ht : 0 ≤ T) (hk : tick R k ≤ T)
    (hf : ∀ t ∈ Icc (0:ℝ) T, T*f T-t*f t ∈ Icc (-(ε*T)) (T-t+ε*T)) :
    T*f T - projected R f k ∈ Icc (-(ε*T)) (T-tick R k+ε*T) := by
  induction k with
  | zero => simpa [projected,tick] using hf 0 ⟨le_rfl,ht⟩
  | succ k ih =>
    have hp := mul_pos hR (pulse_pos k)
    have h := ih ((le_add_of_nonneg_right hp.le).trans (by rwa [← tick_step]))
    have h' := hf (tick R (k+1)) ⟨by unfold tick; positivity,hk⟩
    rw [projected]
    constructor
    · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
      exact max_le (by linarith only [h.1])
        (min_le_of_left_le (by linarith only [h'.1]))
    · rw [sub_le_comm]
      apply le_max_of_le_right
      exact le_min (by linarith only [h'.2]) (by linarith only [h.2,tick_step R k])

lemma clock_bounds (hR : 0 < R) (ht : 0 < T) (hk : tick R k ≤ T)
    (hf : ∀ t ∈ Icc (0:ℝ) T, T*f T-t*f t ∈ Icc (-(ε*T)) (T-t+ε*T)) :
    T*f T - projected R f k ≤ T - tick R k + ε*T ∧
    T*(1-f T) - (tick R k - projected R f k) ≤ T - tick R k + ε*T := by
  have h := projected_bounds hR ht.le hk hf
  exact ⟨h.2,by linarith only [h.1]⟩

end ThreeBody.SitnikovSize.Twin.Flex

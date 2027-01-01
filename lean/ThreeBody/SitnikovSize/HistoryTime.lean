import ThreeBody.SitnikovSize.HistoryClip
import ThreeBody.SitnikovSize.FlexFlights

/-!
Physical time from the two complementary flight blocks. The deterministic
upper clock controls every admissible realization of the same family,
including observation times strictly inside an unfinished flight.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {f : ℝ → ℝ}

def upperClock (R B : ℝ) (k : ℕ) := R*(k:ℝ)^3+B*((k:ℝ)+1)^2

lemma clock_gap {B D : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hD : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∃ k, upperClock R B k ≤ T ∧ T-R*(k:ℝ)^3+D*k < ε*T := by
  have hm : Monotone (upperClock R B) := by
    intro k j hj
    unfold upperClock
    gcongr
  have hlo (k : ℕ) : R*(k:ℝ)^3 ≤ upperClock R B k :=
    le_add_of_nonneg_right (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt ((7*R+9*B+D)/(ε*R))
  rw [div_lt_iff₀ (mul_pos he hR)] at hn
  filter_upwards [eventually_ge_atTop (upperClock R B (n+1))] with T ht
  obtain ⟨k,hk,hl,hu⟩ := bracket hR hm hlo ht
  refine ⟨k,hl,?_⟩
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast show 1 ≤ k by omega
  have hk₂ : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [hk₁]
  have h₀ : 0 < (k:ℝ) := zero_lt_one.trans_le hk₁
  have h₁ : 7*R+9*B+D < k*(ε*R) := hn.trans_le
    (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ k by exact_mod_cast (show n ≤ k by omega))
      (mul_pos he hR).le)
  have hc : ((k:ℝ)+1)^3-(k:ℝ)^3 ≤ 7*(k:ℝ)^2 := by linarith only [hk₁,hk₂]
  have hb : ((k:ℝ)+2)^2 ≤ 9*(k:ℝ)^2 := by linarith only [hk₁,hk₂]
  unfold upperClock at hu
  rw [Nat.cast_succ] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hc hR.le,mul_le_mul_of_nonneg_left hb hB,
    mul_le_mul_of_nonneg_left hk₂ hD,mul_lt_mul_of_pos_right h₁ (pow_pos h₀ 2),
    mul_le_mul_of_nonneg_left ((hlo k).trans hl) he.le]

lemma clock_upper {B C : ℝ} {t : ℕ → ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (ht : t 0 ≤ B)
    (hu : ∀ k, t (k+1)-t k ≤ R*pulse k + C*((k:ℝ)+1)) (k : ℕ) :
    t k ≤ upperClock R (B+C) k := by
  induction k with
  | zero =>
    simp only [upperClock,Nat.cast_zero,zero_add,one_pow,zero_pow (by decide : 3 ≠ 0),
      mul_zero,mul_one]
    linarith
  | succ k ih =>
    have hh := hu k
    unfold upperClock at ih ⊢
    unfold pulse at hh
    rw [Nat.cast_succ]
    linarith only [ih,hh,hB,hC,mul_nonneg hB (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg hC (Nat.cast_nonneg (α := ℝ) k)]

lemma achieved {B : ℝ} (win : Window S R W) (hp : Returns S.Z p)
    (tr : follows S R W h N (weights R f) (S.land p))
    (H : ℝ) (hV : 0 < V) (hB : 0 ≤ B) (h₀ : returnTime S.Z p ≤ B)
    (hC : 0 ≤ overhead R W h N) (k : ℕ) :
    let a := checkpoint S p h k
    let loss := 2*discard S H V
    a ≤ upperClock R (B+overhead R W h N) k ∧
    projected R f k - loss*k ≤ occupation (sector S p 1 H V) a ∧
    tick R k - projected R f k - loss*k ≤ occupation (sector S p (-1) H V) a := by
  have hi := pulse_info win hp tr (weights_legal win.R_pos f) H hV
  have h₁ : checkpoint S p h 0 ≤ B := by
    simpa only [checkpoint,offset,arrival_step (tr.returns hp),arrival_zero,zero_add,
      Function.iterate_zero_apply] using h₀
  refine ⟨clock_upper hB hC h₁ (R := R) (fun j => (hi j).2.1) k,?_⟩
  induction k with
  | zero =>
    simp only [projected,tick,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero]
    exact ⟨occ_nonneg _ _,occ_nonneg _ _⟩
  | succ k ih =>
    rw [Nat.cast_succ]
    have hs := weights_step win.R_pos f k
    constructor
    · linarith only [ih.1,(hi k).2.2.1,hs]
    · linarith only [ih.2,(hi k).2.2.2,hs,tick_step R k]

lemma moving_tail (win : Window S R W) (hf : admissible f)
    (h N : ℕ) (H : ℝ) (hV : 0 < V) {B : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ p : Start, Returns S.Z p → returnTime S.Z p ≤ B →
      follows S R W h N (weights R f) (S.land p) →
      f T-ε < occupation (sector S p 1 H V) T / T ∧
      1-f T-ε < occupation (sector S p (-1) H V) T / T := by
  have hC : 0 ≤ overhead R W h N := by
    have := win.R_pos
    have := win.W_nonneg
    unfold overhead
    positivity
  have hD : 0 ≤ 2*discard S H V :=
    mul_nonneg (by norm_num) (discard_pos S H V).le
  filter_upwards [clock_gap win.R_pos (add_nonneg hB hC) hD (half_pos hε),
    hf _ (half_pos hε),eventually_gt_atTop 0] with T hk hf' ht
  obtain ⟨k,hl,hg⟩ := hk
  have hb : tick R k ≤ T := (le_add_of_nonneg_right
    (show 0 ≤ (B+overhead R W h N)*((k:ℝ)+1)^2 by positivity)).trans hl
  obtain ⟨hb₁,hb₂⟩ := clock_bounds win.R_pos ht hb hf'
  intro p hp h₀ tr
  obtain ⟨hu,hu₁,hu₂⟩ := achieved win hp tr H hV hB h₀ hC k
  change T-tick R k+2*discard S H V*k < ε/2*T at hg
  constructor
  · apply (lt_div_iff₀ ht).mpr
    linarith only [hb₁,hg,hu₁.trans (occ_mono _ (hu.trans hl))]
  · apply (lt_div_iff₀ ht).mpr
    linarith only [hb₂,hg,hu₂.trans (occ_mono _ (hu.trans hl))]

end ThreeBody.SitnikovSize.Twin.Flex

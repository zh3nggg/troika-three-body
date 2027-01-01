import ThreeBody.SitnikovSize.SegmentOptimum

/-!
A grid of physical times whose spacing is negligible inside every
sufficiently long requested interval. The levels can grow arbitrarily
slowly. The reserved linear allowance will absorb previous coding costs.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {D : Schedule} {R ε : ℝ} {h N k : ℕ}

def allowance (N m : ℕ) := (10*N+6)*m
def span (N m : ℕ) := m^2+allowance N m

structure Grid (R : ℝ) (h N : ℕ) where
  positive : 0 < R
  level : ℕ → ℕ
  high : ∀ k, h+10*N+7 ≤ level k
  late : Tendsto level atTop atTop

namespace Grid
variable (g : Grid R h N)

lemma pos (k : ℕ) : 0 < g.level k := by have := g.high k; omega

lemma fee (k : ℕ) : allowance N (g.level k) ≤ (g.level k)^2 := by
  rw [allowance,pow_two]
  exact Nat.mul_le_mul_right _ (by have := g.high k; omega)

lemma span_pos (k : ℕ) : 0 < span N (g.level k) :=
  lt_of_lt_of_le (pow_pos (g.pos k) 2) (Nat.le_add_right _ _)

def years : ℕ → ℕ
  | 0 => 0
  | k+1 => years k + span N (g.level k)

def time (k : ℕ) := R*(g.years k:ℝ)

lemma years_pos (k : ℕ) : k ≤ g.years k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [years]
    exact Nat.add_le_add ih (g.span_pos k)

lemma time_zero : g.time 0 = 0 := by simp [time,years]

lemma time_step (k : ℕ) :
    g.time (k+1)-g.time k = R*(span N (g.level k):ℝ) := by
  simp only [time,years,Nat.cast_add]
  ring

lemma time_mono : StrictMono g.time := by
  refine strictMono_nat_of_lt_succ fun i => sub_pos.mp ?_
  rw [g.time_step]
  exact mul_pos g.positive (by exact_mod_cast g.span_pos i)

lemma time_nonneg (k : ℕ) : 0 ≤ g.time k :=
  g.time_zero.ge.trans (g.time_mono.monotone (Nat.zero_le _))

lemma lower (k : ℕ) : R*k ≤ g.time k :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast g.years_pos k) g.positive.le

lemma diverges : Tendsto g.time atTop atTop :=
  tendsto_atTop_mono g.lower (tendsto_natCast_atTop_atTop.const_mul_atTop g.positive)

lemma upper (k : ℕ) : g.time (k+1)-g.time k ≤ 2*R*(g.level k:ℝ)^2 := by
  rw [g.time_step,mul_comm 2 R,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ g.positive.le
  exact_mod_cast show span N (g.level k) ≤ 2*(g.level k)^2 by
    unfold span; have := g.fee k; omega

lemma lower_step (k : ℕ) : R*(g.level k:ℝ)^2 ≤ g.time (k+1)-g.time k := by
  rw [g.time_step]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show (g.level k)^2 ≤ span N (g.level k)
    from Nat.le_add_right _ _)) g.positive.le

def adequate (D : Schedule) :=
  ∀ ε > 0, ∃ L, ∀ p ∈ D, L ≤ p.length → ∀ i, g.time i ≤ p.reach →
    g.time (i+1)-g.time i ≤ ε*p.length

end Grid

lemma proper.grid (hd : proper D) (hR : 0 < R) (h N : ℕ) :
    ∃ g : Grid R h N, g.adequate D := by
  let M := h+10*N+7
  choose U hU using fun j : ℕ => hd (((M+j+1:ℕ):ℝ)^3)
  let T (j : ℕ) := max (U j) (R*j)
  have ex (i : ℕ) : ∃ j, R*i < T j :=
    ⟨i+1,lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (by exact_mod_cast Nat.lt_succ_self i) hR) (le_max_right _ _)⟩
  let f i := Nat.find (ex i)
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    have h₀ : ∀ᶠ i : ℕ in atTop, ∀ n ∈ Iic j, T n ≤ R*i := by
      exact (eventually_all_finite (finite_Iic j)).mpr fun n _ =>
        (tendsto_natCast_atTop_atTop.const_mul_atTop hR).eventually (eventually_ge_atTop _)
    filter_upwards [h₀] with i hi
    by_contra! hji
    exact (Nat.find_spec (ex i)).not_ge (hi _ hji.le)
  let g : Grid R h N :=
    ⟨hR,fun i => M+f i,fun i => Nat.le_add_right _ _,
      tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) hf⟩
  refine ⟨g,fun ε he => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (2*R/ε)
  rw [div_lt_iff₀ he] at hm
  let K := M+m
  refine ⟨2*R*(K:ℝ)^2/ε,fun p hp hl i hi => (g.upper i).trans ?_⟩
  rw [div_le_iff₀' he] at hl
  rcases le_total (g.level i) K with hs|hs
  · exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show (g.level i:ℝ) ≤ K by exact_mod_cast hs) 2)
      (by positivity)).trans hl
  have hm' : (m:ℝ) ≤ g.level i := by
    exact_mod_cast (show m ≤ g.level i from (Nat.le_add_left _ _).trans hs)
  have ha : 0 < m := by
    by_contra! hl'
    have hm₀ : m = 0 := by omega
    rw [hm₀,Nat.cast_zero,zero_mul] at hm
    linarith
  have hb : 0 < f i := by
    change M+m ≤ M+f i at hs
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hu : U n ≤ p.reach := by
    have hl' : n < Nat.find (ex i) := by change n < f i; omega
    have hx : T n ≤ R*i := le_of_not_gt (Nat.find_min (ex i) hl')
    exact (le_max_left _ _).trans (hx.trans ((g.lower i).trans hi))
  have hg : (g.level i:ℝ)^3 ≤ p.length := by
    have heq : g.level i = M+n+1 := by change M+f i = _; omega
    rw [heq]
    exact hU n p hp hu
  exact le_trans (b := ε*(g.level i:ℝ)^3)
    (by linarith only [mul_le_mul_of_nonneg_right (hm.le.trans (mul_le_mul_of_nonneg_right hm' he.le)) (sq_nonneg (g.level i:ℝ))])
    (mul_le_mul_of_nonneg_left hg he.le)

end ThreeBody.SitnikovSize.Twin.Segment

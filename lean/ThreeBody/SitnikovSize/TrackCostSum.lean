import ThreeBody.SitnikovSize.LogTrackClock
import Mathlib.Analysis.PSeries

/-!
A countable-alphabet bound for prefixes whose logarithmic digit averages
are large. It concerns a specified cylinder size, independently of any
diameter estimates for physical sets of orbits.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackCost
open Real Set Filter Topology
open scoped ENNReal

def load {n : ℕ} (u : Fin n → ℕ) := ∑ j, Real.log ((u j:ℝ)+1)
def mass (q r : ℝ) (j : ℕ) := ENNReal.ofReal (exp (-q*Real.log ((j:ℝ)+1)-r))
def total (q r : ℝ) := ∑' j, mass q r j
def charge (q r : ℝ) {n : ℕ} (u : Fin n → ℕ) :=
  ENNReal.ofReal (exp (-q*load u-r*n))

lemma total_finite {q : ℝ} (hq : 1 < q) : total q 0 ≠ ∞ := by
  have hh : Summable (fun n : ℕ => (((n+1:ℕ):ℝ)^(-q))) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(-q)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith only [hq]))
  unfold total mass
  convert hh.tsum_ofReal_ne_top using 1
  apply tsum_congr
  intro n
  rw [Nat.cast_succ,Real.rpow_def_of_pos (by positivity),sub_zero,mul_comm]

lemma total_small {q : ℝ} (hq : 1 < q) :
    ∃ r > 0, total q r ≤ (1/2:ℝ≥0∞) := by
  obtain ⟨c,hc,hh⟩ := ENNReal.exists_nnreal_pos_mul_lt (total_finite hq)
    (show (1/2:ℝ≥0∞) ≠ 0 by norm_num)
  have hc' : 0 < (c:ℝ) := hc
  let r := 1+|Real.log (c:ℝ)|
  have hr : 0 < r := by unfold r; positivity
  have he : exp (-r) ≤ (c:ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hc',Real.log_exp]
    unfold r
    linarith only [neg_abs_le (Real.log (c:ℝ))]
  have hmul : total q r = ENNReal.ofReal (exp (-r))*total q 0 := by
    rw [total,total,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    rw [mass,mass,sub_zero,← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  refine ⟨r,hr,?_⟩
  rw [hmul]
  apply le_trans _ hh.le
  gcongr
  simpa using ENNReal.ofReal_le_ofReal he

lemma charge_cons (q r : ℝ) {n : ℕ} (j : ℕ) (u : Fin n → ℕ) :
    charge q r (Fin.cons j u) = mass q r j * charge q r u := by
  rw [charge,charge,mass,← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add]
  simp only [load,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.cast_succ]
  congr 2
  ring

lemma partition (q r : ℝ) (n : ℕ) :
    (∑' u : Fin n → ℕ, charge q r u) = total q r ^ n := by
  induction n with
  | zero => simp [charge,load]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).tsum_eq,tsum_prod']
    simp only [Fin.consEquiv_apply,charge_cons,ENNReal.tsum_mul_left,ih]
    rw [ENNReal.tsum_mul_right,pow_succ',total]

lemma pressure {p : ℝ} (hp : 1 < p) :
    ∃ L > 0, ∃ q r : ℝ, total q r ≤ (1/2:ℝ≥0∞) ∧
      ∀ n : ℕ, ∀ u : Fin n → ℕ, L*n ≤ load u → charge p 0 u ≤ charge q r u := by
  obtain ⟨q,hq,hp'⟩ := exists_between hp
  obtain ⟨r,hr,ht⟩ := total_small hq
  have ha := sub_pos.mpr hp'
  refine ⟨r/(p-q),div_pos hr ha,q,r,ht,?_⟩
  intro n u hu
  rw [div_mul_eq_mul_div,div_le_iff₀ ha] at hu
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hu]))

end ThreeBody.SitnikovSize.TrackCost

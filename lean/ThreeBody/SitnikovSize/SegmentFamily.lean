import ThreeBody.SitnikovSize.SegmentYears
import ThreeBody.SitnikovSize.SegmentInverse

/-!
Closed timing constraints on the compact pieces. An even fixed prefix
leaves the first long pulse on the positive side of a forward launch.
Only the checkpoint errors and two one-sided pulse bounds will be used
after closure.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {S : System} {R W : ℝ} {h N j k i : ℕ} {u v r : ℕ → ℕ} {p : Start}

lemma stamp_join (u : ℕ → ℕ) (j : ℕ) (v : ℕ → ℕ) (i : ℕ) :
    stamp (join u j v) (j+i) = stamp u j + stamp v i := by
  induction i with
  | zero =>
    simp only [Nat.add_zero,stamp]
    have aux (n) (hn : n ≤ j) : stamp (join u j v) n = stamp u n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [stamp,stamp,ih (by omega)]
        simp only [join,ite_eq_left (show n < j by omega)]
    exact aux _ le_rfl
  | succ i ih =>
    rw [← Nat.add_assoc,stamp,stamp,ih]
    simp only [join,ite_eq_right (show ¬ j+i < j by omega),Nat.add_sub_cancel_left]
    omega

namespace Grid
variable (g : Grid R h N)

def ceiling (i : ℕ) := N+span N (g.level (g.blockOf i))+1

lemma bounded (hv : g.nominal r v) (hr : g.legal r) (i : ℕ) :
    g.adjust v i ≤ g.ceiling i := by
  refine (g.adjust_le _ _).trans ?_
  have hi := hv i
  have h₀ := hr (g.blockOf i)
  simp only [digits] at hi
  unfold ceiling span
  split_ifs at hi
  · have : v i < N := hi
    omega
  · have := hi.2
    omega
  · have := hi.2
    omega

def tolerance (R W : ℝ) (u : ℕ → ℕ) (j : ℕ) :=
  R*((stamp u (2*j):ℝ)+1)+W

def onTime (S : System) (W : ℝ) (u : ℕ → ℕ) (j : ℕ) (r : ℕ → ℕ) (p : Start) :=
  (∀ i, Returns S.Z (S.land^[i] p) ∧
    returnTime S.Z (S.land^[i] p) ≤ R*((join u (2*j) g.ceiling i:ℝ)+1)+W) ∧
  ∀ k, |arrival S p (2*j+g.beginAt k)-g.time k| ≤ tolerance R W u j ∧
    R*(r k:ℝ)-W ≤ returnTime S.Z (S.land^[2*j+g.pair k] p) ∧
    R*((g.level k^2-r k:ℕ):ℝ)-W ≤ returnTime S.Z (S.land^[2*j+g.pair k+1] p)

lemma onTime_of_pinned (ht : Pinned S R W p (join u (2*j) (g.adjust v)))
    (hr : g.legal r) (hv : g.nominal r v) : g.onTime S W u j r p := by
  have hR := g.positive
  constructor
  · intro i
    have hu : join u (2*j) (g.adjust v) i ≤ join u (2*j) g.ceiling i := by
      unfold join
      split
      · exact le_rfl
      · exact g.bounded hv hr _
    have hb : (join u (2*j) (g.adjust v) i:ℝ) ≤ join u (2*j) g.ceiling i := by exact_mod_cast hu
    exact ⟨(ht.1 i).1,by linarith only [(abs_le.mp (ht.1 i).2).2,
      mul_le_mul_of_nonneg_left hb hR.le]⟩
  intro k
  have hp (i : ℕ) : R*(g.adjust v i:ℝ)-W ≤ returnTime S.Z (S.land^[2*j+i] p) := by
    have hh := (abs_le.mp (ht.1 (2*j+i)).2).1
    simp only [join,ite_eq_right (show ¬ 2*j+i < 2*j by omega),Nat.add_sub_cancel_left] at hh
    linarith only [hh,hR]
  obtain ⟨h₁,h₂⟩ := g.adjusted_pulses hr hv k
  refine ⟨?_,(sub_le_sub_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) hR.le) W).trans
    (hp _),(sub_le_sub_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) hR.le) W).trans
    (hp _)⟩
  have hy := ht.2 (2*j+g.beginAt k)
  rw [stamp_join,Nat.cast_add] at hy
  obtain ⟨hl,hu⟩ := g.adjusted_marks hr hv k
  have hl' : (g.years k:ℝ) ≤ stamp (g.adjust v) (g.beginAt k) := by exact_mod_cast hl
  have hu' : (stamp (g.adjust v) (g.beginAt k):ℝ) ≤ (g.years k:ℝ)+1 := by exact_mod_cast hu
  unfold time tolerance
  rw [abs_le] at hy ⊢
  constructor <;> linarith only [hy.1,hy.2,hR,mul_le_mul_of_nonneg_left hl' hR.le,
    mul_le_mul_of_nonneg_left hu' hR.le,
    mul_nonneg hR.le (Nat.cast_nonneg (α := ℝ) (stamp u (2*j)))]

lemma onTime_osc (ht : g.onTime S W u j r p) : p ∈ S.oscillatory := by
  refine ⟨fun i => (ht.1 i).1,?_⟩
  intro T
  rw [frequently_atTop]
  intro m
  obtain ⟨l,hl⟩ := exists_nat_gt ((T+W)/R)
  rw [div_lt_iff₀' g.positive] at hl
  obtain ⟨k,hk,h⟩ := g.split_large r m l
  have hi := hk.trans ((g.increasing.id_le _).trans (g.beginAt_le k))
  rcases h with ha|hb
  · have hc : (l:ℝ) ≤ r k := by exact_mod_cast ha
    exact ⟨2*j+g.pair k,by omega,by linarith only [hl,(ht.2 k).2.1,mul_le_mul_of_nonneg_left hc g.positive.le]⟩
  · have hc : (l:ℝ) ≤ (g.level k^2-r k:ℕ) := by exact_mod_cast hb
    exact ⟨2*j+g.pair k+1,by omega,by linarith only [hl,(ht.2 k).2.2,mul_le_mul_of_nonneg_left hc g.positive.le]⟩

end Grid
end ThreeBody.SitnikovSize.Twin.Segment

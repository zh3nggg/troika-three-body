import ThreeBody.SitnikovSize.KernelRows

/-!
The smoothing lengths go to infinity as slowly as necessary. The
corresponding observation family is proper even if the rows have
widely separated supports.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

structure Scales (w : ℕ → Row) where
  m : ℕ → ℕ
  pos : ∀ n, 0 < m n
  large : Tendsto (fun n => (m n : ℝ)) atTop atTop
  small : ∀ ε > 0, ∀ᶠ n in atTop, (m n:ℝ)*(w n).tv ≤ ε

variable {w : ℕ → Row}

theorem reiter.scales (hw : reiter w) : Nonempty (Scales w) := by
  classical
  let P (n j : ℕ) := ((j:ℝ)+1)^2*(w n).tv ≤ 1
  let m n := Nat.findGreatest (P n) n + 1
  have hp (n) : 0 < m n := Nat.succ_pos _
  have ok (j) : ∀ᶠ n in atTop, P n j := by
    filter_upwards [hw (1/((j:ℝ)+1)^2) (by positivity)] with n hn
    exact (le_div_iff₀' (by positivity : 0 < ((j:ℝ)+1)^2)).mp hn
  have hg : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j,ok j] with n hn hj
    exact Nat.le_succ_of_le (Nat.le_findGreatest (P := P n) hn hj)
  refine ⟨m,hp,hg,fun ε he => ?_⟩
  filter_upwards [hg.eventually (eventually_ge_atTop (1/ε)),ok 0] with n hn h₀
  have h : (m n:ℝ)^2*(w n).tv ≤ 1 := by
    unfold m
    push_cast
    exact Nat.findGreatest_spec (P := P n) (Nat.zero_le n) h₀
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hp n : (0:ℝ) < m n)
  rw [← mul_assoc,← pow_two]
  exact h.trans ((div_le_iff₀ he).mp hn)

def window (k : ℤ) (m : ℕ) : Request := ⟨k,(k:ℝ)+m,0⟩

lemma window_length (k : ℤ) (m : ℕ) : (window k m).length = m := by
  simp [window,Request.length]

namespace Scales
variable (c : Scales w)

def schedule : Segment.Schedule := {p | ∃ n k, k ∈ (w n).J ∧ p = window k (c.m n)}

lemma valid : Segment.valid c.schedule := by
  rintro _ ⟨n,k,hk,rfl⟩
  rw [window_length]
  exact ⟨by exact_mod_cast c.pos n,le_rfl,zero_le_one⟩

lemma proper : Segment.proper c.schedule := by
  classical
  intro L
  obtain ⟨N,hN⟩ := eventually_atTop.mp (c.large.eventually (eventually_ge_atTop L))
  let D (n : ℕ) := (w n).J.image (fun k => (window k (c.m n)).reach)
  obtain ⟨B,hB⟩ := ((Finset.range N).biUnion D).finite_toSet.bddAbove
  refine ⟨B+1,?_⟩
  rintro _ ⟨n,k,hk,rfl⟩ hr
  rw [window_length]
  rcases le_or_gt N n with h|h
  · exact hN n h
  · have hb : (window k (c.m n)).reach ≤ B := hB
      (Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr h,Finset.mem_image_of_mem _ hk⟩)
    linarith only [hb,hr]

end Scales

end ThreeBody.SitnikovSize.Twin.Kernel

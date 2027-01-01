import ThreeBody.SitnikovSize.CountTrackDimension
import ThreeBody.SitnikovSize.CountTrackSeed

/-!
Insert a finite prescribed number of flights before using the inverse
grid. In this way the half-step thresholds align with the absolute
crossing index. A choice of parity selects either physical sign.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour RareFlight

def absolute (S : System) (F : Request) (u : Bool) (d : ℝ) (x : ℝ × ℝ) :=
  Exact F (count S d x) 0 (half u) ∧ (u = true → preferred S d x)

def oriented (b : Bool) (x : ℝ × ℝ) := if b then -x else x

def pad (n : ℕ) (u : ℕ → ℕ) : ℕ → ℕ := prepend^[n] u

variable {S : System} {R W A s d : ℝ} {F : Request} {u b : Bool} {p q : Start}
    {x y : UnitI} {z n : ℕ} {a a' : ℕ → ℕ}

lemma Offset.iterate (hh : Offset S d p z) (hr : p ∈ through S n) :
    Offset S d (S.land^[n] p) (↑(z+n:ℕ)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc,Nat.cast_succ]
    exact (ih (through_mono n.le_succ hr)).step (hr n n.lt_succ_self)

lemma pad_tail (h : Tracks S R W p (pad n a)) : Tracks S R W (S.land^[n] p) a := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rw [pad,Function.iterate_succ_apply'] at h
    exact tail_tracks h

lemma pad_inverse (w : Window S R W) (hs : 0 < s) {C : ℝ} (hC : 0 < C)
    (hp : Tracks S R W p (pad n a)) (hq : Tracks S R W q (pad n a'))
    (hh : gap x y ≤ C * truncated (S.land^[n] p) (S.land^[n] q) ^ s) :
    gap x y ≤ C * (factor w.A 0 ^ s)^n * truncated p q ^ s := by
  induction n generalizing p q with
  | zero => simpa using hh
  | succ n ih =>
    rw [pad,Function.iterate_succ_apply'] at hp hq
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply _ _ q] at hh
    have hc := zero_lt_one.trans_le (factor_ge w.A_ge 0)
    rw [pow_succ,← mul_assoc]
    exact RareDigit.Block.one_prefix w hs (by positivity) hp hq
      (ih (tail_tracks hp) (tail_tracks hq) hh)

structure Calibrated (F : Request) (u : Bool) (A s : ℝ) (z : ℕ) (b : Bool) where
  n : ℕ
  parity : ∃ k : ℕ, n = 2*k+(if b then 1 else 0)
  grid : Grid F u A s
  plan : Plan grid
  balance : intercept u grid.K + ↑(z+n:ℕ) = 0

lemma calibrate (hA : 1 ≤ A) (hs : 0 < s) (hu : s < margin F u) (z : ℕ) (b : Bool) :
    Nonempty (Calibrated F u A s z b) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (grid_late hA hs hu)
  let n : ℕ := 2*M+(if b then 1 else 0)
  obtain ⟨G,hG⟩ := hM (z+n+(if u then 2 else 1)) (by unfold n; split <;> omega)
  obtain ⟨P⟩ := plan G
  refine ⟨⟨n,⟨M,rfl⟩,G,P,?_⟩⟩
  rw [hG]
  cases u <;> simp [intercept]

namespace Calibrated
variable {w : Window S R W} (D : Calibrated F u w.A s z b)

def code (x : UnitI) := pad D.n (D.plan.schedule.code x)

def constant := D.plan.schedule.constant * (factor w.A 0 ^ s)^D.n

lemma constant_pos : 0 < D.constant := by
  have hc := zero_lt_one.trans_le D.plan.schedule.constant_ge
  have hf := zero_lt_one.trans_le (factor_ge w.A_ge 0)
  unfold constant
  positivity

lemma inverse (hs : 0 < s) (hp : Tracks S R W p (D.code x)) (hq : Tracks S R W q (D.code y)) :
    gap x y ≤ D.constant * truncated p q ^ s :=
  pad_inverse w hs (zero_lt_one.trans_le D.plan.schedule.constant_ge) hp hq
    (w.inverse_holder hs D.plan.schedule (pad_tail hp) (pad_tail hq))

lemma orientation (h : p ∈ through S D.n) :
    S.stateAt d (S.land^[D.n] p) = oriented b (S.stateAt d p) := by
  obtain ⟨k,hk⟩ := D.parity
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false,add_zero] at hk
    rw [hk] at h ⊢
    exact (state_even d k h).symm
  | true =>
    simp only [ite_true] at hk
    rw [hk] at h ⊢
    rw [Function.iterate_succ_apply',state_even d k (through_mono (Nat.le_succ _) h),
      stateAt_land d (h _ (Nat.lt_succ_self _))]
    simp [oriented]

lemma realize (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) (D.code x)) :
    p ∈ S.oscillatory ∧
    ∀ d, Offset S d p z → absolute S F u d (oriented b (S.stateAt d p)) := by
  have hr : All S p := Tracking.returns_all hp tr
  let q := S.land^[D.n] p
  have hq : Returns S.Z q := hr _
  have ht : Tracks S R W (S.land q) (D.plan.schedule.code x) := by
    change Tracks S R W (S.land (S.land^[D.n] p)) _
    rw [← Function.iterate_succ_apply' S.land D.n p,Function.iterate_succ_apply]
    exact pad_tail tr
  have hqo := (realized w D.plan hq ht).2
  have hth : p ∈ through S D.n := fun i _ => hr i
  refine ⟨oscillatory_of_tail hth hqo,fun d hz => ?_⟩
  rw [← D.orientation hth]
  have hu := (phase w D.plan hq ht).translated hqo.1 (hz.iterate hth)
  rw [D.balance,Int.cast_zero] at hu
  cases u with
  | false => exact ⟨⟨hu,integer_obstruction F _ _⟩,by simp⟩
  | true =>
    have hv := preferred_end w D.plan hq ht d
    exact ⟨⟨hu,paired_obstruction F (osc_state hqo d) (preferred_visits hv) _⟩,fun _ => hv⟩

end Calibrated
end ThreeBody.SitnikovSize.CountTrack

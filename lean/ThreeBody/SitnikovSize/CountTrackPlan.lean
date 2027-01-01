import ThreeBody.SitnikovSize.CountTrackGrid
import ThreeBody.SitnikovSize.RareDigitDimension

/-!
Digit selection for all real inverse rates. Both sides of the digit
interval are needed for accurate placement of each long return.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight RareDigit

structure Plan {F : Request} {u : Bool} {A s : ℝ} (G : Grid F u A s) where
  schedule : Schedule (fun i => factor A i ^ s)
  band : ∀ x n, G.width n ≤ schedule.code x n ∧ schedule.code x n < 2*G.width n

variable {F : Request} {u : Bool} {A s : ℝ} {G : Grid F u A s}

theorem plan (G : Grid F u A s) : Nonempty (Plan G) := by
  let B (n : ℕ) := (size (G.r (level u n)):ℝ)
  have hB (n : ℕ) : 1 ≤ B n := by
    unfold B
    exact_mod_cast (show 1 ≤ size (G.r (level u n)) from (by decide : 1 ≤ 2).trans (size_ge _))
  choose a ha using fun n => range_alphabet _ (G.width_ge n)
  have large (l j : ℕ) : ∃ n ≥ l, ∀ x, j ≤ (a n).digit x := by
    obtain ⟨k,hk,hk'⟩ := (((size_large.comp G.large).eventually
      (eventually_ge_atTop j)).and (eventually_ge_atTop l)).exists
    refine ⟨slot u k,by cases u <;> simp [slot] <;> omega,fun x => ?_⟩
    refine le_trans ?_ (ha _ x).1
    rw [G.slot_eq]
    exact hk.trans (size_mono (G.strict.monotone (Nat.le_succ k)))
  have bound (n : ℕ) (x : UnitI) : factor A ((a n).digit x) ^ s ≤ 1 * B n := by
    rw [one_mul]
    exact (G.costs (ha n x).2).1
  have pay (n : ℕ) (x y : UnitI) (e : (a n).digit x = (a n).digit y) :
      factor A ((a n).digit x) ^ s * B (n+1) * gap x y ≤
        B n * gap ((a n).shift x) ((a n).shift y) := by
    have hu := mul_le_mul_of_nonneg_right (G.costs (ha n x).2).2 (gap_nonneg x y)
    rw [mul_assoc (size (G.r (level u n)):ℝ)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left ((a n).weight x y e) (zero_le_one.trans (hB n)))
  let P : Schedule (fun i => factor A i ^ s) := ⟨B,hB,1,le_rfl,
    fun n => (a n).digit,fun n => (a n).shift,large,bound,fun n => (a n).stretch,pay⟩
  exact ⟨⟨P,fun x n => ha n (P.state x n)⟩⟩

lemma Plan.digit (P : Plan G) (x : UnitI) (k : ℕ) :
    size (G.r (k+1)) ≤ P.schedule.code x (slot u k) ∧
    P.schedule.code x (slot u k) < 2*size (G.r (k+1)) :=
  by simpa only [G.slot_eq] using P.band x (slot u k)

lemma Plan.short {G : Grid F true A s} (P : Plan G) (x : UnitI) (k : ℕ) :
    P.schedule.code x (2*k) < 2*size (G.r 0) :=
  by simpa only [G.width_even] using (P.band x (2*k)).2

def point (u : Bool) (k : ℕ) := slot u k + 2

lemma point_number (u : Bool) (k : ℕ) :
    (point u k:ℝ) = stride u*((k:ℝ)+1)+1 := (slot_bounds u k).2

lemma point_step (u : Bool) (k : ℕ) :
    point u (k+1) = point u k + (if u then 2 else 1) := by
  cases u <;> simp [point,slot]
  omega

lemma point_strict (u : Bool) : StrictMono (point u) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [point_step]
  cases u <;> simp

lemma point_large (u : Bool) : Tendsto (point u) atTop atTop :=
  (point_strict u).tendsto_atTop

end ThreeBody.SitnikovSize.CountTrack

import ThreeBody.SitnikovSize.RareDigitBlockPlan
import ThreeBody.SitnikovSize.RareDigitPreferred

/-!
Between two consecutive block checkpoints there are q pairs. Each pair
loses a bounded amount of physical time outside the preferred sector.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit.Block
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking RareFlight

variable {m : ℕ} {s A R W H V : ℝ} {S : System} {p : Start} {x : UnitI}

lemma pair_debit (w : Window S R W) (hp : Returns S.Z p) {f : ℕ → ℕ} (short : ∀ k, f (2*k) < 2*m)
    (tr : Tracks S R W (S.land p) f)
    (H : ℝ) (hV : 0 < V) (k : ℕ) :
    let E := sector S p 1 H V
    pairs S p (k+1)-occupation E (pairs S p (k+1)) ≤
      pairs S p k-occupation E (pairs S p k)+debit S m R W H V := by
  let i := 2*k+1
  have hr := returns_all hp tr
  have ht := arrival_step hr i
  have ht' := arrival_step hr (i+1)
  have he : (-1:ℝ)^(i+1) = 1 := by
    exact (show Even (i+1) from ⟨k+1,by unfold i; omega⟩).neg_one_pow
  have ho := occupied_flight hV hr (i+1) he H
  have h₀ := occ_mono (sector S p 1 H V) (arrival_mono hr (Nat.le_succ i))
  have hd := (abs_le.mp (match_duration tr (2*k))).2
  have hs : (f (2*k):ℝ)+1 ≤ 2*m := by exact_mod_cast short k
  have hf : returnTime S.Z (S.land^[i] p) ≤ R*(2*m)+W := by
    unfold Tracking.length at hd
    unfold i
    linarith only [hd,mul_le_mul_of_nonneg_left hs w.R_pos.le]
  have hi : pairs S p (k+1) = arrival S p (i+1+1) := by
    unfold pairs i
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
  dsimp only
  rw [hi]
  change arrival S p (i+1+1)-_ ≤ arrival S p i-occupation _ (arrival S p i)+_
  unfold debit
  linarith only [ht,ht',ho,h₀,hf]

lemma add_losses {G : ℕ → ℝ} {D : ℝ} (h : ∀ j, G (j+1) ≤ G j+D) (j r : ℕ) :
    G (j+r) ≤ G j+(r:ℝ)*D := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith only [h (j+r),ih]

variable {F : Plan A s}

def checkTime (F : Plan A s) (S : System) (p : Start) (k : ℕ) :=
  pairs S p (F.q*k+1)

lemma check_time (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) (k : ℕ) :
    (radix F.m 2 k:ℝ) ≤ checkTime F S p k := by
  let i := 2*(F.q*k)+1
  have ha : (radix F.m 2 k:ℝ) ≤ F.F.code x i := by exact_mod_cast F.long k x
  have h₀ : 0 ≤ crossing S p i := arrival_nonneg (returns_all hp tr) _
  have hx : checkTime F S p k = crossing S p (i+1) := by
    unfold checkTime pairs crossing i
    rw [show 2*(F.q*k+1)+1 = 2*(F.q*k)+1+1+1 by omega]
  rw [hx]
  linarith only [ha,h₀,duration_ge w hp tr i]

theorem preferred_of_plan (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) (d : ℝ) :
    preferred S d (S.stateAt d p) := by
  intro H _ V hV
  let G (j : ℕ) := pairs S p j-occupation (sector S p 1 H V) (pairs S p j)
  let D := debit S (F.m^F.q) R W H V
  have hD : 0 < (F.q:ℝ)*D := by
    have := w.R_pos
    have := w.W_nonneg
    have := discard_pos S H V
    have := F.pos
    unfold D debit
    positivity
  have h₀ : 0 ≤ checkTime F S p 0 := arrival_nonneg (returns_all hp tr) _
  have hG (j : ℕ) : G (j+1) ≤ G j+D :=
    pair_debit w hp (fun k => F.short k x) tr H hV j
  have hu (k : ℕ) : G (F.q*(k+1)+1) ≤ G (F.q*k+1)+(F.q:ℝ)*D := by
    rw [show F.q*(k+1)+1=F.q*k+1+F.q by rw [Nat.mul_add,Nat.mul_one]; omega]
    exact add_losses hG _ _
  obtain ⟨C,hC,h⟩ := gap_bound (sector_measurable S p 1 H V) le_rfl F.low h₀ hD
    (fun k => check_time w hp tr (k+1)) hu
  refine ⟨C+2*|d-p.1.1|,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with T ht hT
  have hh' := (abs_le.mp (occ_translated (forward_region S d p 1 H V) T)).1
  have he := le_mul_of_one_le_right (show 0 ≤ 2*|d-p.1.1| by positivity) (gauge_ge hT)
  linarith only [ht,hh',he]

end ThreeBody.SitnikovSize.RareDigit.Block

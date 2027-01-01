import ThreeBody.SitnikovSize.EdgeTrackPlan
import ThreeBody.SitnikovSize.EdgeTrackObservation

/-! One long flight in the selected direction and logarithmically many
ordinary letters before it. Every other flight has uniformly bounded length. -/
noncomputable section
namespace ThreeBody.SitnikovSize.EdgeTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking

def side (T : Bool) : ℝ := if T then 1 else -1

variable {S : System} {R W : ℝ} {p : Start} {P : ℕ → ℝ} {T : Bool}
    {F : Plan P T} {x : UnitI}

/-- End of the initial flight, then the end of each complete block. -/
def checkpoint (S : System) (p : Start) (h k : ℕ) := arrival S p (offset h k+1)

lemma ordinary_time (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) (k : ℕ) :
    arrival S p (lastPair F.h k+1) ≤ checkpoint S p F.h k
      + ordinary F.h k * (R*F.N+W) := by
  have h (n : ℕ) (hn : n ≤ ordinary F.h k) : arrival S p (offset F.h k+n+1) ≤
      checkpoint S p F.h k + n * (R*F.N+W) := by
    induction n with
    | zero => simp [checkpoint]
    | succ n ih =>
      let i := offset F.h k+n
      have hi : i < lastPair F.h k := by unfold i lastPair; omega
      have ha := F.ordinary_bound k i (Nat.le_add_right _ _) hi x
      have hb : (F.F.code x i:ℝ)+1 ≤ F.N := by exact_mod_cast ha
      have hf := (abs_le.mp (match_duration tr i)).2
      unfold Tracking.length at hf
      have hu : returnTime S.Z (S.land^[i+1] p) ≤ R*F.N+W := by
        linarith only [hf,mul_le_mul_of_nonneg_left hb w.R_pos.le]
      change arrival S p (i+1+1) ≤ _
      rw [arrival_step (returns_all hp tr),Nat.cast_succ]
      have h' : arrival S p (i+1) ≤ _ := ih (by omega)
      linarith only [h',hu]
  exact h _ le_rfl

def workCost (R W L : ℝ) (h N : ℕ) := (2*h+4)*(R*N+W)+5*(R+W)+2*L

lemma work_pos (w : Window S R W) {L : ℝ} (hl : 0 < L) (h N : ℕ) :
    0 < workCost R W L h N := by
  have hr := w.R_pos
  have hw := w.W_nonneg
  unfold workCost
  positivity

lemma marked (w : Window S R W) {u j : ℕ} {t : ℝ}
    (hu : j ∈ Icc u (u+1)) (ht : |t-R*((j:ℝ)+1)| ≤ W) :
    (u:ℝ) ≤ t ∧ t ≤ (R+W)*((u:ℝ)+2) := by
  have hh : (u:ℝ) ≤ j := by exact_mod_cast hu.1
  have hk : (j:ℝ) ≤ (u:ℝ)+1 := by exact_mod_cast hu.2
  have hr : 1 ≤ R := by linarith only [w.separated,w.W_nonneg]
  rw [abs_le] at ht
  constructor
  · linarith only [hh,ht.1,w.separated,w.W_nonneg,
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) j)]
  · linarith only [hk,ht.2,mul_le_mul_of_nonneg_left hk w.R_pos.le,w.W_nonneg,
      mul_nonneg w.W_nonneg (Nat.cast_nonneg (α := ℝ) u)]

lemma block_info (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x))
    (H : ℝ) {V : ℝ} (hV : 0 < V) (k : ℕ) :
    let a := checkpoint S p F.h k
    let a' := checkpoint S p F.h (k+1)
    let D := workCost R W (discard S H V) F.h F.N
    let E := sector S p (side T) H V
    (peak k:ℝ) ≤ a' ∧ a'-a ≤ D*peak k ∧ miss E a' - miss E a ≤ D*tick k := by
  let i := lastPair F.h k+1
  let a := checkpoint S p F.h k
  let a' := checkpoint S p F.h (k+1)
  have hr := returns_all hp tr
  have ha : a ≤ arrival S p i := arrival_mono hr (Nat.succ_le_succ (offset_le F.h k))
  have hb : arrival S p i ≤ arrival S p (i+1) := arrival_mono hr (Nat.le_succ i)
  have hc : arrival S p (i+1) ≤ a' := arrival_mono hr (Nat.le_succ (i+1))
  have h₁ := marked w (F.first k x) (match_duration tr (lastPair F.h k))
  have h₂ := marked w (F.second k x) (match_duration tr i)
  have ht₁ := arrival_step hr i
  have ht₂ : a' = arrival S p (i+1) + returnTime S.Z (S.land^[i+1] p) :=
    arrival_step hr (i+1)
  have hR := w.R_pos
  have hW := w.W_nonneg
  have hL := discard_pos S H V
  have hA := add_pos_of_pos_of_nonneg hR hW
  have hx : 0 ≤ R*F.N+W := by positivity
  have hy : 0 ≤ (2*(F.h:ℝ)+4)*(R*F.N+W) := by positivity
  have ho : arrival S p i ≤ a+((2*(F.h:ℝ)+4)*(R*F.N+W))*tick k := by
    have hu := ordinary_time w hp tr k
    linarith only [hu,mul_le_mul_of_nonneg_right (ordinary_hi F.h k) hx]
  have hs : (base (!T) k:ℝ)+(base T k:ℝ) = peak k := by cases T <;> simp [base]
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,h₁.1,h₂.1,ht₁,ht₂,arrival_nonneg hr i]
  · have hh : (tick k:ℝ) ≤ peak k := by exact_mod_cast peak_ge k
    unfold workCost
    linarith only [ho,h₁.2,h₂.2,ht₁,ht₂, mul_le_mul_of_nonneg_left hh hy,
      mul_le_mul_of_nonneg_left (peak_one k) hA.le,
      mul_nonneg hL.le (Nat.cast_nonneg (α := ℝ) (peak k)),
      congrArg (fun z : ℝ => (R+W)*z) hs]
  · have hu := mul_le_mul_of_nonneg_left (tick_one k) hA.le
    have hv := mul_le_mul_of_nonneg_left (tick_one k) hL.le
    cases T
    · have hsign : (-1:ℝ)^i = -1 := by
        unfold i
        rw [pow_succ,(pair_even F.h k).neg_one_pow,one_mul]
      have h := occupied_flight hV hr i hsign H
      simp only [base,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_add] at h₂
      change miss (sector S p (-1) H V) a' - miss (sector S p (-1) H V) a ≤ _
      unfold miss workCost
      linarith only [ho,h,h₂.2,ht₁,ht₂,hu,hv,hA,
        occ_mono (sector S p (-1) H V) ha,occ_mono (sector S p (-1) H V) hc]
    · have hsign : (-1:ℝ)^(i+1) = 1 := by
        unfold i
        rw [pow_succ,pow_succ,(pair_even F.h k).neg_one_pow]
        norm_num
      have h := occupied_flight hV hr (i+1) hsign H
      change occupation _ (arrival S p (i+1)) + _ ≤ occupation _ a' at h
      simp only [base,Bool.not_true,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_add] at h₁
      change miss (sector S p 1 H V) a' - miss (sector S p 1 H V) a ≤ _
      unfold miss workCost
      linarith only [ho,h,h₁.2,ht₁,ht₂,hu,hv,hA,occ_mono (sector S p 1 H V) (ha.trans hb)]

end ThreeBody.SitnikovSize.EdgeTrack

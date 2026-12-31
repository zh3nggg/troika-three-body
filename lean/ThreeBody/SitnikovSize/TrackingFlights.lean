import ThreeBody.SitnikovSize.TrackingObservation
import ThreeBody.SitnikovSize.NeighbourPassage

/-! Compare all three clocks after every realised symbol. -/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System Neighbour

def crossing (S : System) (p : Start) (n : ℕ) := arrival S p (n+1)

variable {S : System} {R W H V : ℝ} {p : Start} {i : ℕ → ℕ} {C : ℕ} {F : Target}

lemma returns_all (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) i) :
    ∀ n, Returns S.Z (S.land^[n] p) := by
  rintro (_|n)
  · exact hp
  · rw [Function.iterate_succ_apply]
    exact (tr n).1

lemma match_duration (tr : Tracks S R W (S.land p) i) (n : ℕ) :
    |returnTime S.Z (S.land^[n+1] p)-length R (i n)| ≤ W := by
  rw [Function.iterate_succ_apply]
  exact (tr n).2

lemma crossing_step (hr : ∀ n, Returns S.Z (S.land^[n] p)) (n : ℕ) :
    crossing S p (n+1) = crossing S p n + returnTime S.Z (S.land^[n+1] p) :=
  arrival_step hr (n+1)

lemma crossing_mono (hr : ∀ n, Returns S.Z (S.land^[n] p)) : Monotone (crossing S p) :=
  fun _ _ h => arrival_mono hr (Nat.succ_le_succ h)

lemma duration_ge (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) i) (n : ℕ) :
    (i n:ℝ)+1 ≤ crossing S p (n+1) - crossing S p n := by
  have hh := (abs_le.mp (match_duration tr n)).1
  unfold length at hh
  have hh' : 1 ≤ R := by linarith only [w.W_nonneg,w.separated]
  rw [crossing_step (returns_all hp tr)]
  linarith only [hh,w.separated,w.W_nonneg,
    mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α := ℝ) (i n))]

lemma crossing_lo (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) i) (h : Valid F R C i) (n : ℕ) :
    (n:ℝ)^2 ≤ 4*crossing S p n := by
  have h₀ : 0 ≤ crossing S p 0 := arrival_nonneg (returns_all hp tr) _
  induction n using Nat.twoStepInduction with
  | zero => norm_num; linarith only [h₀]
  | one =>
    rw [Nat.cast_one,one_pow]
    linarith only [h₀,duration_ge w hp tr 0,Nat.cast_nonneg (α := ℝ) (i 0)]
  | more n hn _ =>
    have hh : (n:ℝ) ≤ i n + i (n+1) := by exact_mod_cast h.pair w.R_pos n
    push_cast
    linarith only [hh,hn,duration_ge w hp tr n,duration_ge w hp tr (n+1)]

lemma crossing_error (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) i) (n : ℕ) :
    |crossing S p n-(history R i n).clock| ≤ crossing S p 0 + W*n := by
  have h₀ : 0 ≤ crossing S p 0 := arrival_nonneg (returns_all hp tr) _
  induction n with
  | zero => simp [history,Record.empty,abs_of_nonneg h₀]
  | succ n ih =>
    rw [abs_le] at ih
    rw [crossing_step (returns_all hp tr),history,update,Nat.cast_succ,abs_le]
    have hh := abs_le.mp (match_duration tr n)
    constructor <;> linarith only [hh.1,hh.2,ih.1,ih.2]

lemma target_time (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) i)
    (hV : 0 < V) (H : ℝ) (n : ℕ) :
    let u := history R i n
    let A := (W+2*discard S H V)*n
    u.mass-occupation (sector S p 1 H V) (crossing S p n) ≤ A ∧
    u.clock-u.mass-occupation (sector S p (-1) H V) (crossing S p n) ≤ A := by
  have hr := returns_all hp tr
  induction n with
  | zero =>
    simp only [history,Record.empty,Nat.cast_zero,mul_zero,sub_zero]
    constructor <;> exact sub_nonpos.mpr (occ_nonneg _ _)
  | succ n ih =>
    have hs := (abs_le.mp (match_duration tr n)).1
    have hl := discard_pos S H V
    have hh : 0 ≤ W := (abs_nonneg _).trans (match_duration tr n)
    have hm := crossing_mono hr (Nat.le_succ n)
    by_cases hn : Even n
    · have hsign : (-1:ℝ)^(n+1) = -1 := by rw [pow_succ,hn.neg_one_pow,one_mul]
      have h := occupied_flight hV hr (n+1) hsign H
      change occupation _ (crossing S p n) + _ ≤ occupation _ (crossing S p (n+1)) at h
      simp only [history,update,ite_eq_left hn,Nat.cast_succ]
      constructor <;> linarith only [ih.1,ih.2,hs,h,hl,hh,occ_mono (sector S p 1 H V) hm]
    · have hsign : (-1:ℝ)^(n+1) = 1 := (Nat.even_add_one.mpr hn).neg_one_pow
      have h := occupied_flight hV hr (n+1) hsign H
      change occupation _ (crossing S p n) + _ ≤ occupation _ (crossing S p (n+1)) at h
      simp only [history,update,ite_eq_right hn,Nat.cast_succ]
      constructor <;> linarith only [ih.1,ih.2,hs,h,hl,hh,occ_mono (sector S p (-1) H V) hm]

theorem valid_follows (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) i) (h : Valid F R C i) (hH : 0 < H) (hV : 0 < V) :
    Follows (sector S p 1 H V) F ∧ Follows (sector S p (-1) H V) F.flip := by
  let L := discard S H V
  have hr := returns_all hp tr
  have ht : 0 ≤ crossing S p 0 := arrival_nonneg hr _
  have hL : 0 < L := discard_pos _ _ _
  have hw := w.W_nonneg
  have hR := w.R_pos
  let D := crossing S p 0 + R*C + 2*W + 2*L
  have hD : 0 ≤ D := by unfold D; positivity
  have hub (n : ℕ) : crossing S p 0 + W*n + R*C*n + (W+2*L)*n ≤ D*((n:ℝ)+1) := by
    unfold D
    linarith only [hw,hL,mul_nonneg hR.le (Nat.cast_nonneg (α := ℝ) C),
      mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n)]
  refine follows_pair F hD (crossing_mono hr) (crossing_lo w hp tr h) ?_
    (sectors_disjoint S p hH V) (sector_measurable _ _ _ _ _) (sector_measurable _ _ _ _ _) ?_ ?_
  · intro n
    have hf := (abs_le.mp (match_duration tr n)).2
    have hh : (i n:ℝ)+1 ≤ C*((n:ℝ)+1) := by exact_mod_cast h.upper n
    have hd : R*C+W ≤ D := by unfold D; linarith only [ht,hw,hL]
    rw [crossing_step hr]
    unfold length at hf
    linarith only [hf,mul_le_mul_of_nonneg_left hh hR.le,
      mul_le_mul_of_nonneg_right hd (show 0 ≤ (n:ℝ)+1 by positivity),
      mul_nonneg hw (Nat.cast_nonneg (α := ℝ) n)]
  · intro n
    have h₁ := (abs_le.mp ((F.lip _ _).trans (crossing_error hp tr n))).2
    have h₂ := (abs_le.mp (h.error hR n)).1
    have h₃ := (target_time hp tr hV H n).1
    linarith only [h₁,h₂,h₃,hub n]
  · intro n
    have h₁ := (abs_le.mp ((F.flip.lip _ _).trans (crossing_error hp tr n))).2
    have h₂ := (abs_le.mp (h.error hR n)).2
    have h₃ := (target_time hp tr hV H n).2
    rw [Target.flip_apply,Target.flip_apply] at h₁
    rw [Target.flip_apply]
    linarith only [h₁,h₂,h₃,hub n]

end ThreeBody.SitnikovSize.Tracking

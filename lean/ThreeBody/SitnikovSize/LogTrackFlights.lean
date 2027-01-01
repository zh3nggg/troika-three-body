import ThreeBody.SitnikovSize.LogTrackObservation
import ThreeBody.SitnikovSize.LogTrackPlan
import ThreeBody.SitnikovSize.TrackingFlights

/-! On every realized block the two final flights guarantee the two
required mass increments up to a bounded loss. Ordinary symbols contribute
at most a logarithmic amount of additional physical time. -/
noncomputable section
namespace ThreeBody.SitnikovSize.LogTrack
open Real Set ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System Neighbour Tracking

variable {S : System} {R W : ℝ} {p : Start} {P : ℕ → ℝ} {T : Target}
  {F : Plan P T R} {x : UnitI}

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

/-- A fixed logarithmic error bound, uniform over the selected symbolic interval. -/
def overhead (R W : ℝ) (h N : ℕ) := (2*(h+8))*(R*N+W)+8*R

lemma block_info (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x))
    (H : ℝ) {V : ℝ} (hV : 0 < V) (k : ℕ) :
    let a := checkpoint S p F.h k
    let a' := checkpoint S p F.h (k+1)
    R*pulse k ≤ a'-a ∧
    a'-a ≤ R*pulse k + overhead R W F.h F.N*ell k ∧
    occupation (sector S p 1 H V) a + (increment T R k-2*discard S H V) ≤
      occupation (sector S p 1 H V) a' ∧
    occupation (sector S p (-1) H V) a + (increment T.flip R k-2*discard S H V) ≤
      occupation (sector S p (-1) H V) a' := by
  let i := lastPair F.h k+1
  let a := checkpoint S p F.h k
  let a' := checkpoint S p F.h (k+1)
  have hr := returns_all hp tr
  have ha : a ≤ arrival S p i := arrival_mono hr (Nat.succ_le_succ (offset_le F.h k))
  have hb : arrival S p i ≤ arrival S p (i+1) := arrival_mono hr (Nat.le_succ i)
  have hc : arrival S p (i+1) ≤ a' := arrival_mono hr (Nat.le_succ (i+1))
  have hw : W ≤ R := by linarith only [w.separated,w.W_nonneg]
  have h₁ := timed_digit T.flip w.R_pos hw (F.first k x) (match_duration tr (lastPair F.h k))
  have h₂ := timed_digit T w.R_pos hw (F.second k x) (match_duration tr i)
  have he := increment_pair T R k
  have ht₁ := arrival_step hr i
  have ht₂ : a' = arrival S p (i+1) + returnTime S.Z (S.land^[i+1] p) :=
    arrival_step hr (i+1)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [ha,h₁.1,h₂.1,ht₁,ht₂,he]
  · have h := ordinary_time w hp tr k
    have hu : (ordinary F.h k:ℝ)*(R*F.N+W)+8*R ≤ overhead R W F.h F.N*ell k := by
      have hR := w.R_pos
      have hW := w.W_nonneg
      unfold overhead ordinary
      push_cast
      have hb : 0 ≤ R*F.N+W := by positivity
      linarith only [mul_le_mul_of_nonneg_right (stride_le F.h k) hb,
        mul_le_mul_of_nonneg_left (ell_one k) hR.le]
    linarith only [h,h₁.2,h₂.2,ht₁,ht₂,hu,he]
  · have hsign : (-1:ℝ)^(i+1) = 1 := by
      unfold i
      rw [pow_succ,pow_succ,(pair_even F.h k).neg_one_pow]
      norm_num
    have h := occupied_flight hV hr (i+1) hsign H
    exact (add_le_add (occ_mono (sector S p 1 H V) (ha.trans hb))
      (sub_le_sub h₂.1 le_rfl)).trans h
  · have hsign : (-1:ℝ)^i = -1 := by
      unfold i
      rw [pow_succ,(pair_even F.h k).neg_one_pow,one_mul]
    have h := occupied_flight hV hr i hsign H
    linarith only [h,h₁.1,occ_mono (sector S p (-1) H V) ha,occ_mono (sector S p (-1) H V) hc]

theorem guided_follows (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x))
    {H V : ℝ} (hH : 0 < H) (hV : 0 < V) :
    Follows (sector S p 1 H V) T ∧ Follows (sector S p (-1) H V) T.flip := by
  have h := block_info w hp tr H hV
  have hC : 0 ≤ overhead R W F.h F.N := by
    have hR := w.R_pos
    have hW := w.W_nonneg
    unfold overhead
    positivity
  have hm : Monotone (checkpoint S p F.h) :=
    (crossing_mono (returns_all hp tr)).comp (offset_mono F.h).monotone
  have hR : 1 ≤ R := by linarith only [w.separated,w.W_nonneg]
  exact follows_pair (R := R) (t := checkpoint S p F.h) hR hC (discard_pos S H V).le hm
    (arrival_nonneg (returns_all hp tr) _)
    (fun k => ⟨(h k).1,(h k).2.1⟩) (sectors_disjoint S p hH V)
    (sector_measurable _ _ _ _ _) (sector_measurable _ _ _ _ _)
    (fun k => le_sub_iff_add_le'.mpr (h k).2.2.1) (fun k => le_sub_iff_add_le'.mpr (h k).2.2.2)

end ThreeBody.SitnikovSize.LogTrack

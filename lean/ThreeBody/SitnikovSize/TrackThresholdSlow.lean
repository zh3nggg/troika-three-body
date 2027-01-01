import ThreeBody.SitnikovSize.TrackThresholdPlan
import ThreeBody.SitnikovSize.TrackProductTheorem

/-!
For every realization the deficit of the preferred end is little-o
of an arbitrary preassigned divergent function, at all real cutoffs.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackThreshold
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking TrackProduct

variable {S : System} {R W H V T : ℝ} {p : Start} {i : ℕ → ℕ} {C : ℕ}
    {g : ℝ → ℝ} {n : ℕ}

lemma Sparse.time (h : Sparse g C i) (w : Window S R W) (hr : Tail S R W p 1 i)
    (hn : 2 ≤ n) (ht : tick S p 1 n ≤ T) : ((n:ℝ)+1)^2 ≤ g T := by
  obtain ⟨j,hj,hl,hu⟩ : ∃ j : ℕ, ¬Even j ∧ j+1 ≤ n ∧ n ≤ j+2 := by
    by_cases h' : Even (n-1)
    · refine ⟨n-2,?_,by omega,by omega⟩
      rw [Nat.even_iff] at h' ⊢
      omega
    · exact ⟨n-1,h',by omega,by omega⟩
  have hh : (i j:ℝ) ≤ T := by
    linarith only [(hr.window w j).1,hr.stamp j,(hr.mono hl).trans ht]
  apply le_trans _ ((h.long j hj).2 T hh)
  have he : (n:ℝ) ≤ (j:ℝ)+2 := by exact_mod_cast hu
  exact pow_le_pow_left₀ (by positivity) (by linarith only [he]) 2

lemma Sparse.deficit (h : Sparse g C i) (w : Window S R W) (hr : Tail S R W p 1 i)
    (H : ℝ) (hv : 0 < V) (n : ℕ) :
    EdgeTrack.miss (sector S p 1 H V) (tick S p 1 n) ≤
      tick S p 1 0 + ((R+W)*C+2*discard S H V)*n := by
  have hK := add_pos_of_pos_of_nonneg w.R_pos w.W_nonneg
  have hL := discard_pos S H V
  unfold EdgeTrack.miss
  induction n with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact sub_le_self _ (occ_nonneg _ _)
  | succ n ih =>
    rw [Nat.cast_succ]
    by_cases hn : Even n
    · have hd : (i n:ℝ)+1 ≤ C := by exact_mod_cast h.short n hn
      have hh := occ_mono (sector S p 1 H V) (hr.mono (Nat.le_succ n))
      linarith only [ih,hL,hh,(hr.window w n).2,mul_le_mul_of_nonneg_left hd hK.le]
    · have hs : (-1:ℝ)^(n+1) = 1 := (Nat.even_add_one.mpr hn).neg_one_pow
      have hh := occupied_flight hv hr.returns (n+1) hs H
      change occupation _ (tick S p 1 n) + _ ≤ occupation _ (tick S p 1 (n+1)) at hh
      have he : tick S p 1 (n+1) = tick S p 1 n + returnTime S.Z (S.land^[n+1] p) :=
        arrival_step hr.returns (n+1)
      linarith only [ih,he,hh,mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) C)]

theorem Sparse.slow (h : Sparse g C i) (w : Window S R W) (hr : Tail S R W p 1 i)
    (H : ℝ) (hv : 0 < V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T-occupation (sector S p 1 H V) T ≤ ε*g T := by
  let D := (R+W)*C+2*discard S H V
  let t₀ := tick S p 1 0
  obtain ⟨K,hK⟩ := exists_nat_ge ((t₀+D)/ε)
  have hh := (div_le_iff₀ hε).mp hK
  filter_upwards [hr.bracket w (K+2)] with T ht
  obtain ⟨n,hn,hl,hu⟩ := ht
  have h₀ : (K:ℝ) ≤ n := by exact_mod_cast (show K ≤ n from by omega)
  have hb : t₀+D ≤ ε*((n:ℝ)+1) :=
    by linarith only [hh,hε,mul_le_mul_of_nonneg_left h₀ hε.le]
  have h₁ := (EdgeTrack.miss_mono (sector_measurable _ _ _ _ _) hu.le).trans
    (h.deficit w hr H hv (n+1))
  rw [Nat.cast_succ] at h₁
  apply h₁.trans
  change t₀+D*((n:ℝ)+1) ≤ ε*g T
  have ht0 : 0 ≤ t₀ := hr.stamp 0
  calc
    _ ≤ (t₀+D)*((n:ℝ)+1) := by
      linarith only [mul_nonneg ht0 (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ ε*((n:ℝ)+1)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (n:ℝ)+1 by positivity)]
    _ ≤ ε*g T := mul_le_mul_of_nonneg_left (h.time w hr (by omega) hl) hε.le

end ThreeBody.SitnikovSize.TrackThreshold

import ThreeBody.SitnikovSize.CountTrackDirected

/-!
Select a gate strictly after the observation date, with the preceding
flight long enough to contain that date. This fixes the forward index
at one and the backward index at zero throughout the two-sided family.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight
open scoped ENNReal

variable {S : System} {R W d s t : ℝ} {F G : Request} {u v j k : Bool}
    {p q : Start} {x y : UnitI} {z : ℕ}

lemma joint_window (g : S.Gates) (h : S.Symmetric) (hd : d < g.α) :
    ∃ R W : ℝ, Nonempty (Window S R W) ∧
      ∀ a b : ℕ → ℕ, ∃ p : Start, d < p.1.1 ∧ p.1.1-d < R-W ∧
        Tracks S R W p a ∧ Tracks S R W (rev p) b := by
  obtain ⟨m,hm⟩ := g.prescribed_two_sided h
  obtain ⟨R₀,hR⟩ := window_exists h (sub_nonneg.mpr g.lt.le)
  obtain ⟨M,hM⟩ := exists_nat_gt
    (max (m:ℝ) (max R₀ (g.β-d+(g.β-g.α)) / (2*π)))
  have hmM : m ≤ M := by exact_mod_cast (le_max_left _ _).trans hM.le
  have hh := (div_lt_iff₀ two_pi_pos).mp ((le_max_right _ _).trans_lt hM)
  refine ⟨2*π*M,g.β-g.α,hR _ (by linarith only [hh,le_max_left R₀ (g.β-d+(g.β-g.α))]),?_⟩
  intro a b
  obtain ⟨p,hp,ha,hb⟩ := both_realise g h hmM hm a b
  exact ⟨p,hd.trans_le hp.1,by
    linarith only [hp.2,hh,le_max_right R₀ (g.β-d+(g.β-g.α))],ha,hb⟩

namespace Calibrated

variable {w : Window S R W} (D : Calibrated F u w.A s z j)

def front (x : UnitI) := prepend (D.code x)

lemma decode (hs : 0 < s) (hp : Tracks S R W p (D.front x))
    (hq : Tracks S R W q (D.front y)) :
    gap x y ≤ D.constant*factor w.A 0^s * dist p q ^ s := by
  have h₀ := zero_lt_one.trans_le (factor_ge w.A_ge 0)
  have hc := D.constant_pos
  exact (RareDigit.Block.one_prefix w hs hc.le hp hq
    (D.inverse hs (tail_tracks hp) (tail_tracks hq))).trans
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) (by positivity))

end Calibrated

lemma joint_state (h : S.Symmetric) {w : Window S R W}
    (P : Calibrated F u w.A s 1 j) (Q : Calibrated G v w.A t 0 k)
    (hd : d < p.1.1) (hl : p.1.1-d < R-W)
    (hp : Tracks S R W p (P.front x)) (hq : Tracks S R W (rev p) (Q.front y)) :
    S.stateAt d p ∈ pairedPlane S d (signOf j) (-signOf k) F G u v := by
  obtain ⟨ho,hu⟩ := P.realize (hp 0).1 (tail_tracks hp)
  obtain ⟨ho',hv⟩ := Q.realize (hq 0).1 (tail_tracks hq)
  have ht : p.1.1-d < returnTime S.Z (rev p) := by
    have hh := (abs_le.mp (hq 0).2).1
    change -W ≤ returnTime S.Z (rev p) - R*((0:ℕ)+1:ℝ) at hh
    push_cast at hh
    linarith only [hl,hh]
  have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
  refine ⟨(mem_bothPlane_of_trace hx).mpr ⟨mem_oscillatory_iff.mp ho,
    past_rev h (mem_oscillatory_iff.mp ho')⟩,forward_match (hu d ?_),
    reverse_match h (hv (-d) ?_)⟩
  · rw [Nat.cast_one]
    exact first_offset h ho hd fun t ht' =>
      (S.launch.spec (hq 0).1).2.2.1 t ⟨ht'.1,ht'.2.trans_lt ht⟩
  · rw [Nat.cast_zero]
    exact zero_offset ho' (neg_le_neg hd.le)
      (by change -d < -p.1.1 + returnTime S.Z (rev p); linarith only [ht])

lemma joint_bound (g : S.Gates) (h : S.Symmetric) (hd : d < g.α)
    (hs : 0 < s) (hs' : s < margin F u) (ht : 0 < t) (ht' : t < margin G v) (j k : Bool) :
    ENNReal.ofReal (s+t) ≤ dimH (pairedPlane S d (signOf j) (-signOf k) F G u v) := by
  obtain ⟨R,W,⟨w⟩,hw⟩ := joint_window g h hd
  obtain ⟨P⟩ := calibrate w.A_ge hs hs' 1 j
  obtain ⟨Q⟩ := calibrate w.A_ge ht ht' 0 k
  choose f ha hb hp hq using fun i : UnitI × UnitI => hw (P.front i.1) (Q.front i.2)
  have hf := zero_lt_one.trans_le (factor_ge w.A_ge 0)
  have hP := mul_pos P.constant_pos (rpow_pos_of_pos hf s)
  have hQ := mul_pos Q.constant_pos (rpow_pos_of_pos hf t)
  refine le_trans ?_ ((dimH_stateAt S d (range f)).trans (dimH_mono ?_))
  · refine dimension_square hs ht hP hQ f (fun i => mem_range_self i)
      (fun i l => P.decode hs (hp i) (hp l)) (fun i l => ?_)
    have hh := Q.decode ht (hq i) (hq l)
    have he : dist (rev (f i)) (rev (f l)) = dist (f i) (f l) := by
      change dist (rev (f i)).1 (rev (f l)).1 = dist (f i).1 (f l).1
      simp only [rev,Prod.dist_eq,dist_neg_neg]
    rwa [he] at hh
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact joint_state h P Q (ha i) (hb i) (hp i) (hq i)

theorem independent (g : S.Gates) (h : S.Symmetric) (d : ℝ)
    (F G : Request) (u v : Bool) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ENNReal.ofReal (margin F u + margin G v) ≤ dimH (pairedPlane S d a b F G u v) := by
  obtain ⟨m,hm⟩ := exists_int_lt ((g.α-d)/(2*π))
  have hd : d+2*π*m < g.α := by linarith only [(lt_div_iff₀ two_pi_pos).mp hm]
  obtain ⟨j,rfl⟩ : ∃ j, a = signOf j := by
    rcases ha with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨k,rfl⟩ : ∃ k, b = -signOf k := by
    rcases hb with rfl|rfl
    · exact ⟨true,by simp [signOf]⟩
    · exact ⟨false,rfl⟩
  rw [← paired_period h d m]
  apply RareDigit.Block.at_limit (margin_pos F u).le (margin_pos G v)
  intro t ht ht'
  rw [add_comm]
  apply RareDigit.Block.at_limit ht.le (margin_pos F u)
  intro s hs hs'
  rw [add_comm]
  exact joint_bound g h hd hs hs' ht ht' j k

end ThreeBody.SitnikovSize.CountTrack

import ThreeBody.SitnikovSize.CountTrackPlan

/-!
Each inverse target level controls one or two consecutive physical
crossings. The logarithm of the accumulated time differs from the
designated exponential by at most a logarithmic error.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight RareDigit

variable {F : Request} {u : Bool} {A s R W : ℝ} {S : System} {p : Start}
    {x : UnitI} {k n : ℕ}

lemma width_until {G : Grid F u A s} (h : n+2 < point u (k+1)) :
    G.width n ≤ size (G.r (k+1)) := by
  by_cases hn : n ≤ slot u k
  · exact G.bounded k n hn
  cases u with
  | false =>
    simp [point,slot] at h hn
    omega
  | true =>
    have he : n = 2*(k+1) := by
      simp [point,slot] at h hn
      omega
    rw [he,G.width_even]
    exact size_mono (G.strict.monotone (Nat.zero_le _))

lemma group_index (u : Bool) (n : ℕ) (hn : point u 0 ≤ n) :
    ∃ k, point u k ≤ n ∧ n < point u (k+1) := by
  cases u with
  | false =>
    refine ⟨n-2,?_⟩
    simp [point,slot] at hn ⊢
    omega
  | true =>
    refine ⟨(n-3)/2,?_⟩
    simp [point,slot] at hn ⊢
    omega

lemma group_width (h : point u k ≤ n) (h' : n < point u (k+1)) :
    stride u*((k:ℝ)+1)+1 ≤ n ∧ (n:ℝ) ≤ stride u*((k:ℝ)+1)+stride u := by
  have hh : (point u k:ℝ) ≤ n := by exact_mod_cast h
  have hu : (n:ℝ)+1 ≤ point u (k+1) := by exact_mod_cast h'
  rw [point_number] at hh
  rw [point_number,Nat.cast_succ] at hu
  exact ⟨hh,by linarith only [hu]⟩

lemma group_large (u : Bool) (K : ℕ) :
    ∀ᶠ n in atTop, ∃ k ≥ K, point u k ≤ n ∧ n < point u (k+1) := by
  filter_upwards [eventually_ge_atTop (point u K)] with n hn
  obtain ⟨k,hk,hk'⟩ := group_index u n
    (((point_strict u).monotone (Nat.zero_le K)).trans hn)
  refine ⟨k,?_,hk,hk'⟩
  by_contra! h
  exact hk'.not_ge (((point_strict u).monotone h).trans hn)

variable {G : Grid F u A s}

lemma indices (G : Grid F u A s) (h : point u k ≤ n) (h' : n < point u (k+1)) :
    (n:ℝ) ≤ (2*F.high+2)*G.r (k+1) := by
  have hr := G.grows (k+1)
  rw [Nat.cast_succ] at hr
  have hh := (group_width h h').2
  have he := (stride_bounds u).2
  linarith only [G.start (k+1),hr,hh,he,mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (k:ℝ)+1)]

variable (G : Grid F u A s) (P : Plan G)

lemma crossing_lower (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (P.schedule.code x)) (h : point u k ≤ n) :
    Real.exp (Real.exp (G.r (k+1))) ≤ arrival S p n := by
  have hr := Tracking.returns_all hp tr
  apply le_trans _ (arrival_mono hr h)
  have he : (size (G.r (k+1)):ℝ) ≤ P.schedule.code x (slot u k) :=
    by exact_mod_cast (P.digit x k).1
  have h₀ : 0 ≤ Tracking.crossing S p (slot u k) := arrival_nonneg hr _
  change _ ≤ Tracking.crossing S p (slot u k+1)
  linarith only [he,h₀,size_lower (G.r (k+1)),Tracking.duration_ge w hp tr (slot u k)]

lemma crossing_upper (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (P.schedule.code x)) (h : n < point u (k+1)) :
    arrival S p n ≤ arrival S p 1 + (n:ℝ)*((2*R+W)*(size (G.r (k+1)):ℝ)) := by
  have hr := Tracking.returns_all hp tr
  have h₀ := arrival_nonneg hr 1
  have hR := w.R_pos
  have hW := w.W_nonneg
  induction n with
  | zero => simpa [arrival_zero] using h₀
  | succ n ih =>
    cases n with
    | zero =>
      rw [Nat.cast_succ,Nat.cast_zero]
      exact le_add_of_nonneg_right (by positivity)
    | succ n =>
      have hh := ih (by omega)
      have hd := (P.band x n).2.trans_le (Nat.mul_le_mul_left 2 (width_until (G := G) h))
      have he : (P.schedule.code x n:ℝ)+1 ≤ 2*(size (G.r (k+1)):ℝ) := by exact_mod_cast hd
      have h₁ := (abs_le.mp (Tracking.match_duration tr n)).2
      unfold Tracking.length at h₁
      have hm : 1 ≤ (size (G.r (k+1)):ℝ) := by
        exact_mod_cast (show 1 ≤ 2 by decide).trans (size_ge _)
      rw [arrival_step hr,Nat.cast_succ]
      linarith only [hh,h₁,mul_le_mul_of_nonneg_left he hR.le,
        mul_le_mul_of_nonneg_left hm hW]

lemma pulse_interval (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (P.schedule.code x)) :
    ∃ C > 0, ∀ {k n : ℕ}, point u k ≤ n → n < point u (k+1) →
      Real.exp (Real.exp (G.r (k+1))) ≤ arrival S p n ∧
      arrival S p n ≤ C*G.r (k+1)*Real.exp (Real.exp (G.r (k+1))) := by
  have hr := Tracking.returns_all hp tr
  have h₀ := arrival_nonneg hr 1
  have hR := w.R_pos
  have hW := w.W_nonneg
  have hF := F.high_pos
  refine ⟨arrival S p 1+(2*F.high+2)*(2*R+W)*2,by positivity,?_⟩
  intro k n h h'
  refine ⟨crossing_lower G P w hp tr h,(crossing_upper G P w hp tr h').trans ?_⟩
  have hh := G.start (k+1)
  have hg := one_le_mul_of_one_le_of_one_le hh (Real.one_le_exp (Real.exp_pos (G.r (k+1))).le)
  have ha := mul_le_mul (indices G h h')
    (mul_le_mul_of_nonneg_left (size_upper (G.r (k+1))) (by positivity : 0 ≤ 2*R+W))
    (by positivity) (mul_nonneg (by positivity) (zero_le_one.trans hh))
  linarith only [ha,le_mul_of_one_le_right h₀ hg]

end ThreeBody.SitnikovSize.CountTrack

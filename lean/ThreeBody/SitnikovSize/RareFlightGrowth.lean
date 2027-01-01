import ThreeBody.SitnikovSize.RareFlightBack

/-!
Only the total distortion and the terminal crossing date need to be
recorded. The comparison orbit can have unrelated earlier dates.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour

def flight (S : System) (p : Start) (n : ℕ) := returnTime S.Z (S.land^[n] p)

def growth (S : System) (p : Start) : ℕ → ℝ
  | 0 => 2
  | n+1 => growth S p n * gain S (flight S p n)

def All (S : System) (p : Start) := ∀ n : ℕ, Returns S.Z (S.land^[n] p)

def Gains (S : System) (p : Start) : Prop :=
  ∀ (D : ℕ) (b : ℝ), 0 < b → ∃ᶠ n in atTop, b*growth S p n ^ D ≤ flight S p n

def giant (S : System) : Set Start := {p | All S p ∧ Gains S p}

variable {S : System} {p q : Start} {d a b B : ℝ} {n : ℕ}

lemma All.flight_pos (h : All S p) (n : ℕ) : 0 < flight S p n :=
  (S.launch.spec (h n)).1

lemma All.growth_ge (h : All S p) (n : ℕ) :
    2+(n:ℝ)+arrival S p n ≤ growth S p n := by
  induction n with
  | zero => simp [growth,arrival_zero]
  | succ n ih =>
    have hp := arrival_nonneg h n
    have hg : 1 ≤ growth S p n := by
      linarith only [ih,hp,Nat.cast_nonneg (α := ℝ) n]
    have ht := h.flight_pos n
    have h₁ := mul_le_mul_of_nonneg_left (gain_ge S ht.le) (zero_le_one.trans hg)
    rw [growth,arrival_step h,Nat.cast_succ]
    change 2+((n:ℝ)+1)+(arrival S p n+flight S p n) ≤ _
    linarith only [ih,h₁,hg,ht,mul_le_mul_of_nonneg_right hg ht.le]

lemma All.growth_two (h : All S p) (n : ℕ) : 2 ≤ growth S p n :=
  by linarith only [h.growth_ge n,arrival_nonneg h n,Nat.cast_nonneg (α := ℝ) n]

lemma All.growth_large (h : All S p) : Tendsto (growth S p) atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
  intro n
  linarith only [h.growth_ge n,arrival_nonneg h n]

lemma distance_nonneg (S : System) (d : ℝ) (p q : Start) : 0 ≤ distance S d p q :=
  le_min zero_le_one dist_nonneg

lemma distance_convert (S : System) (p q : Start) (h : |a-b| ≤ B) :
    distance S a p q ≤ distance S b p q * Real.exp (S.rate*B) := by
  have hh := S.dist_state_le b (S.stateAt b p) (S.stateAt b q) (a-b)
  rw [section_state,section_state] at hh
  have hx : dist (S.stateAt a p) (S.stateAt a q) ≤
      dist (S.stateAt b p) (S.stateAt b q)*Real.exp (S.rate*|a-b|) := hh
  unfold distance
  rcases le_or_gt 1 (dist (S.stateAt b p) (S.stateAt b q)) with hb|hb
  · rw [min_eq_left hb,one_mul]
    exact (min_le_left _ _).trans (one_le_exp (mul_nonneg S.rate_pos.le ((abs_nonneg _).trans h)))
  rw [min_eq_right hb.le]
  exact (min_le_right _ _).trans (hx.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h S.rate_pos.le)) dist_nonneg))

lemma equal_dist (hp : All S p) (hq : All S q) (d : ℝ) (n : ℕ) :
    distance S d (S.land^[n] p) (S.land^[n] q) = distance S d p q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    unfold distance
    rw [stateAt_land d (hp n),stateAt_land d (hq n),dist_neg_neg]

lemma accumulated (h : S.Symmetric) (hp : All S p) (hq : All S q) (n : ℕ) :
    distance S p.1.1 p q ≤ distance S (S.land^[n] p).1.1 p q * growth S p n := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply,growth]
    linarith only [distance_nonneg S p.1.1 p q]
  | succ n ih =>
    have hh := one_back h (hp n) (S.land^[n] q)
    rw [equal_dist hp hq,equal_dist hp hq] at hh
    rw [Function.iterate_succ_apply',growth]
    apply ih.trans
    have hg : 0 ≤ growth S p n := by linarith only [hp.growth_two n]
    apply le_trans (mul_le_mul_of_nonneg_right hh hg)
    exact le_of_eq (by unfold flight; ring)

def distortion (S : System) (B : ℝ) :=
  6*Real.exp (S.rate*(delay S+1))*Real.exp (S.rate*B)

lemma distortion_pos (S : System) (B : ℝ) : 0 < distortion S B := by
  unfold distortion
  positivity

lemma group_bound (h : S.Symmetric) {k X : ℝ} (hx : 1 ≤ X)
    (hp : All S p) (hq : All S q) (ha : |p.1.1| ≤ B)
    (hg : growth S p n ≤ 2*k) (hd : Aligned S d (S.land^[n] p))
    (hf : dist (S.stateAt d (S.land^[n] p)) (S.stateAt d (S.land^[n] q)) ≤ 3*(1/X)) :
    distance S 0 p q ≤ distortion S B * (k/X) := by
  have h₁ := distance_convert S p q (a := 0) (b := p.1.1) (B := B) (by simpa using ha)
  have he : |(S.land^[n] p).1.1-d| ≤ delay S+1 := by
    rw [abs_sub_comm,abs_of_nonneg ((delay_pos S).le.trans hd.1)]
    exact hd.2
  have h₂ := distance_convert S p q he
  have h₃ : distance S d p q ≤ 3*(1/X) := by
    rw [← equal_dist hp hq d n]
    exact (min_le_right _ _).trans hf
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)
  have hX := zero_lt_one.trans_le hx
  have hh := (accumulated h hp hq n).trans (mul_le_mul h₄ hg
    (show 0 ≤ growth S p n by linarith only [hp.growth_two n]) (by positivity))
  apply h₁.trans
  apply le_trans (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  exact le_of_eq (by unfold distortion; ring)

end ThreeBody.SitnikovSize.RareFlight

import ThreeBody.SitnikovSize.RareFlightPhysical

/-!
Prescribing the entire crossing-count history on the double-logarithmic
clock. The integer intercept records the origin of counting.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight

structure Request where
  val : ℝ → ℝ
  low : ℝ
  high : ℝ
  pos : 0 < low
  slope : ∀ {s t : ℝ}, s ≤ t →
    low*(t-s) ≤ val t-val s ∧ val t-val s ≤ high*(t-s)

instance : CoeFun Request (fun _ => ℝ → ℝ) := ⟨Request.val⟩

def clock (T : ℝ) := Real.log (Real.log T)

def error (F : Request) (N : ℝ → ℕ) (c T : ℝ) := |(N T:ℝ)-c-F (clock T)|

def Upper (F : Request) (N : ℝ → ℕ) (c a : ℝ) :=
  ∀ ε : ℝ, a < ε → ∀ᶠ T : ℝ in atTop, error F N c T ≤ ε

def Lower (F : Request) (N : ℝ → ℕ) (c a : ℝ) :=
  ∀ ε : ℝ, ε < a → ∃ᶠ T : ℝ in atTop, ε < error F N c T

def Exact (F : Request) (N : ℝ → ℕ) (c a : ℝ) := Upper F N c a ∧ Lower F N c a

def half (u : Bool) : ℝ := if u then 1 else 1/2

def controls (S : System) (F : Request) (u : Bool) (d : ℝ) (x : ℝ × ℝ) :=
  (∃ c : ℤ, Exact F (count S d x) c (half u)) ∧ (u = true → preferred S d x)

def family (S : System) (F : Request) (u : Bool) (d : ℝ) :=
  {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧ controls S F u d x}

def line (S : System) (F : Request) (u : Bool) (b : ℝ) :=
  {v | ∃ hv : 0 < v, S.Oscillatory (start b v hv) ∧
    ∀ d : ℝ, controls S F u d (S.stateAt d (start b v hv))}

variable {F : Request} {s t : ℝ}

lemma Request.high_pos (F : Request) : 0 < F.high := by
  have hh := F.slope (show (0:ℝ) ≤ 1 by norm_num)
  linarith only [F.pos,hh.1,hh.2]

lemma Request.strict (F : Request) : StrictMono F := by
  intro s t h
  exact sub_pos.mp ((mul_pos F.pos (sub_pos.mpr h)).trans_le (F.slope h.le).1)

lemma Request.lip (F : Request) (s t : ℝ) : |F s-F t| ≤ F.high*|s-t| := by
  rcases le_total s t with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (F.strict.monotone h)),
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (F.slope h).2
  · rw [abs_of_nonneg (sub_nonneg.mpr (F.strict.monotone h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (F.slope h).2

lemma Request.continuous (F : Request) : Continuous F := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨F.high,F.high_pos.le⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact F.lip x y

lemma Request.large (F : Request) : Tendsto F atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max 0 ((b-F 0)/F.low))] with x h
  have hu := (div_le_iff₀ F.pos).mp ((le_max_right _ _).trans h)
  linarith only [(F.slope ((le_max_left _ _).trans h)).1,hu]

lemma Request.hit (F : Request) (h : F s ≤ t) : ∃ r ≥ s, F r = t := by
  obtain ⟨b,hb,hb'⟩ := ((F.large.eventually (eventually_ge_atTop t)).and
    (eventually_ge_atTop s)).exists
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hb' F.continuous.continuousOn ⟨h,hb⟩
  exact ⟨r,hr.1,he⟩

lemma clock_large : Tendsto clock atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma clock_mono (hs : 1 < s) (h : s ≤ t) : clock s ≤ clock t :=
  Real.log_le_log (Real.log_pos hs) (Real.log_le_log (zero_lt_one.trans hs) h)

lemma duration_ge (hs : 1 < s) (h : clock s ≤ t) : s ≤ Real.exp (Real.exp t) := by
  rw [← Real.log_le_iff_le_exp (zero_lt_one.trans hs),
      ← Real.log_le_iff_le_exp (Real.log_pos hs)]
  exact h

lemma Request.time_hit (F : Request) (hs : 1 < s) (h : F (clock s) ≤ t) :
    ∃ r ≥ s, F (clock r) = t := by
  obtain ⟨r,hr,he⟩ := F.hit h
  exact ⟨Real.exp (Real.exp r),duration_ge hs hr,by simpa [clock] using he⟩

lemma half_apart (n k : ℕ) : 1/2 ≤ |(n:ℝ)-((k:ℝ)+1/2)| := by
  rcases le_or_gt n k with h|h
  · exact (show 1/2 ≤ -((n:ℝ)-((k:ℝ)+1/2)) by
      linarith only [show (n:ℝ) ≤ k by exact_mod_cast h]).trans (neg_le_abs _)
  · exact (show 1/2 ≤ (n:ℝ)-((k:ℝ)+1/2) by
      linarith only [show (k:ℝ)+1 ≤ n by exact_mod_cast h]).trans (le_abs_self _)

theorem integer_obstruction (F : Request) (N : ℝ → ℕ) (c : ℝ) : Lower F N c (1/2) := by
  intro ε hε
  refine frequently_atTop.2 ?_
  intro B
  let s := max B 2
  obtain ⟨k,hk⟩ := exists_nat_ge (F (clock s)+c)
  obtain ⟨r,hr,he⟩ := F.time_hit (show 1 < s from (show (1:ℝ) < 2 by norm_num).trans_le (le_max_right _ _))
    (show F (clock s) ≤ (k:ℝ)+1/2-c by linarith only [hk])
  refine ⟨r,(le_max_left _ _).trans hr,hε.trans_le ?_⟩
  unfold error
  rw [he,sub_sub_sub_cancel_right]
  exact half_apart _ _

end ThreeBody.SitnikovSize.CountTrack

import ThreeBody.SitnikovSize.TrackLossFlights
import ThreeBody.SitnikovSize.TrackCostSchedule

/-!
For every schedule paying a supercritical exponent, the unused time is
at least logarithmic at every sufficiently large physical time, for
almost every parameter and every realization. A finite entry is allowed.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackLoss
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking TrackCost
open scoped ENNReal

variable {S : System} {H V R W L : ℝ} {p : Start} {i : ℕ → ℕ}

lemma arrival_log (w : Window S R W) (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) i)
    (n : ℕ) :
    LogTrack.ell (crossing S p n) ≤ LogTrack.ell (crossing S p 0) +
      (n:ℝ)*Real.log (1+R+W) + load (digits i n) := by
  have hr := returns_all hp tr
  induction n with
  | zero => simp [load]
  | succ n ih =>
    have h₀ : 0 ≤ crossing S p n := arrival_nonneg hr _
    have h₁ : 0 ≤ crossing S p (n+1) := arrival_nonneg hr _
    have hR := w.R_pos
    have hW := w.W_nonneg
    have hi := Nat.cast_nonneg (α := ℝ) (i n)
    have ht : crossing S p (n+1)+1 ≤ (crossing S p n+1)*(1+R+W)*((i n:ℝ)+1) := by
      have hh := (abs_le.mp (match_duration tr n)).2
      unfold Tracking.length at hh
      rw [crossing_step hr]
      linarith only [hh,hi,mul_nonneg hW hi,mul_nonneg h₀ hi,
        mul_nonneg h₀ hR.le,mul_nonneg h₀ hW,
        mul_nonneg h₀ (mul_nonneg hW hi),mul_nonneg h₀ (mul_nonneg hR.le hi)]
    have hl := Real.log_le_log (by positivity) ht
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hl
    rw [Nat.cast_succ,load_next]
    unfold LogTrack.ell at ih ⊢
    linarith only [hl,ih]

lemma log_gap (w : Window S R W) (hH : 0 < H) (hV : 0 < V) (hL : 0 < L) :
    ∃ c > 0, ∀ (p : Start) (i : ℕ → ℕ), Returns S.Z p → Tracks S R W (S.land p) i →
      (∀ᶠ n in atTop, load (digits i n) < L*n) →
      ∀ᶠ T : ℝ in atTop, c*LogTrack.ell T ≤
        occupation (sector S p 1 H V ∪ sector S p (-1) H V)ᶜ T := by
  have hR := w.R_pos
  have hW := w.W_nonneg
  have hlog := Real.log_nonneg (show 1 ≤ 1+R+W by linarith only [hR,hW])
  let D := 2*(1+L+Real.log (1+R+W))
  have hD : 0 < D := by unfold D; positivity
  have hδ := separation_pos S hH hV
  refine ⟨separation S H V/D,by positivity,?_⟩
  intro p i hp tr hi
  let t := crossing S p
  have hr := returns_all hp tr
  have hm := crossing_mono hr
  have ht (n : ℕ) : (n:ℝ) ≤ t n := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact arrival_nonneg hr _
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [ih,duration_ge w hp tr n,Nat.cast_nonneg (α := ℝ) (i n)]
  obtain ⟨N,hN⟩ := eventually_atTop.1 hi
  obtain ⟨K,hK⟩ := exists_nat_gt (LogTrack.ell (t 0))
  filter_upwards [eventually_ge_atTop (t (N+K+1))] with T hT
  have hex : ∃ n : ℕ, T < t (n+1) := by
    obtain ⟨j,hj⟩ := exists_nat_gt T
    exact ⟨j,hj.trans_le ((ht j).trans (hm (Nat.le_succ j)))⟩
  let n := Nat.find hex
  have hn : T < t (n+1) := Nat.find_spec hex
  have hn' : N+K+1 ≤ n := by
    by_contra! h
    exact hn.not_ge ((hm h).trans hT)
  have hlo : t n ≤ T := by
    have hh : ¬T < t (n-1+1) := Nat.find_min hex (show n-1 < n by omega)
    rwa [Nat.sub_add_cancel (by omega),not_lt] at hh
  have h₀ : 0 ≤ T := (Nat.cast_nonneg n).trans ((ht n).trans hlo)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₂ : (K:ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
  have hu : LogTrack.ell T ≤ D*n := by
    have h := hN (n+1) (by omega)
    have he := arrival_log w hp tr (n+1)
    rw [Nat.cast_succ] at h he
    unfold D
    linarith only [LogTrack.ell_mono h₀ hn.le,he,h,hK,h₁,h₂,
      mul_le_mul_of_nonneg_right h₁ hL.le,mul_le_mul_of_nonneg_right h₁ hlog]
  apply le_trans _ ((crossing_out (H := H) w hp tr hV n).trans (occ_mono _ hlo))
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  linarith only [mul_le_mul_of_nonneg_left hu hδ.le]

theorem log_obstruction {X : Type} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    {k : X → ℕ → ℕ} {a : ℝ} {C : ℝ≥0∞}
    (w : Window S R W) (hH : 0 < H) (hV : 0 < V)
    (ha : 1 < a) (hC : C ≠ ∞) (h : Pays μ A k a C) :
    ∃ c > 0, ∀ᵐ x ∂μ, x ∈ A → ∀ p : Start, Returns S.Z p → Tracks S R W (S.land p) (k x) →
      ∀ᶠ T : ℝ in atTop, c*LogTrack.ell T ≤
        occupation (sector S p 1 H V ∪ sector S p (-1) H V)ᶜ T := by
  obtain ⟨L,hL,hh⟩ := h.bounded ha hC
  obtain ⟨c,hc,hu⟩ := log_gap w hH hV hL
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with x hx
  exact fun ha p hp tr => hu p _ hp tr (hx ha)

end ThreeBody.SitnikovSize.TrackLoss

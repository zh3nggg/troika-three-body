import ThreeBody.SitnikovSize.Growth
import ThreeBody.SitnikovConstraintOpen
import ThreeBody.SitnikovTwoSided

/-! Synchronisation and stopping at the first return. -/
noncomputable section
open Real Set ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System
namespace ThreeBody.SitnikovSize

variable {S : System} {d T : ℝ} {z v w u : ℝ → ℝ} {p q : Start}

def localFactor (S : System) := exp (S.rate * slabTime S)

lemma localFactor_ge (S : System) : 1 ≤ localFactor S :=
  one_le_exp (mul_nonneg S.rate_pos.le (slabTime_pos S).le)

lemma short_sep (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    {i j : ℝ} (hij : i ≤ j) (hshort : j - i ≤ slabTime S) :
    sep z v w u j ≤ sep z v w u i * localFactor S := by
  have h1 := state_eq_of_motion (S.motion_shift hz i) (j - i)
  have h2 := state_eq_of_motion (S.motion_shift hw i) (j - i)
  simp only [add_zero, add_sub_cancel] at h1 h2
  have h3 := S.dist_state_le (d + i) (z i, v i) (w i, u i) (j - i)
  rw [h1, h2, abs_of_nonneg (sub_nonneg.mpr hij)] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hshort S.rate_pos.le)) dist_nonneg)

def flowFactor (S : System) := localFactor S * amplify S * localFactor S

lemma flowFactor_ge (S : System) : 1 ≤ flowFactor S :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (localFactor_ge S) (amplify_ge S)) (localFactor_ge S)

/-- The comparison orbit can be arbitrary. Only the reference flight needs an apex. -/
lemma Passage.end_sep (P : Passage S z v T) (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    (ht : 1 ≤ T) (hsmall : sep z v w u 0 * (flowFactor S * cost T) < 1) :
    sep z v w u T ≤ sep z v w u 0 * (flowFactor S * cost T) := by
  have h1 := short_sep hz hw P.enter_nonneg (by simpa using P.early)
  have hp := localFactor_ge S
  have hA := amplify_ge S
  have hc := cost_ge ht
  have he : sep z v w u 0 * (flowFactor S * cost T) =
      (sep z v w u 0 * localFactor S * (amplify S * cost T)) * localFactor S := by
    unfold flowFactor
    ring
  rw [he] at hsmall ⊢
  have hn : 0 ≤ sep z v w u 0 := dist_nonneg
  have hL : 0 ≤ localFactor S := by linarith
  have hC : 0 ≤ amplify S * cost T := mul_nonneg (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 hC
  have h3 := le_mul_of_one_le_right (mul_nonneg (mul_nonneg hn hL) hC) hp
  have h4 := P.high_exit hz hw (h2.trans_lt (h3.trans_lt hsmall))
  exact (short_sep hz hw P.leave_end P.late).trans (mul_le_mul_of_nonneg_right (h4.trans h2) hL)

def syncFactor (S : System) := 2 + 1 / √S.m + 1 / S.m
lemma syncFactor_ge (S : System) : 1 ≤ syncFactor S := by
  have hm := S.m_pos
  unfold syncFactor
  linarith [show 0 < 1 / √S.m by positivity, show 0 < 1 / S.m by positivity]

lemma sync_start (hq : Returns S.Z q) (h : dist p.1 q.1 ≤ 1) :
    dist ((0, p.1.2) : ℝ × ℝ) (S.Z q (p.1.1 - q.1.1), S.W q (p.1.1 - q.1.1)) ≤
      dist p.1 q.1 * syncFactor S := by
  let D := dist p.1 q.1
  let s := p.1.1 - q.1.1
  have hm := S.m_pos
  have hD : 0 ≤ D := dist_nonneg
  have hs : |s| ≤ D := by
    unfold s D
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hv : |p.1.2 - q.1.2| ≤ D := by
    unfold D
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  have h1 := (S.motion q).abs_height_sub_le s
  have h2 := (S.motion q).abs_speed_sub_le s
  rw [Z_zero, sub_zero, W_zero, abs_of_pos q.2] at h1
  rw [W_zero] at h2
  have h3 : 1 / S.m * |s| ≤ 1 / S.m := mul_le_of_le_one_right (by positivity) (hs.trans h)
  have h4 : q.1.2 + 1 / S.m * |s| ≤ syncFactor S := by
    unfold syncFactor
    linarith [speed_le_of_returns hq]
  change dist ((0, p.1.2) : ℝ × ℝ) (S.Z q s, S.W q s) ≤ D * syncFactor S
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg]
  refine max_le (h1.trans ((mul_le_mul h4 hs (abs_nonneg _)
    (by linarith [syncFactor_ge S])).trans_eq (mul_comm _ _))) ?_
  have h5 := abs_sub_le p.1.2 q.1.2 (S.W q s)
  rw [abs_sub_comm q.1.2] at h5
  have h6 : 1 + 1 / S.m ≤ syncFactor S := by
    unfold syncFactor
    linarith [show 0 < 1 / √S.m by positivity]
  linarith only [h5, hv, h2.trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / S.m)),
    mul_le_mul_of_nonneg_left h6 hD]

lemma sync_motion (S : System) (p q : Start) :
    Motion S.c p.1.1 (fun s => S.Z q (p.1.1 - q.1.1 + s))
      (fun s => S.W q (p.1.1 - q.1.1 + s)) := by
  have hh := S.motion_shift (S.motion q) (p.1.1 - q.1.1)
  rwa [add_sub_cancel] at hh

def totalFactor (S : System) := syncFactor S * flowFactor S
lemma totalFactor_ge (S : System) : 1 ≤ totalFactor S :=
  one_le_mul_of_one_le_of_one_le (syncFactor_ge S) (flowFactor_ge S)

/-- Compare the two states at the physical date of the first launch's return. -/
theorem compare_at_landing (hp : Returns S.Z p) (hq : Returns S.Z q)
    (hT : slabTime S < returnTime S.Z p) (ht : 1 ≤ returnTime S.Z p)
    (hsmall : dist p.1 q.1 * (totalFactor S * cost (returnTime S.Z p)) < 1) :
    dist ((0, -(S.land p).1.2) : ℝ × ℝ)
      (S.Z q ((S.land p).1.1 - q.1.1), S.W q ((S.land p).1.1 - q.1.1)) ≤
        dist p.1 q.1 * (totalFactor S * cost (returnTime S.Z p)) := by
  have hm := S.motion p
  obtain ⟨_, he, hpos, hw⟩ := S.launch.spec hp
  obtain ⟨P⟩ := split_flight hm (Z_zero _ _) (S.launch.pos p) hT he hpos hw
  have hd := (le_mul_of_one_le_right dist_nonneg
    (one_le_mul_of_one_le_of_one_le (totalFactor_ge S) (cost_ge ht))).trans hsmall.le
  have h1 := sync_start hq hd
  let w := fun s => S.Z q (p.1.1 - q.1.1 + s)
  let u := fun s => S.W q (p.1.1 - q.1.1 + s)
  have h2 : sep (S.Z p) (S.W p) w u 0 ≤ dist p.1 q.1 * syncFactor S := by
    simpa only [sep, w, u, add_zero, Z_zero, W_zero] using h1
  have h3 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans
    (one_le_mul_of_one_le_of_one_le (flowFactor_ge S) (cost_ge ht)))
  rw [mul_assoc, ← mul_assoc (syncFactor S)] at h3
  have h4 := P.end_sep hm (sync_motion S p q) ht (h3.trans_lt hsmall)
  have h5 := h4.trans h3
  unfold sep at h5
  dsimp only at h5
  rw [he, show p.1.1 - q.1.1 + returnTime S.Z p = (S.land p).1.1 - q.1.1 by
    rw [land_date hp]; ring] at h5
  rw [land_speed hp, neg_neg]
  exact h5

/-- Once a particle is descending, the remaining time is controlled by its height. -/
lemma remaining (hq : Returns S.Z q) {t a e : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (ht' : t ≤ returnTime S.Z q) (hz : S.Z q t ≤ e) (hw : S.W q t ≤ -a) :
    returnTime S.Z q - t ≤ e / a ∧
    |S.W q (returnTime S.Z q) - S.W q t| ≤ 1 / S.m * (e / a) := by
  obtain ⟨_, he, hpos, _⟩ := S.launch.spec hq
  have hm := S.motion q
  have hv (s) (hs : s ∈ Ioo t (returnTime S.Z q)) : S.W q s ≤ -a :=
    (hm.slowing hs.1.le fun y hy => (hpos y ⟨ht.trans_lt hy.1, hy.2.trans hs.2⟩).le).trans hw
  have h1 := mono_of_deriv (f := fun s => -(S.Z q s + a * s))
    (f' := fun s => -(S.W q s + a * 1)) ht'
    (hm.continuous_z.add (continuous_const.mul continuous_id)).neg.continuousOn
    (fun s _ => ((hm.dz s).add ((hasDerivAt_id s).const_mul a)).neg)
    fun s hs => by linarith [hv s hs]
  have h2 : returnTime S.Z q - t ≤ e / a := (le_div_iff₀ ha).mpr (by linarith)
  have h3 := (S.motion_shift hm t).abs_speed_sub_le (returnTime S.Z q - t)
  simp only [add_sub_cancel, add_zero, abs_of_nonneg (sub_nonneg.mpr ht')] at h3
  exact ⟨h2, h3.trans (mul_le_mul_of_nonneg_left h2 (by have := S.m_pos; positivity))⟩

def stopFactor (S : System) (a : ℝ) := 1 + 1 / a + 1 / S.m * (1 / a)

lemma stopFactor_bounds (S : System) {a : ℝ} (ha : 0 < a) :
    1 ≤ stopFactor S a ∧ 1 / a ≤ stopFactor S a ∧
    1 + 1 / S.m * (1 / a) ≤ stopFactor S a := by
  have hm := S.m_pos
  unfold stopFactor
  have h1 : 0 ≤ 1 / a := by positivity
  have h2 : 0 ≤ 1 / S.m * (1 / a) := by positivity
  constructor
  · linarith
  constructor <;> linarith

lemma stop_estimate (hp : Returns S.Z p) (hq : Returns S.Z q) {a : ℝ}
    (ha : 0 < a) (ha' : 2 * a ≤ (S.land p).1.2)
    (hT : slabTime S < returnTime S.Z p) (ht : 1 ≤ returnTime S.Z p)
    (horder : (S.land p).1.1 ≤ (S.land q).1.1) :
    min 1 (dist (S.land p).1 (S.land q).1) ≤
      dist p.1 q.1 * (totalFactor S * cost (returnTime S.Z p)) * stopFactor S a := by
  let e := dist p.1 q.1 * (totalFactor S * cost (returnTime S.Z p))
  obtain ⟨h1, h2, h3⟩ := stopFactor_bounds S ha
  have h4 : dist p.1 q.1 ≤ e := le_mul_of_one_le_right dist_nonneg
    (one_le_mul_of_one_le_of_one_le (totalFactor_ge S) (cost_ge ht))
  have he : 0 ≤ e := dist_nonneg.trans h4
  by_cases h : 1 ≤ e * stopFactor S a
  · exact (min_le_left _ _).trans h
  have hs : e < 1 := (le_mul_of_one_le_right he h1).trans_lt (not_le.mp h)
  have hae : e < a := (div_lt_one ha).mp (by
    rw [show e / a = e * (1 / a) by ring]
    exact (mul_le_mul_of_nonneg_left h2 he).trans_lt (not_le.mp h))
  have hc := compare_at_landing hp hq hT ht hs
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, max_le_iff] at hc
  let t := (S.land p).1.1 - q.1.1
  have htu : t ≤ returnTime S.Z q := by unfold t; rw [land_date hq] at horder; linarith
  have htl : 0 ≤ t := by
    have h5 : |p.1.1 - q.1.1| ≤ dist p.1 q.1 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_left _ _
    unfold t
    rw [land_date hp]
    linarith [(abs_le.mp (h5.trans (h4.trans hs.le))).1]
  have hz : S.Z q t ≤ e := (le_abs_self _).trans hc.1
  have hw : |-(S.land p).1.2 - S.W q t| ≤ e := hc.2
  obtain ⟨h5, h6⟩ := remaining hq ha htl htu hz (by linarith [(abs_le.mp hw).1])
  rw [show e / a = e * (1 / a) by ring] at h5 h6
  apply le_trans (min_le_right _ _)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  change _ ≤ e * stopFactor S a ∧ _ ≤ e * stopFactor S a
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr horder), land_date hq]
    unfold t at h5
    linarith only [h5, mul_le_mul_of_nonneg_left h2 he]
  · rw [land_speed hq]
    have h7 := abs_sub_le (-(S.land p).1.2) (S.W q t) (S.W q (returnTime S.Z q))
    rw [abs_sub_comm (S.W q t)] at h7
    rw [show (S.land p).1.2 - -S.W q (returnTime S.Z q) =
      -(-(S.land p).1.2 - S.W q (returnTime S.Z q)) by ring, abs_neg]
    linarith only [h7, hw, h6, mul_le_mul_of_nonneg_left h3 he]

def truncated (p q : Start) := min 1 (dist p.1 q.1)

lemma truncated_symm (p q : Start) : truncated p q = truncated q p := by
  simp only [truncated, dist_comm]

lemma truncated_nonneg (p q : Start) : 0 ≤ truncated p q := le_min zero_le_one dist_nonneg

lemma truncate_input {p q r s : Start} {B : ℝ} (hb : 1 ≤ B)
    (h : truncated r s ≤ dist p.1 q.1 * B) : truncated r s ≤ truncated p q * B := by
  rcases le_total 1 (dist p.1 q.1) with h1 | h1
  · rw [show truncated p q = min 1 (dist p.1 q.1) from rfl, min_eq_left h1, one_mul]
    exact (min_le_left _ _).trans hb
  · rwa [show truncated p q = min 1 (dist p.1 q.1) from rfl, min_eq_right h1]

/-- On every long returning branch the lifted landing map has a truncated
Lipschitz bound of order T^(5/3). T may be a common upper bound. -/
theorem landing_modulus (H : S.Symmetric) :
    ∃ T₀ ≥ (1 : ℝ), ∃ L ≥ (1 : ℝ), ∀ p q : Start,
      Returns S.Z p → Returns S.Z q →
      T₀ ≤ returnTime S.Z p → T₀ ≤ returnTime S.Z q →
      ∀ U : ℝ, returnTime S.Z p ≤ U → returnTime S.Z q ≤ U →
      truncated (S.land p) (S.land q) ≤ truncated p q * (L * cost U) := by
  obtain ⟨w, hw, C, hC⟩ := exists_slow H
  let T₀ := max 1 (max (slabTime S) C) + 1
  have ht : 1 ≤ T₀ := by unfold T₀; linarith [le_max_left (1 : ℝ) (max (slabTime S) C)]
  have hs : slabTime S < T₀ := by
    unfold T₀
    linarith [le_max_right (1 : ℝ) (max (slabTime S) C), le_max_left (slabTime S) C]
  have hc : C < T₀ := by
    unfold T₀
    linarith [le_max_right (1 : ℝ) (max (slabTime S) C), le_max_right (slabTime S) C]
  let L := totalFactor S * stopFactor S (w / 2)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (totalFactor_ge S)
    (stopFactor_bounds S (half_pos hw)).1
  have key (p q : Start) (hp : Returns S.Z p) (hq : Returns S.Z q)
      (htp : T₀ ≤ returnTime S.Z p) (horder : (S.land p).1.1 ≤ (S.land q).1.1)
      (U : ℝ) (hu : returnTime S.Z p ≤ U) :
      truncated (S.land p) (S.land q) ≤ truncated p q * (L * cost U) := by
    have hl : 2 * (w / 2) ≤ (S.land p).1.2 := by
      by_contra! hcon
      have hrev : (rev (S.land p)).1.2 ≤ w := by change (S.land p).1.2 ≤ w; linarith
      have h1 := (hC _ hrev).2
      rw [(H.returns_reverse (q := rev (S.land p)) hp rfl rfl).2] at h1
      linarith
    have h1 := stop_estimate hp hq (half_pos hw) hl (hs.trans_le htp) (ht.trans htp) horder
    apply truncate_input (one_le_mul_of_one_le_of_one_le hL (cost_ge ((ht.trans htp).trans hu)))
    refine h1.trans ?_
    rw [show dist p.1 q.1 * (totalFactor S * cost (returnTime S.Z p)) * stopFactor S (w / 2) =
      dist p.1 q.1 * (L * cost (returnTime S.Z p)) by unfold L; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (cost_mono (zero_le_one.trans (ht.trans htp)) hu) (zero_le_one.trans hL)) dist_nonneg
  refine ⟨T₀, ht, L, hL, fun p q hp hq htp htq U hup huq => ?_⟩
  rcases le_total (S.land p).1.1 (S.land q).1.1 with h | h
  · exact key p q hp hq htp h U hup
  · rw [truncated_symm, truncated_symm p]
    exact key q p hq hp htq h U huq

end ThreeBody.SitnikovSize

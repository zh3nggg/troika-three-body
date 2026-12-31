import ThreeBody.SitnikovFlow
import ThreeBody.Sitnikov

/-!
# Which launches come back?

At a fixed date the launches that come back are exactly those slower than a critical speed, the
return time grows with the speed, and the critical launch is parabolic.  When the distance of
the primaries is an even function of time, running an excursion backwards gives an excursion.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

lemma pull_nonneg {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) : 0 ≤ pull a z := by
  unfold pull; positivity

namespace Motion

variable {S : System} {t₀ : ℝ} {z v : ℝ → ℝ}

lemma continuous_z (h : Motion S.c t₀ z v) : Continuous z :=
  continuous_iff_continuousAt.mpr fun s => (h.dz s).continuousAt

lemma continuous_v (h : Motion S.c t₀ z v) : Continuous v :=
  continuous_iff_continuousAt.mpr fun s => (h.dv s).continuousAt

lemma dEnergy (h : Motion S.c t₀ z v) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (energy z v a) (z s * v s * (1 / ((z s ^ 2 + a) * √(z s ^ 2 + a))
      - 1 / ((z s ^ 2 + S.c (t₀ + s)) * √(z s ^ 2 + S.c (t₀ + s))))) s := by
  have hA : 0 < z s ^ 2 + a := by positivity
  have h1 : HasDerivAt (fun t => v t ^ 2 / 2)
      (v s * (-(z s) / ((z s ^ 2 + S.c (t₀ + s)) * √(z s ^ 2 + S.c (t₀ + s))))) s := by
    refine (((h.dv s).pow 2).div_const 2).congr_deriv ?_
    simp; ring
  have h2 : HasDerivAt (fun t => z t ^ 2 + a) (2 * z s * v s) s := by
    refine (((h.dz s).pow 2).add_const a).congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun t => 1 / √(z t ^ 2 + a))
      (-(z s * v s) / ((z s ^ 2 + a) * √(z s ^ 2 + a))) s := by
    have := (h2.sqrt hA.ne').inv (sqrt_pos.mpr hA).ne'
    simp only [one_div]
    refine this.congr_deriv ?_
    have h4 : √(z s ^ 2 + a) ≠ 0 := (sqrt_pos.mpr hA).ne'
    rw [sq_sqrt hA.le]
    field_simp
  refine (h1.sub h3).congr_deriv ?_
  ring

/-- While rising, the energy with the primaries frozen at their nearest does not decrease. -/
lemma energy_mono (h : Motion S.c t₀ z v) {s t : ℝ} (hst : s ≤ t)
    (hz : ∀ x ∈ Ioo s t, 0 ≤ z x) (hv : ∀ x ∈ Ioo s t, 0 ≤ v x) :
    energy z v S.m s ≤ energy z v S.m t := by
  refine mono_of_deriv hst
    (fun x _ => (h.dEnergy S.m_pos x).continuousAt.continuousWithinAt)
    (fun x _ => h.dEnergy S.m_pos x) fun x hx => ?_
  have hm := S.m_pos
  refine mul_nonneg (mul_nonneg (hz x hx) (hv x hx)) (sub_nonneg.mpr ?_)
  exact inv_mono (by positivity) (by linarith [S.lower (t₀ + x)])

/-- While rising, the energy with the primaries frozen at their farthest does not increase. -/
lemma energy_anti (h : Motion S.c t₀ z v) {s t : ℝ} (hst : s ≤ t)
    (hz : ∀ x ∈ Ioo s t, 0 ≤ z x) (hv : ∀ x ∈ Ioo s t, 0 ≤ v x) :
    energy z v S.M t ≤ energy z v S.M s := by
  have hM : 0 < S.M := S.m_pos.trans_le ((S.lower 0).trans (S.upper 0))
  have := mono_of_deriv (f := fun x => -energy z v S.M x) hst
    (fun x _ => (h.dEnergy hM x).neg.continuousAt.continuousWithinAt)
    (fun x _ => (h.dEnergy hM x).neg) fun x hx => ?_
  · linarith
  have hc := S.pos (t₀ + x)
  have h1 := inv_mono (A := z x ^ 2 + S.c (t₀ + x)) (B := z x ^ 2 + S.M) (by positivity)
    (by linarith [S.upper (t₀ + x)])
  have h2 := mul_nonneg (hz x hx) (hv x hx)
  nlinarith

/-- A rising motion with nonnegative frozen energy never stops rising. -/
lemma never_stops (h : Motion S.c t₀ z v) {s₀ : ℝ} (hz : 0 ≤ z s₀) (hv : 0 < v s₀)
    (hE : 0 ≤ energy z v S.m s₀) : ∀ s, s₀ ≤ s → 0 < v s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s₁, hs₁, hv₁⟩ := hcon
  set A := {s | s₀ ≤ s ∧ v s ≤ 0} with hA
  have hAc : IsClosed A := isClosed_Ici.inter (isClosed_Iic.preimage h.continuous_v)
  have hAb : BddBelow A := ⟨s₀, fun _ hx => hx.1⟩
  have hσ : sInf A ∈ A := hAc.csInf_mem ⟨s₁, hs₁, hv₁⟩ hAb
  set σ := sInf A
  have hbefore : ∀ x ∈ Ico s₀ σ, 0 < v x := fun x hx => by
    by_contra hc
    exact absurd (csInf_le hAb ⟨hx.1, not_lt.mp hc⟩) (not_le.mpr hx.2)
  have hlt : s₀ < σ := lt_of_le_of_ne hσ.1 fun he => by
    have h1 := hσ.2; rw [← he] at h1; linarith
  have hv0 : v σ = 0 := by
    refine le_antisymm hσ.2 ?_
    refine ge_of_tendsto (h.continuous_v.continuousWithinAt (s := Iio σ) (x := σ)) ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with x hx using (hbefore x ⟨hx.1.le, hx.2⟩).le
  have hz0 : ∀ x ∈ Ioo s₀ σ, 0 ≤ z x := fun x hx =>
    hz.trans (mono_of_deriv hx.1.le (fun y _ => h.continuous_z.continuousAt.continuousWithinAt)
      (fun y _ => h.dz y) fun y hy => (hbefore y ⟨hy.1.le, hy.2.trans hx.2⟩).le)
  have h1 := h.energy_mono hlt.le hz0 fun x hx => (hbefore x ⟨hx.1.le, hx.2⟩).le
  have h2 : energy z v S.m σ < 0 := by
    have hm := S.m_pos
    simp only [energy, hv0]
    have : 0 < 1 / √(z σ ^ 2 + S.m) := by positivity
    simpa using this
  linarith

lemma rising (h : Motion S.c t₀ z v) {a b : ℝ} (hab : a ≤ b) (hv : ∀ s ∈ Ioo a b, 0 ≤ v s) :
    z a ≤ z b :=
  mono_of_deriv hab (fun _ _ => h.continuous_z.continuousAt.continuousWithinAt)
    (fun y _ => h.dz y) hv

/-- Above the plane the speed decreases. -/
lemma slowing (h : Motion S.c t₀ z v) {a b : ℝ} (hab : a ≤ b) (hz : ∀ s ∈ Ioo a b, 0 ≤ z s) :
    v b ≤ v a := by
  have := mono_of_deriv (f := fun s => -v s) (f' := fun s => pull (S.c (t₀ + s)) (z s)) hab
    (fun _ _ => h.continuous_v.neg.continuousAt.continuousWithinAt)
    (fun y _ => (h.dv y).neg.congr_deriv (by simp [pull, neg_div]))
    fun y hy => pull_nonneg (S.pos _) (hz y hy)
  linarith

/-- If the speed drops at least at the rate `κ`, it drops linearly. -/
lemma speed_drop (h : Motion S.c t₀ z v) {a b κ : ℝ} (hab : a ≤ b)
    (hκ : ∀ s ∈ Ioo a b, κ ≤ pull (S.c (t₀ + s)) (z s)) : v b ≤ v a - κ * (b - a) := by
  have := mono_of_deriv (f := fun s => -v s - κ * s)
    (f' := fun s => pull (S.c (t₀ + s)) (z s) - κ) hab
    (fun _ _ => (h.continuous_v.neg.sub (by fun_prop)).continuousAt.continuousWithinAt)
    (fun y _ => (((h.dv y).neg).sub ((hasDerivAt_id y).const_mul κ)).congr_deriv
      (by simp [pull, neg_div]))
    fun y hy => sub_nonneg.mpr (hκ y hy)
  linarith

end Motion

namespace System

variable (S : System)

lemma M_pos : 0 < S.M := S.m_pos.trans_le ((S.lower 0).trans (S.upper 0))

/-- The launch at date `t` with speed `w`. -/
def start (t w : ℝ) (h : 0 < w) : Start := ⟨(t, w), h⟩

variable {S}

lemma pull_ge {a z R y : ℝ} (ha : 0 < a) (haM : a ≤ S.M) (hy : 0 < y) (hyz : y ≤ z)
    (hzR : z ≤ R) : y / ((R ^ 2 + S.M) * √(R ^ 2 + S.M)) ≤ pull a z := by
  have hz : 0 < z := hy.trans_le hyz
  have h1 : z ^ 2 + a ≤ R ^ 2 + S.M := add_le_add (pow_le_pow_left₀ hz.le hzR 2) haM
  have h2 : 0 < z ^ 2 + a := by positivity
  have h3 : 0 < √(z ^ 2 + a) := sqrt_pos.mpr h2
  exact div_le_div₀ hz.le hyz (by positivity)
    (mul_le_mul h1 (sqrt_le_sqrt h1) h3.le (h2.le.trans h1))

/-- **Slower launches come back earlier.** -/
theorem returns_of_slower {p q : Start} (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 ≤ q.1.2)
    (hq : Returns S.Z q) : Returns S.Z p ∧ returnTime S.Z p ≤ returnTime S.Z q := by
  rcases h₂.eq_or_lt with heq | hlt
  · have : p = q := Subtype.ext (Prod.ext h₁ heq)
    subst this; exact ⟨hq, le_rfl⟩
  by_contra hcon
  obtain ⟨hτ, hzτ, hqpos, -⟩ := S.launch.spec hq
  set τ := returnTime S.Z q
  have hppos : ∀ s ∈ Ioc 0 τ, 0 < S.Z p s := fun s hs => by
    by_contra hc
    have hc' := not_lt.mp hc
    exact hcon ⟨⟨s, hs.1, hc'⟩, (returnTime_le hs.1 hc').trans hs.2⟩
  have hMp := S.motion p
  have hMq : Motion S.c p.1.1 (S.Z q) (S.W q) := h₁ ▸ S.motion q
  -- the difference of heights is itself a launch
  have hD : Launch (Λ := Unit) (fun _ s => S.Z q s - S.Z p s) (fun _ s => S.W q s - S.W p s) := by
    refine ⟨fun _ => by simp, fun _ => by simpa using hlt, fun _ s => (hMq.dz s).sub (hMp.dz s),
      ?_, ?_, fun _ s hz hw => ?_⟩
    · exact (hMq.continuous_z.comp continuous_snd).sub (hMp.continuous_z.comp continuous_snd)
    · exact (hMq.continuous_v.comp continuous_snd).sub (hMp.continuous_v.comp continuous_snd)
    · have := (motion_unique hMq hMp (sub_eq_zero.mp hz) (sub_eq_zero.mp hw) 0).2
      simp only [W_zero] at this; linarith
  have hDr : Returns (fun (_ : Unit) s => S.Z q s - S.Z p s) () :=
    ⟨τ, hτ, by have := hppos τ ⟨hτ, le_rfl⟩; linarith⟩
  obtain ⟨hσ, hzσ, hDpos, hwσ⟩ := hD.spec hDr
  have hστ : returnTime (fun (_ : Unit) s => S.Z q s - S.Z p s) () ≤ τ :=
    returnTime_le hτ (by have := hppos τ ⟨hτ, le_rfl⟩; linarith)
  set σ := returnTime (fun (_ : Unit) s => S.Z q s - S.Z p s) ()
  have hpσ := hppos σ ⟨hσ, hστ⟩
  -- the Wronskian does not decrease before that moment
  have key := mono_of_deriv (f := fun s => S.Z p s * S.W q s - S.Z q s * S.W p s)
    (f' := fun s => S.Z p s * S.Z q s *
      (1 / ((S.Z p s ^ 2 + S.c (p.1.1 + s)) * √(S.Z p s ^ 2 + S.c (p.1.1 + s)))
        - 1 / ((S.Z q s ^ 2 + S.c (p.1.1 + s)) * √(S.Z q s ^ 2 + S.c (p.1.1 + s))))) hσ.le
    (fun s _ => ((hMp.continuous_z.mul hMq.continuous_v).sub
      (hMq.continuous_z.mul hMp.continuous_v)).continuousAt.continuousWithinAt)
    (fun s _ => (((hMp.dz s).mul (hMq.dv s)).sub ((hMq.dz s).mul (hMp.dv s))).congr_deriv
      (by ring))
    fun s hs => ?_
  · simp only [Z_zero, zero_mul, sub_zero] at key
    have h3 : S.Z q σ = S.Z p σ := by linarith
    rw [h3] at key
    nlinarith
  · have hc := S.pos (p.1.1 + s)
    have h3 := hppos s ⟨hs.1, hs.2.le.trans hστ⟩
    have h4 := hDpos s hs
    refine mul_nonneg (mul_nonneg h3.le (by linarith)) (sub_nonneg.mpr ?_)
    refine inv_mono (by positivity) (add_le_add_left (pow_le_pow_left₀ h3.le (by linarith) 2) _)

/-- Fast launches do not come back. -/
theorem not_returns_of_fast {p : Start} (h : 1 / √S.m ≤ p.1.2 ^ 2 / 2) : ¬ Returns S.Z p := by
  rintro ⟨s, hs, hz⟩
  have hM := S.motion p
  have hE : 0 ≤ energy (S.Z p) (S.W p) S.m 0 := by simp [energy]; simpa using h
  have hv := hM.never_stops (s₀ := 0) (by simp) (by simpa using p.2) hE
  have := S.launch.strictMonoOn (p := p) (a := 0) (b := s) (fun t ht => hv t ht.1)
    ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs
  simp only [Z_zero] at this; linarith

section NoReturn

variable {p : Start} (hp : ¬ Returns S.Z p)

include hp

lemma pos_of_not_returns {s : ℝ} (hs : 0 < s) : 0 < S.Z p s := by
  by_contra hc; exact hp ⟨s, hs, not_lt.mp hc⟩

lemma nonneg_of_not_returns {s : ℝ} (hs : 0 ≤ s) : 0 ≤ S.Z p s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  · exact (pos_of_not_returns hp hs).le

/-- A motion that does not come back never stops rising. -/
lemma speed_pos_of_not_returns {s : ℝ} (hs : 0 ≤ s) : 0 < S.W p s := by
  have hM := S.motion p
  by_contra hc
  have hc' := not_lt.mp hc
  have hs0 : 0 < s := lt_of_le_of_ne hs fun he => by
    rw [← he] at hc'; simp only [W_zero] at hc'; linarith [p.2]
  -- one unit of time later the speed is strictly negative
  have hneg : S.W p (s + 1) < 0 := by
    have hcont : ContinuousOn (S.Z p) (Icc s (s + 1)) := hM.continuous_z.continuousOn
    obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith)) hcont
    obtain ⟨y, hy, hymax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hcont
    have hxp := pos_of_not_returns hp (hs0.trans_le hx.1)
    have := hM.speed_drop (a := s) (b := s + 1)
      (κ := S.Z p x / ((S.Z p y ^ 2 + S.M) * √(S.Z p y ^ 2 + S.M))) (by linarith) fun t ht =>
        pull_ge (S.pos _) (S.upper _) hxp (hxmin ⟨ht.1.le, ht.2.le⟩) (hymax ⟨ht.1.le, ht.2.le⟩)
    have hM0 := S.M_pos
    have : 0 < S.Z p x / ((S.Z p y ^ 2 + S.M) * √(S.Z p y ^ 2 + S.M)) := by positivity
    nlinarith
  -- so the height falls at least linearly
  set δ := -S.W p (s + 1) with hδ
  have hδ0 : 0 < δ := by linarith
  set T := S.Z p (s + 1) / δ + 1 with hT
  have hz1 := pos_of_not_returns hp (show 0 < s + 1 by linarith)
  have hT0 : 0 < T := by positivity
  have := mono_of_deriv (f := fun x => -S.Z p x - δ * x) (f' := fun x => -S.W p x - δ)
    (a := s + 1) (b := s + 1 + T) (by linarith)
    (fun _ _ => (hM.continuous_z.neg.sub (by fun_prop)).continuousAt.continuousWithinAt)
    (fun y _ => (((hM.dz y).neg).sub ((hasDerivAt_id y).const_mul δ)).congr_deriv (by simp))
    fun y hy => by
      have := hM.slowing (a := s + 1) (b := y) hy.1.le fun x hx =>
        (pos_of_not_returns hp (by linarith [hx.1])).le
      linarith
  have h2 := pos_of_not_returns hp (show 0 < s + 1 + T by linarith)
  have h3 : δ * T = S.Z p (s + 1) + δ := by rw [hT]; field_simp
  nlinarith

lemma height_mono_of_not_returns {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : S.Z p s ≤ S.Z p t :=
  (S.motion p).rising hst fun _ hx => (speed_pos_of_not_returns hp (hs.trans hx.1.le)).le

/-- A motion that does not come back goes to infinity. -/
lemma tendsto_height_of_not_returns : Tendsto (S.Z p) atTop atTop := by
  rw [tendsto_atTop]
  intro R
  have hM := S.motion p
  obtain ⟨s, hs, hsR⟩ : ∃ s, 0 ≤ s ∧ R ≤ S.Z p s := by
    by_contra hcon
    push Not at hcon
    have hz1 := pos_of_not_returns hp one_pos
    have hM0 := S.M_pos
    set κ := S.Z p 1 / ((R ^ 2 + S.M) * √(R ^ 2 + S.M)) with hκ
    have hκ0 : 0 < κ := by positivity
    set T := S.W p 1 / κ + 1 with hT
    have hT0 : 0 < T := by have := speed_pos_of_not_returns hp zero_le_one; positivity
    have := hM.speed_drop (a := 1) (b := 1 + T) (κ := κ) (by linarith) fun t ht =>
      pull_ge (S.pos _) (S.upper _) hz1 (height_mono_of_not_returns hp zero_le_one ht.1.le)
        (hcon t (by linarith [ht.1])).le
    have h2 := speed_pos_of_not_returns hp (show 0 ≤ 1 + T by linarith)
    have h3 : κ * T = S.W p 1 + κ := by rw [hT]; field_simp
    have h4 : κ * (1 + T - 1) = κ * T := by ring
    linarith
  filter_upwards [eventually_ge_atTop s] with t ht
  exact hsR.trans (height_mono_of_not_returns hp hs ht)

end NoReturn

/-- If a motion does not come back and its speed stays above a positive bound, then nearby
motions do not come back either. -/
lemma eventually_not_returns {p : Start} (hp : ¬ Returns S.Z p) {ε : ℝ} (hε : 0 < ε)
    (hv : ∀ s, 0 ≤ s → ε ≤ S.W p s) : ∀ᶠ q in 𝓝 p, ¬ Returns S.Z q := by
  obtain ⟨s, hs1, hs0⟩ := (((tendsto_height_of_not_returns hp).eventually
    (eventually_gt_atTop (2 / ε ^ 2))).and (eventually_gt_atTop 0)).exists
  have hz : 0 < S.Z p s := pos_of_not_returns hp hs0
  have hm := S.m_pos
  have hE : 0 < energy (S.Z p) (S.W p) S.m s := by
    have h1 : 1 / √(S.Z p s ^ 2 + S.m) ≤ 1 / S.Z p s :=
      one_div_le_one_div_of_le hz (le_sqrt_of_sq_le (by linarith))
    have h2 : 1 / S.Z p s < ε ^ 2 / 2 := by
      rw [div_lt_div_iff₀ hz two_pos]
      rw [div_lt_iff₀ (by positivity)] at hs1; linarith
    have h3 : ε ^ 2 ≤ S.W p s ^ 2 := pow_le_pow_left₀ hε.le (hv s hs0.le) 2
    simp only [energy]; linarith
  have hcZ : Continuous fun q => S.Z q s :=
    S.launch.contZ.comp (by fun_prop : Continuous fun q : Start => (q, s))
  have hcW : Continuous fun q => S.W q s :=
    S.launch.contW.comp (by fun_prop : Continuous fun q : Start => (q, s))
  have hcE : Continuous fun q => energy (S.Z q) (S.W q) S.m s := by
    unfold energy
    refine ((hcW.pow 2).div_const 2).sub (continuous_const.div (by fun_prop) fun q => ?_)
    positivity
  filter_upwards [hcE.continuousAt.eventually (lt_mem_nhds hE),
    hcW.continuousAt.eventually (lt_mem_nhds (hε.trans_le (hv s hs0.le))),
    S.launch.eventually_pos (p := p) (t := s) fun x hx => pos_of_not_returns hp hx.1]
    with q hq1 hq2 hq3
  rintro ⟨t, ht, hzt⟩
  have hMq := S.motion q
  rcases le_total t s with hts | hst
  · linarith [hq3 t ⟨ht, hts⟩]
  · have hzs := hq3 s ⟨hs0, le_rfl⟩
    have h1 := hMq.never_stops hzs.le hq2 hq1.le
    have := hMq.rising hst fun x hx => (h1 x hx.1.le).le
    linarith

/-- Slow launches come back. -/
lemma returns_of_slow {p : Start} (h : p.1.2 ^ 2 / 2 < 1 / √S.M) : Returns S.Z p := by
  by_contra hp
  have hM := S.motion p
  have hM0 := S.M_pos
  set δ := 1 / √S.M - p.1.2 ^ 2 / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨s, hs1, hs0⟩ := (((tendsto_height_of_not_returns hp).eventually
    (eventually_gt_atTop (1 / δ))).and (eventually_gt_atTop 0)).exists
  have h1 := hM.energy_anti (s := 0) (t := s) hs0.le
    (fun x hx => (pos_of_not_returns hp hx.1).le)
    fun x hx => (speed_pos_of_not_returns hp hx.1.le).le
  have hz : 0 < S.Z p s := pos_of_not_returns hp hs0
  have h2 : 1 / √(S.Z p s ^ 2 + S.M) ≤ 1 / S.Z p s :=
    one_div_le_one_div_of_le hz (le_sqrt_of_sq_le (by linarith))
  have h3 : 1 / S.Z p s < δ := by
    rw [div_lt_iff₀ hz]; rw [div_lt_iff₀ hδ0] at hs1; linarith
  simp only [energy, Z_zero, W_zero] at h1
  have h4 : √((0 : ℝ) ^ 2 + S.M) = √S.M := by simp
  rw [h4] at h1
  have h5 := sq_nonneg (S.W p s)
  linarith

/-- **The critical launch at a given date.**  Slower launches come back; the critical one does
not, and it is parabolic. -/
theorem exists_critical (t : ℝ) : ∃ p : Start, p.1.1 = t ∧ ¬ Returns S.Z p ∧
    (∀ q : Start, q.1.1 = t → q.1.2 < p.1.2 → Returns S.Z q) ∧
    Parabolic (fun s => S.c (t + s)) (S.Z p) (S.W p) := by
  have hM0 := S.M_pos
  have hm0 := S.m_pos
  set A := {w | ∃ h : 0 < w, Returns S.Z (start t w h)} with hA
  have hAbdd : BddAbove A := by
    refine ⟨2 / √S.m + 2, ?_⟩
    rintro w ⟨hw, hr⟩
    by_contra hcon
    push Not at hcon
    refine not_returns_of_fast (p := start t w hw) ?_ hr
    show 1 / √S.m ≤ w ^ 2 / 2
    have h1 : 0 < 1 / √S.m := by positivity
    have h2 : 2 / √S.m = 2 * (1 / √S.m) := by ring
    rw [h2] at hcon
    nlinarith
  -- a slow launch
  obtain ⟨w₀, hw₀, hw₀A⟩ : ∃ w₀, 0 < w₀ ∧ w₀ ∈ A := by
    refine ⟨min 1 (1 / √S.M), by positivity, by positivity, returns_of_slow ?_⟩
    show (min 1 (1 / √S.M)) ^ 2 / 2 < 1 / √S.M
    have h1 : 0 < min 1 (1 / √S.M) := by positivity
    have h2 := min_le_left 1 (1 / √S.M)
    have h3 := min_le_right 1 (1 / √S.M)
    nlinarith
  set w := sSup A with hw
  have hww : w₀ ≤ w := le_csSup hAbdd hw₀A
  have hw0 : 0 < w := hw₀.trans_le hww
  let p := start t w hw0
  have hbelow : ∀ q : Start, q.1.1 = t → q.1.2 < w → Returns S.Z q := by
    intro q hq1 hq2
    obtain ⟨u, ⟨hu0, hu⟩, hqu⟩ := exists_lt_of_lt_csSup ⟨w₀, hw₀A⟩ hq2
    exact (returns_of_slower (q := start t u hu0) hq1 hqu.le hu).1
  -- the family of launches at the date `t`
  have hcurve : ∀ {P : Start → Prop}, (∀ᶠ q in 𝓝 p, P q) →
      ∀ᶠ u in 𝓝 w, ∀ hu : 0 < u, P (start t u hu) := by
    intro P hP
    have h1 : Tendsto (fun u : ℝ => start t (max u (w / 2)) (lt_max_of_lt_right (by linarith)))
        (𝓝 w) (𝓝 p) := by
      have hc : Continuous fun u : ℝ =>
          start t (max u (w / 2)) (lt_max_of_lt_right (by linarith)) :=
        Continuous.subtype_mk (by fun_prop) _
      have h2 : start t (max w (w / 2)) (lt_max_of_lt_right (by linarith)) = p := by
        refine Subtype.ext (Prod.ext rfl ?_)
        exact max_eq_left (by linarith)
      have := hc.tendsto w
      rwa [h2] at this
    filter_upwards [h1.eventually hP, lt_mem_nhds (show w / 2 < w by linarith)] with u hu1 hu2 hu3
    have h2 : start t (max u (w / 2)) (lt_max_of_lt_right (by linarith)) = start t u hu3 :=
      Subtype.ext (Prod.ext rfl (max_eq_left hu2.le))
    rwa [h2] at hu1
  have hnot : ¬ Returns S.Z p := by
    intro hr
    have h1 := hcurve (S.launch.isOpen_returns.mem_nhds hr)
    obtain ⟨u, hu1, hu2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi w))).exists
    have hu2' : w < u := hu2
    exact absurd (le_csSup hAbdd ⟨hw0.trans hu2', hu1 (hw0.trans hu2')⟩) (not_le.mpr hu2')
  have hMp := S.motion p
  refine ⟨p, rfl, hnot, hbelow, S.Z_zero p, hMp.dz, hMp.dv,
    fun s hs => speed_pos_of_not_returns hnot hs, ?_, tendsto_height_of_not_returns hnot⟩
  -- the speed tends to zero
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun ε hε => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with s hs
    exact ha.trans (speed_pos_of_not_returns hnot hs)
  · obtain ⟨s, hs, hsε⟩ : ∃ s, 0 ≤ s ∧ S.W p s < ε := by
      by_contra hcon
      push Not at hcon
      have h1 := hcurve (eventually_not_returns hnot hε hcon)
      obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := (((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio w))).and
        ((lt_mem_nhds hw0).filter_mono nhdsWithin_le_nhds)).exists
      exact hu1 hu3 (hbelow _ rfl hu2)
    filter_upwards [eventually_ge_atTop s] with t' ht'
    exact (hMp.slowing ht' fun x hx =>
      nonneg_of_not_returns hnot (hs.trans hx.1.le)).trans_lt hsε

end System

end ThreeBody.Sitnikov

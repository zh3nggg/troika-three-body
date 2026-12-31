import ThreeBody.SitnikovConstraint

/-!
# Hyperbolic escapes are open, and dense among all escapes

A launch faster than a launch that does not come back keeps a positive speed for ever
(`exists_escape_speed`).  With the openness of the return map this shows that every escaping
launch is a limit of launches that escape hyperbolically, which form an open set.  Hence the
oscillatory launches are nowhere dense.
-/

open Set Filter Topology Real MeasureTheory

namespace ThreeBody.Sitnikov

/-- Above the height `√a` the attraction decreases with the height. -/
lemma pull_anti {a y z : ℝ} (ha : 0 < a) (hy : 0 < y) (hya : a ≤ y ^ 2) (hyz : y ≤ z) :
    pull a z ≤ pull a y := by
  have hz : 0 < z := hy.trans_le hyz
  have hA : 0 < y ^ 2 + a := by positivity
  have hB : 0 < z ^ 2 + a := by positivity
  have hrA : 0 < √(y ^ 2 + a) := sqrt_pos.mpr hA
  have hrB : 0 < √(z ^ 2 + a) := sqrt_pos.mpr hB
  have h1 : √(y ^ 2 + a) ≤ √(z ^ 2 + a) := sqrt_le_sqrt (by nlinarith)
  have h2 : z * (y ^ 2 + a) ≤ y * (z ^ 2 + a) := by
    have h3 : a ≤ y * z := hya.trans (by nlinarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr h3)]
  unfold pull
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc, ← mul_assoc]
  exact mul_le_mul h2 h1 hrA.le (by positivity)

namespace System

variable {S : System}

/-- A launch faster than one that does not come back stays ahead of it, and the Wronskian of the
two motions is nonnegative. -/
lemma ahead_of_faster {p q : Start} (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 < q.1.2)
    (hp : ¬ Returns S.Z p) {s : ℝ} (hs : 0 < s) :
    S.Z p s < S.Z q s ∧ 0 ≤ S.Z p s * S.W q s - S.Z q s * S.W p s := by
  have hMp := S.motion p
  have hMq : Motion S.c p.1.1 (S.Z q) (S.W q) := h₁ ▸ S.motion q
  -- as long as the faster motion is ahead, the Wronskian does not decrease
  have key : ∀ t, 0 < t → (∀ r ∈ Ioo 0 t, S.Z p r < S.Z q r) →
      0 ≤ S.Z p t * S.W q t - S.Z q t * S.W p t := by
    intro t ht hlt
    have := mono_of_deriv (f := fun s => S.Z p s * S.W q s - S.Z q s * S.W p s)
      (f' := fun s => S.Z p s * S.Z q s *
        (1 / ((S.Z p s ^ 2 + S.c (p.1.1 + s)) * √(S.Z p s ^ 2 + S.c (p.1.1 + s)))
          - 1 / ((S.Z q s ^ 2 + S.c (p.1.1 + s)) * √(S.Z q s ^ 2 + S.c (p.1.1 + s))))) ht.le
      (fun s _ => ((hMp.continuous_z.mul hMq.continuous_v).sub
        (hMq.continuous_z.mul hMp.continuous_v)).continuousAt.continuousWithinAt)
      (fun s _ => (((hMp.dz s).mul (hMq.dv s)).sub ((hMq.dz s).mul (hMp.dv s))).congr_deriv
        (by ring))
      fun r hr => ?_
    · simpa using this
    · have hc := S.pos (p.1.1 + r)
      have h3 := pos_of_not_returns hp hr.1
      have h4 := hlt r hr
      refine mul_nonneg (mul_nonneg h3.le (h3.trans h4).le) (sub_nonneg.mpr ?_)
      exact inv_mono (by positivity)
        (add_le_add_left (pow_le_pow_left₀ h3.le h4.le 2) _)
  have hD : Launch (Λ := Unit) (fun _ s => S.Z q s - S.Z p s) (fun _ s => S.W q s - S.W p s) := by
    refine ⟨fun _ => by simp, fun _ => by simpa using h₂, fun _ s => (hMq.dz s).sub (hMp.dz s),
      ?_, ?_, fun _ s hz hw => ?_⟩
    · exact (hMq.continuous_z.comp continuous_snd).sub (hMp.continuous_z.comp continuous_snd)
    · exact (hMq.continuous_v.comp continuous_snd).sub (hMp.continuous_v.comp continuous_snd)
    · have := (motion_unique hMq hMp (sub_eq_zero.mp hz) (sub_eq_zero.mp hw) 0).2
      simp only [W_zero] at this; linarith
  have hno : ¬ Returns (fun (_ : Unit) s => S.Z q s - S.Z p s) () := by
    intro hr
    obtain ⟨hσ, hzσ, hpos, hwσ⟩ := hD.spec hr
    set σ := returnTime (fun (_ : Unit) s => S.Z q s - S.Z p s) ()
    have h1 := key σ hσ fun r hr => by linarith [hpos r hr]
    have h2 : S.Z q σ = S.Z p σ := by linarith
    have h3 := pos_of_not_returns hp hσ
    rw [h2] at h1
    nlinarith
  have hlt : ∀ r, 0 < r → S.Z p r < S.Z q r := fun r hr => by
    by_contra hc
    exact hno ⟨r, hr, by linarith [not_lt.mp hc]⟩
  exact ⟨hlt s hs, key s hs fun r hr => hlt r hr.1⟩

/-- **A launch faster than one that does not come back keeps a positive speed for ever.** -/
theorem exists_escape_speed {p q : Start} (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 < q.1.2)
    (hp : ¬ Returns S.Z p) : ¬ Returns S.Z q ∧ ∃ ε > 0, ∀ s, 0 ≤ s → ε ≤ S.W q s := by
  have hq : ¬ Returns S.Z q := fun h => hp (returns_of_slower h₁ h₂.le h).1
  refine ⟨hq, ?_⟩
  have hMp := S.motion p
  have hMq : Motion S.c p.1.1 (S.Z q) (S.W q) := h₁ ▸ S.motion q
  have hM0 := S.M_pos
  obtain ⟨s₀, h3, hs₀⟩ := (((tendsto_height_of_not_returns hp).eventually
    (eventually_ge_atTop (S.M + 1))).and (eventually_gt_atTop 0)).exists
  obtain ⟨h4, h5⟩ := ahead_of_faster h₁ h₂ hp hs₀
  have hz := pos_of_not_returns hp hs₀
  have hv := speed_pos_of_not_returns hp hs₀.le
  -- at `s₀` the faster motion is still faster
  have h6 : S.W p s₀ < S.W q s₀ := by
    by_contra hc
    have h7 : S.Z p s₀ * S.W q s₀ ≤ S.Z p s₀ * S.W p s₀ :=
      mul_le_mul_of_nonneg_left (not_lt.mp hc) hz.le
    nlinarith
  refine ⟨S.W q s₀ - S.W p s₀, by linarith, fun s hs => ?_⟩
  rcases le_total s s₀ with h | h
  · have := hMq.slowing h fun x hx => nonneg_of_not_returns hq (hs.trans hx.1.le)
    linarith
  · -- from then on the difference of the speeds does not decrease
    have key := mono_of_deriv (f := fun s => S.W q s - S.W p s)
      (f' := fun s => -pull (S.c (p.1.1 + s)) (S.Z q s) - -pull (S.c (p.1.1 + s)) (S.Z p s)) h
      (fun _ _ => (hMq.continuous_v.sub hMp.continuous_v).continuousAt.continuousWithinAt)
      (fun x _ => (hMq.dv' x).sub (hMp.dv' x)) fun x hx => ?_
    · have := speed_pos_of_not_returns hp (hs₀.le.trans h)
      linarith
    · have hx0 : 0 < x := hs₀.trans hx.1
      have h8 := height_mono_of_not_returns hp hs₀.le hx.1.le
      have h9 : S.c (p.1.1 + x) ≤ S.Z p x ^ 2 := by
        have := S.upper (p.1.1 + x)
        nlinarith
      have := pull_anti (S.pos _) (hz.trans_le h8) h9 (ahead_of_faster h₁ h₂ hp hx0).1.le
      linarith

variable (S)

/-- Launches that do not come back and keep a positive speed. -/
def hyperbolic : Set Start := {p | ¬ Returns S.Z p ∧ ∃ ε > 0, ∀ s, 0 ≤ s → ε ≤ S.W p s}

variable {S}

/-- The launch at the same date with the speed changed by `u`, as long as this makes sense. -/
lemma tendsto_change_speed (q : Start) :
    Tendsto (fun u : ℝ => (⟨(q.1.1, max (q.1.2 + u) (q.1.2 / 2)),
      lt_max_of_lt_right (half_pos q.2)⟩ : Start)) (𝓝 0) (𝓝 q) := by
  have hq := q.2
  have hc : Continuous fun u : ℝ => (⟨(q.1.1, max (q.1.2 + u) (q.1.2 / 2)),
      lt_max_of_lt_right (half_pos q.2)⟩ : Start) := Continuous.subtype_mk (by fun_prop) _
  have h := hc.tendsto 0
  have h0 : (⟨(q.1.1, max (q.1.2 + 0) (q.1.2 / 2)),
      lt_max_of_lt_right (half_pos q.2)⟩ : Start) = q := by
    refine Subtype.ext (Prod.ext rfl ?_)
    show max (q.1.2 + 0) (q.1.2 / 2) = q.1.2
    rw [add_zero]; exact max_eq_left (by linarith)
  rwa [h0] at h

/-- The hyperbolic launches are the interior of the launches that do not come back. -/
theorem hyperbolic_eq_interior : S.hyperbolic = interior {p | ¬ Returns S.Z p} := by
  ext q
  rw [mem_interior_iff_mem_nhds]
  constructor
  · rintro ⟨h, ε, hε, hv⟩
    exact eventually_not_returns h hε hv
  · intro h
    have hq := q.2
    have h1 := (tendsto_change_speed q).eventually h
    obtain ⟨u, hu1, hu2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have hu2' : u < 0 := hu2
    exact exists_escape_speed (q := q) (p := ⟨(q.1.1, max (q.1.2 + u) (q.1.2 / 2)),
      lt_max_of_lt_right (half_pos q.2)⟩) rfl (max_lt (by linarith) (by linarith)) hu1

lemma isOpen_hyperbolic : IsOpen S.hyperbolic := by
  rw [hyperbolic_eq_interior]; exact isOpen_interior

/-- Every launch that does not come back is a limit of hyperbolic ones. -/
lemma exists_hyperbolic {q : Start} (hq : ¬ Returns S.Z q) {U : Set Start} (hU : U ∈ 𝓝 q) :
    ∃ q' ∈ U, q' ∈ S.hyperbolic := by
  have hq0 := q.2
  have h1 := (tendsto_change_speed q).eventually hU
  obtain ⟨u, hu1, hu2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hu2' : 0 < u := hu2
  exact ⟨_, hu1, exists_escape_speed (p := q) rfl
    (lt_max_of_lt_left (by linarith : q.1.2 < q.1.2 + u)) hq⟩

/-! ### The return map is open -/

/-- Time reversal of launches. -/
def rev (p : Start) : Start := ⟨(-p.1.1, p.1.2), p.2⟩

@[simp] lemma rev_rev (p : Start) : rev (rev p) = p :=
  Subtype.ext (Prod.ext (neg_neg _) rfl)

lemma continuous_rev : Continuous rev := Continuous.subtype_mk (by fun_prop) _

/-- The return map run backwards is conjugate to itself by time reversal. -/
theorem Symmetric.land_rev_land (H : S.Symmetric) {p : Start} (h : Returns S.Z p) :
    Returns S.Z (rev (S.land p)) ∧ S.land (rev (S.land p)) = rev p := by
  obtain ⟨hq, ht⟩ := H.returns_reverse (q := rev (S.land p)) h rfl rfl
  obtain ⟨hτ, hz, hpos, -⟩ := S.launch.spec h
  have hM := S.motion p
  set τ := returnTime S.Z p with hτdef
  have h1 : (rev (S.land p)).1.1 = -(p.1.1 + τ) := by
    show -(S.land p).1.1 = _; rw [land_date h]
  have h2 : (rev (S.land p)).1.2 = -S.W p τ := land_speed h
  have h3 : Motion S.c (rev (S.land p)).1.1 (fun s => S.Z p (τ - s))
      (fun s => -S.W p (τ - s)) := by
    refine ⟨fun s => ((hM.dz (τ - s)).comp_const_sub τ s), fun s => ?_⟩
    refine ((hM.dv (τ - s)).comp_const_sub τ s).neg.congr_deriv ?_
    have : S.c ((rev (S.land p)).1.1 + s) = S.c (p.1.1 + (τ - s)) := by
      rw [h1, ← H.even (p.1.1 + (τ - s))]; congr 1; ring
    rw [this]; ring
  have h4 := (eq_Z h3 (by simpa using hz) (p := rev (S.land p)) rfl (by simp [h2]) τ).2
  refine ⟨hq, Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [land_date hq, ht, h1]
    show -(p.1.1 + τ) + τ = -p.1.1
    ring
  · rw [land_speed hq, ht, ← h4]
    show - -S.W p (τ - τ) = p.1.2
    simp

/-- **The return map is open.** -/
lemma Symmetric.image_land_mem_nhds (H : S.Symmetric) {p : Start} (h : Returns S.Z p)
    {K : Set Start} (hK : K ∈ 𝓝 p) : S.land '' K ∈ 𝓝 (S.land p) := by
  obtain ⟨h1, h2⟩ := H.land_rev_land h
  have hc : ContinuousAt (fun q => rev (S.land (rev q))) (S.land p) :=
    continuous_rev.continuousAt.comp
      ((continuousAt_land h1).comp (f := rev) continuous_rev.continuousAt)
  have h3 : ∀ᶠ q in 𝓝 (S.land p), rev (S.land (rev q)) ∈ K := by
    refine hc.eventually_mem ?_
    show K ∈ 𝓝 (rev (S.land (rev (S.land p))))
    rw [h2, rev_rev]; exact hK
  have h4 : ∀ᶠ q in 𝓝 (S.land p), Returns S.Z (rev q) :=
    continuous_rev.continuousAt.eventually (S.launch.isOpen_returns.mem_nhds h1)
  filter_upwards [h3, h4] with q hq1 hq2
  exact ⟨_, hq1, by rw [(H.land_rev_land hq2).2, rev_rev]⟩

lemma Symmetric.image_iterate_mem_nhds (H : S.Symmetric) {p : Start} {n : ℕ}
    (h : ∀ i < n, Returns S.Z (S.land^[i] p)) {K : Set Start} (hK : K ∈ 𝓝 p) :
    S.land^[n] '' K ∈ 𝓝 (S.land^[n] p) := by
  induction n with
  | zero => simpa using hK
  | succ n ih =>
    rw [Function.iterate_succ', image_comp]
    exact H.image_land_mem_nhds (h n n.lt_succ_self) (ih fun i hi => h i (hi.trans n.lt_succ_self))

/-! ### Escapes -/

variable (S)

/-- Launches that escape with positive speed after finitely many returns. -/
def escapingHyperbolic : Set Start := {p | ∃ n, S.land^[n] p ∈ S.hyperbolic}

variable {S}

lemma escapingHyperbolic_subset : S.escapingHyperbolic ⊆ S.escaping :=
  fun _ ⟨n, hn⟩ => ⟨n, hn.1⟩

lemma land_of_not_returns {p : Start} (h : ¬ Returns S.Z p) : S.land p = p := by
  simp [land, h]

/-- After the last return the iteration of the return map stands still. -/
lemma exists_last {p : Start} {n : ℕ} (h : ¬ Returns S.Z (S.land^[n] p)) :
    ∃ k, (∀ i < k, Returns S.Z (S.land^[i] p)) ∧ S.land^[n] p = S.land^[k] p := by
  classical
  have hex : ∃ n, ¬ Returns S.Z (S.land^[n] p) := ⟨n, h⟩
  refine ⟨Nat.find hex, fun i hi => not_not.mp (Nat.find_min hex hi), ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.find_min' hex h)
  have hfix : Function.IsFixedPt S.land (S.land^[Nat.find hex] p) :=
    land_of_not_returns (Nat.find_spec hex)
  conv_lhs => rw [hj, add_comm, Function.iterate_add_apply]
  exact hfix.iterate j

lemma isOpen_escapingHyperbolic : IsOpen S.escapingHyperbolic := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨n, hn⟩
  obtain ⟨k, hk, hnk⟩ := exists_last hn.1
  rw [hnk] at hn
  filter_upwards [(continuousAt_iterate_land hk).eventually (isOpen_hyperbolic.mem_nhds hn)]
    with q hq using ⟨k, hq⟩

/-- **Every escaping launch is a limit of launches that escape hyperbolically.** -/
theorem Symmetric.escaping_subset_closure (H : S.Symmetric) :
    S.escaping ⊆ closure S.escapingHyperbolic := by
  rintro p ⟨n, hn⟩
  obtain ⟨k, hk, hnk⟩ := exists_last hn
  rw [hnk] at hn
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨_, ⟨p', hp', rfl⟩, h⟩ := exists_hyperbolic hn (H.image_iterate_mem_nhds hk hU)
  exact ⟨p', hp', k, h⟩

lemma disjoint_escaping_oscillatory : Disjoint S.escaping S.oscillatory :=
  Set.disjoint_left.mpr fun _ ⟨n, hn⟩ h => hn (h.1 n)

/-- Every oscillatory launch is a limit of launches that escape hyperbolically. -/
theorem Gates.oscillatory_subset_closure_hyperbolic (g : S.Gates) (H : S.Symmetric) :
    S.oscillatory ⊆ closure S.escapingHyperbolic :=
  (g.oscillatory_subset_closure H).trans
    (closure_minimal H.escaping_subset_closure isClosed_closure)

/-- **The oscillatory launches are nowhere dense.** -/
theorem Gates.interior_closure_oscillatory (g : S.Gates) (H : S.Symmetric) :
    interior (closure S.oscillatory) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨q, hqO, hqA⟩ := mem_closure_iff.mp (interior_subset hp) _ isOpen_interior hp
  obtain ⟨r, hrO, hrE⟩ := mem_closure_iff.mp (g.oscillatory_subset_closure_hyperbolic H hqA) _
    isOpen_interior hqO
  obtain ⟨t, htE, htA⟩ := mem_closure_iff.mp (interior_subset hrO) _
    isOpen_escapingHyperbolic hrE
  exact Set.disjoint_left.mp disjoint_escaping_oscillatory (escapingHyperbolic_subset htE) htA

end System

end ThreeBody.Sitnikov

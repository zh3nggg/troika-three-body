import ThreeBody.SitnikovOscillation

/-!
# Prescribing all crossings, past and future

By compactness the one-sided theorem extends to sequences of years indexed by `ℤ`.  In
particular, for every eccentricity there are motions that oscillate both in the past and in the
future.  This is the existence part of the Alekseev--Moser theorem, without smallness of the
eccentricity and without exceptional values.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

namespace System

variable {S : System}

/-- Landing is injective. -/
lemma land_injective {p q : Start} (hp : Returns S.Z p) (hq : Returns S.Z q)
    (h : S.land p = S.land q) : p = q := by
  wlog hle : returnTime S.Z p ≤ returnTime S.Z q generalizing p q
  · exact (this hq hp h.symm (not_le.mp hle).le).symm
  have hdate : p.1.1 + returnTime S.Z p = q.1.1 + returnTime S.Z q := by
    rw [← land_date hp, ← land_date hq, h]
  -- the motion of `q` passes through the launch `p`
  have hZ (s : ℝ) : S.Z q (returnTime S.Z q - returnTime S.Z p + s) = S.Z p s := by
    have h1 := (Z_after hq (s - returnTime S.Z p)).1
    have h2 := (Z_after hp (s - returnTime S.Z p)).1
    rw [← h, ← h2] at h1
    have h3 : returnTime S.Z q + (s - returnTime S.Z p)
        = returnTime S.Z q - returnTime S.Z p + s := by ring
    have h4 : returnTime S.Z p + (s - returnTime S.Z p) = s := by ring
    rwa [h3, h4] at h1
  have hW (s : ℝ) : S.W q (returnTime S.Z q - returnTime S.Z p + s) = S.W p s := by
    have h1 := (Z_after hq (s - returnTime S.Z p)).2
    have h2 := (Z_after hp (s - returnTime S.Z p)).2
    rw [← h, ← h2] at h1
    have h3 : returnTime S.Z q + (s - returnTime S.Z p)
        = returnTime S.Z q - returnTime S.Z p + s := by ring
    have h4 : returnTime S.Z p + (s - returnTime S.Z p) = s := by ring
    rwa [h3, h4] at h1
  have heq : returnTime S.Z q - returnTime S.Z p = 0 := by
    by_contra hne
    have hpos : 0 < returnTime S.Z q - returnTime S.Z p :=
      lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm hne)
    have h1 := (S.launch.spec hq).2.2.1 (returnTime S.Z q - returnTime S.Z p)
      ⟨hpos, by linarith [(S.launch.spec hp).1]⟩
    have h2 := hZ 0
    rw [add_zero, Z_zero] at h2
    linarith
  have h1 := hW 0
  rw [heq, add_zero, W_zero, W_zero] at h1
  exact Subtype.ext (Prod.ext (by linarith) h1.symm)

/-- A limit of launches whose next dates stay bounded comes back. -/
lemma returns_of_tendsto {u : ℕ → Start} {x : Start} (hu : Tendsto u atTop (𝓝 x)) {C : ℝ}
    (hret : ∀ᶠ N in atTop, Returns S.Z (u N) ∧ returnTime S.Z (u N) ≤ C) : Returns S.Z x := by
  by_contra hx
  have h1 := hu.eventually (S.launch.eventually_lt_returnTime (p := x) (t := C)
    fun s hs => pos_of_not_returns hx hs.1)
  obtain ⟨N, h2, h3, h4⟩ := (h1.and hret).exists
  exact absurd (h2 h3) (not_lt.mpr h4)

/-- Orbits that visit prescribed compact ranges of dates pass to the limit. -/
lemma orbit_of_tendsto {u : ℕ → Start} {x : Start} (hu : Tendsto u atTop (𝓝 x)) {I : ℕ → Set ℝ}
    (hIc : ∀ n, IsCompact (I n)) (hret : ∀ᶠ N in atTop, ∀ n, Returns S.Z (S.land^[n] (u N)) ∧
      (S.land^[n] (u N)).1.1 ∈ I n) (n : ℕ) :
    Tendsto (fun N => S.land^[n] (u N)) atTop (𝓝 (S.land^[n] x)) ∧
      Returns S.Z (S.land^[n] x) ∧ (S.land^[n] x).1.1 ∈ I n := by
  -- convergence implies the other two properties
  have key : ∀ n, Tendsto (fun N => S.land^[n] (u N)) atTop (𝓝 (S.land^[n] x)) →
      Returns S.Z (S.land^[n] x) ∧ (S.land^[n] x).1.1 ∈ I n := by
    intro n hn
    obtain ⟨a, ha⟩ := (hIc n).bddBelow
    obtain ⟨b, hb⟩ := (hIc (n + 1)).bddAbove
    refine ⟨returns_of_tendsto hn (C := b - a) ?_, ?_⟩
    · filter_upwards [hret] with N hN
      refine ⟨(hN n).1, ?_⟩
      have h1 := hb (hN (n + 1)).2
      rw [Function.iterate_succ', Function.comp_apply, land_date (hN n).1] at h1
      have h2 := ha (hN n).2
      linarith
    · exact (hIc n).isClosed.mem_of_tendsto
        (((by fun_prop : Continuous fun q : Start => q.1.1).tendsto _).comp hn)
        (hret.mono fun N hN => (hN n).2)
  have hconv : Tendsto (fun N => S.land^[n] (u N)) atTop (𝓝 (S.land^[n] x)) := by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      simp only [Function.iterate_succ', Function.comp_apply]
      exact (continuousAt_land (key n ih).1).tendsto.comp ih
  exact ⟨hconv, key n hconv⟩

/-- Slow launches come back soon, uniformly in the date. -/
lemma exists_slow (H : S.Symmetric) : ∃ w > 0, ∃ C, ∀ p : Start, p.1.2 ≤ w →
    Returns S.Z p ∧ returnTime S.Z p ≤ C := by
  have hM := S.M_pos
  set w := min 1 (1 / √S.M) with hw
  have hw0 : 0 < w := by positivity
  have hslow : ∀ t, Returns S.Z (start t w hw0) := fun t => returns_of_slow (by
    show w ^ 2 / 2 < 1 / √S.M
    have h2 : w ≤ 1 := min_le_left _ _
    have h3 : w ≤ 1 / √S.M := min_le_right _ _
    nlinarith)
  have hc : Continuous fun t => returnTime S.Z (start t w hw0) :=
    continuous_iff_continuousAt.mpr fun t =>
      (S.launch.continuousAt_returnTime (hslow t)).comp
        (f := fun t => start t w hw0) (Continuous.subtype_mk (by fun_prop) _).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).bddAbove_image hc.continuousOn
  refine ⟨w, hw0, C, fun p hp => ?_⟩
  -- shift the date into `[0, 2π]`
  have hπ := two_pi_pos
  set k := ⌊p.1.1 / (2 * π)⌋ with hk
  have h1 : (k : ℝ) * (2 * π) ≤ p.1.1 := (le_div_iff₀ hπ).mp (Int.floor_le _)
  have h2 : p.1.1 < (k + 1 : ℝ) * (2 * π) := (div_lt_iff₀ hπ).mp (Int.lt_floor_add_one _)
  obtain ⟨h3, h4⟩ := H.returns_shift (p := start (p.1.1 - 2 * π * k) w hw0)
    (q := start p.1.1 w hw0) k (by show p.1.1 = p.1.1 - 2 * π * k + 2 * π * k; ring) rfl
  obtain ⟨h5, h6⟩ := returns_of_slower (p := p) (q := start p.1.1 w hw0) rfl hp (hslow _)
  exact ⟨h5, h6.trans (h4.trans_le (hC ⟨p.1.1 - 2 * π * k,
    ⟨by linarith, by linarith⟩, rfl⟩))⟩

/-- Launches with dates in a compact interval and speeds bounded away from `0` and `∞`. -/
lemma isCompact_box {a b w v : ℝ} (hw : 0 < w) :
    IsCompact {p : Start | p.1 ∈ Icc a b ×ˢ Icc w v} := by
  refine (Topology.IsInducing.subtypeVal (t := {p : ℝ × ℝ | 0 < p.2})).isCompact_iff.mpr ?_
  have : ((↑) : Start → ℝ × ℝ) '' {p : Start | p.1 ∈ Icc a b ×ˢ Icc w v}
      = Icc a b ×ˢ Icc w v := by
    ext x
    refine ⟨fun ⟨p, hp, hx⟩ => hx ▸ hp, fun hx => ⟨⟨x, hw.trans_le hx.2.1⟩, hx, rfl⟩⟩
  have h2 : IsCompact (Icc a b ×ˢ Icc w v) := isCompact_Icc.prod isCompact_Icc
  rw [← this] at h2
  exact h2

namespace Gates

variable (g : S.Gates)

/-- The part of the year `k` between the two gates. -/
noncomputable def year (k : ℤ) : Set ℝ := Icc (g.α + 2 * π * k) (g.β + 2 * π * k)

/-- **All crossings prescribed, past and future.** -/
theorem prescribed_two_sided (H : S.Symmetric) : ∃ K : ℕ, ∀ k : ℤ → ℤ,
    (∀ n, k n + K ≤ k (n + 1)) → ∃ x : ℤ → Start, ∀ n, Returns S.Z (x n) ∧
      S.land (x n) = x (n + 1) ∧ (x n).1.1 ∈ g.year (k n) := by
  obtain ⟨K₁, hK₁⟩ := g.prescribed_returns H
  obtain ⟨w, hw, C, hslow⟩ := exists_slow H
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt ((C + (g.β - g.α)) / (2 * π))
  rw [div_lt_iff₀ two_pi_pos] at hK₂
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  -- one-sided orbits that start further and further in the past
  have h1 (N : ℕ) : ∃ p : Start, ∀ n : ℕ, Returns S.Z (S.land^[n] p) ∧
      (S.land^[n] p).1.1 ∈ g.year (k (n - N)) :=
    hK₁ (fun n => k (n - N)) fun n => by
      have h2 := hk (n - N)
      have h3 : ((n + 1 : ℕ) : ℤ) - N = n - N + 1 := by push_cast; ring
      have h4 : (K₁ : ℤ) ≤ (max K₁ K₂ : ℕ) := by exact_mod_cast le_max_left _ _
      rw [h3]; omega
  choose p hp using h1
  -- speeds of launches with a long flight ahead
  have hspeed : ∀ q : Start, ∀ n : ℤ, Returns S.Z q → q.1.1 ∈ g.year (k n) →
      (S.land q).1.1 ∈ g.year (k (n + 1)) → q.1.2 ∈ Icc w (2 / √S.m + 2) := by
    intro q n hq h2 h3
    constructor
    · by_contra hcon
      have h4 := (hslow q (not_le.mp hcon).le).2
      have h5 := land_date hq
      have h6 : (k n : ℝ) + K₂ ≤ k (n + 1) := by
        have h7 := hk n
        have h8 : (K₂ : ℤ) ≤ (max K₁ K₂ : ℕ) := by exact_mod_cast le_max_right _ _
        have h9 : k n + (K₂ : ℤ) ≤ k (n + 1) := by omega
        exact_mod_cast h9
      have h7 := h2.2
      have h8 := h3.1
      have := two_pi_pos
      nlinarith
    · by_contra hcon
      push Not at hcon
      refine not_returns_of_fast ?_ hq
      have hm := S.m_pos
      have h4 : 0 < 1 / √S.m := by positivity
      have h5 : 2 / √S.m = 2 * (1 / √S.m) := by ring
      rw [h5] at hcon
      nlinarith
  -- for every `j` a subsequence of the states number `-j` converges
  have hstate (j : ℕ) : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (x : Start), StrictMono ψ ∧
      Tendsto (fun N => S.land^[φ (ψ N) - j] (p (φ (ψ N)))) atTop (𝓝 x) := by
    intro φ hφ
    have h2 : ∀ N, S.land^[φ (N + j) - j] (p (φ (N + j))) ∈
        {q : Start | q.1 ∈ g.year (k (-j)) ×ˢ Icc w (2 / √S.m + 2)} := by
      intro N
      have h3 : j ≤ φ (N + j) := (Nat.le_add_left _ _).trans (hφ.id_le _)
      have h4 := hp (φ (N + j)) (φ (N + j) - j)
      have h5 := hp (φ (N + j)) (φ (N + j) - j + 1)
      have h6 : ((φ (N + j) - j : ℕ) : ℤ) - (φ (N + j) : ℕ) = -j := by
        rw [Nat.cast_sub h3]; ring
      have h7 : ((φ (N + j) - j + 1 : ℕ) : ℤ) - (φ (N + j) : ℕ) = -j + 1 := by
        push_cast [Nat.cast_sub h3]; ring
      rw [h6] at h4
      rw [h7, Function.iterate_succ', Function.comp_apply] at h5
      exact ⟨h4.2, hspeed _ _ h4.1 h4.2 h5.2⟩
    obtain ⟨x, -, ψ, hψ, hx⟩ := (isCompact_box hw).tendsto_subseq h2
    exact ⟨fun N => ψ N + j, x, fun a b hab => Nat.add_lt_add_right (hψ hab) j, hx⟩
  -- the state number `0`
  obtain ⟨φ, y, hφ, hy⟩ := hstate 0 id strictMono_id
  simp only [id, Nat.sub_zero] at hy
  -- limits of the states number `-j`
  have hlim (j : ℕ) : ∃ x : Start, S.land^[j] x = y ∧ ∀ n : ℕ, Returns S.Z (S.land^[n] x) ∧
      (S.land^[n] x).1.1 ∈ g.year (k (n - j)) := by
    obtain ⟨ψ, x, hψ, hx⟩ := hstate j φ hφ
    have hev : ∀ᶠ N in atTop, ∀ n : ℕ,
        Returns S.Z (S.land^[n] (S.land^[φ (ψ N) - j] (p (φ (ψ N))))) ∧
          (S.land^[n] (S.land^[φ (ψ N) - j] (p (φ (ψ N))))).1.1 ∈ g.year (k (n - j)) := by
      filter_upwards [eventually_ge_atTop j] with N hN n
      have h3 : j ≤ φ (ψ N) := hN.trans ((hψ.id_le N).trans (hφ.id_le _))
      have h4 := hp (φ (ψ N)) (n + (φ (ψ N) - j))
      have h5 : ((n + (φ (ψ N) - j) : ℕ) : ℤ) - (φ (ψ N) : ℕ) = n - j := by
        push_cast [Nat.cast_sub h3]; ring
      rwa [h5, Function.iterate_add_apply] at h4
    have h6 := orbit_of_tendsto hx (I := fun n => g.year (k (n - j)))
      (fun n => isCompact_Icc) hev
    refine ⟨x, ?_, fun n => (h6 n).2⟩
    refine tendsto_nhds_unique (h6 j).1 ((hy.comp hψ.tendsto_atTop).congr' ?_)
    filter_upwards [eventually_ge_atTop j] with N hN
    have h3 : j ≤ φ (ψ N) := hN.trans ((hψ.id_le N).trans (hφ.id_le _))
    simp only [Function.comp_apply]
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h3]
  choose u hu hu' using hlim
  -- consistency of the limits
  have hinj : ∀ (n : ℕ) (a b : Start), (∀ i < n, Returns S.Z (S.land^[i] a)) →
      (∀ i < n, Returns S.Z (S.land^[i] b)) → S.land^[n] a = S.land^[n] b → a = b := by
    intro n
    induction n with
    | zero => intro a b _ _ h; simpa using h
    | succ n ih =>
      intro a b ha hb h
      refine ih a b (fun i hi => ha i (hi.trans (Nat.lt_succ_self _)))
        (fun i hi => hb i (hi.trans (Nat.lt_succ_self _))) ?_
      rw [Function.iterate_succ', Function.comp_apply, Function.comp_apply] at h
      exact land_injective (ha n (Nat.lt_succ_self _)) (hb n (Nat.lt_succ_self _)) h
  have hcons (j : ℕ) : S.land (u (j + 1)) = u j := by
    refine hinj j _ _ (fun i _ => ?_) (fun i _ => (hu' j i).1) ?_
    · have := (hu' (j + 1) (i + 1)).1
      rwa [Function.iterate_succ_apply] at this
    · rw [hu j, ← hu (j + 1), Function.iterate_succ_apply]
  have hu0 : u 0 = y := by simpa using hu 0
  refine ⟨fun n => match n with
    | Int.ofNat i => S.land^[i] y
    | Int.negSucc i => u (i + 1), fun n => ?_⟩
  match n with
  | Int.ofNat i =>
    have h2 := hu' 0 i
    rw [hu0] at h2
    refine ⟨h2.1, (Function.iterate_succ_apply' _ _ _).symm, ?_⟩
    simpa using h2.2
  | Int.negSucc i =>
    have h2 := hu' (i + 1) 0
    refine ⟨h2.1, ?_, ?_⟩
    · show S.land (u (i + 1)) = _
      rw [hcons]
      match i with
      | 0 => show u 0 = S.land^[0] y; rw [hu0]; rfl
      | i + 1 => rfl
    · have h3 : ((0 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = Int.negSucc i := by
        rw [Int.negSucc_eq]; push_cast; ring
      have h4 := h2.2
      rw [h3] at h4
      exact h4

end Gates

/-- Heights along a two-sided orbit, seen from the launch number `0`. -/
lemma Z_two_sided {x : ℤ → Start} (h : ∀ n, Returns S.Z (x n) ∧ S.land (x n) = x (n + 1)) (n : ℤ) :
    ∃ c : ℝ, |c| = 1 ∧ ∀ s, S.Z (x 0) ((x n).1.1 - (x 0).1.1 + s) = c * S.Z (x n) s := by
  have hstep (n : ℤ) (s : ℝ) :
      S.Z (x n) ((x (n + 1)).1.1 - (x n).1.1 + s) = -S.Z (x (n + 1)) s := by
    have h1 := (Z_after (h n).1 s).1
    have h2 := land_date (h n).1
    rw [(h n).2] at h1 h2
    rw [h2, add_sub_cancel_left]; exact h1
  induction n using Int.induction_on with
  | zero => exact ⟨1, by simp, fun s => by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, h1⟩ := ih
    refine ⟨-c, by rwa [abs_neg], fun s => ?_⟩
    have h2 := h1 ((x (n + 1)).1.1 - (x n).1.1 + s)
    rw [hstep] at h2
    rw [neg_mul, ← mul_neg, ← h2]; congr 1; ring
  | pred n ih =>
    obtain ⟨c, hc, h1⟩ := ih
    refine ⟨-c, by rwa [abs_neg], fun s => ?_⟩
    have h2 := h1 ((x (-n - 1)).1.1 - (x (-n)).1.1 + s)
    have h3 := hstep (-n - 1) ((x (-n - 1)).1.1 - (x (-n)).1.1 + s)
    rw [sub_add_cancel] at h3
    have h4 : (x (-n)).1.1 - (x (-n - 1)).1.1 + ((x (-n - 1)).1.1 - (x (-n)).1.1 + s) = s := by
      ring
    rw [h4] at h3
    have h5 : S.Z (x (-n)) ((x (-n - 1)).1.1 - (x (-n)).1.1 + s) = -S.Z (x (-n - 1)) s := by
      rw [h3, neg_neg]
    rw [h5] at h2
    rw [neg_mul, ← mul_neg, ← h2]; congr 1; ring

end System

/-- **The Alekseev--Moser theorem for every eccentricity (existence part).**  For every
`0 < e < 1` there is `K` such that every sequence of years `(k n)`, `n ∈ ℤ`, with gaps at least
`K` is realised by a motion, defined for all times, whose consecutive crossings of the plane of
the primaries are at dates `t n` within a quarter of a year of `2π k n`. -/
theorem exists_two_sided {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∃ E : ℝ → ℝ, Kepler e E ∧ ∃ K : ℕ, ∀ k : ℤ → ℤ, (∀ n, k n + K ≤ k (n + 1)) →
      ∃ (z v : ℝ → ℝ) (t : ℤ → ℝ), Motion (dist2 e E) 0 z v ∧
        ∀ n, t n < t (n + 1) ∧ |t n - 2 * π * k n| ≤ π / 2 ∧ z (t n) = 0 ∧
          ∀ s ∈ Ioo (t n) (t (n + 1)), z s ≠ 0 := by
  obtain ⟨E, K⟩ := exists_kepler h0 h1
  obtain ⟨g, hα, hβ⟩ := K.exists_gates
  obtain ⟨N, hN⟩ := g.prescribed_two_sided K.symmetric
  refine ⟨E, K, N, fun k hk => ?_⟩
  obtain ⟨x, hx⟩ := hN k hk
  have hx' := fun n => (⟨(hx n).1, (hx n).2.1⟩ : _ ∧ _)
  refine ⟨_, _, fun n => (x n).1.1, System.motion_date (S := K.system) (x 0), fun n => ?_⟩
  obtain ⟨hret, hland, hyear⟩ := hx n
  obtain ⟨c, hc, hZ⟩ := System.Z_two_sided hx' n
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨hτ, -, hpos, -⟩ := K.system.launch.spec hret
  have hd := System.land_date hret
  rw [hland] at hd
  rw [System.Gates.year, hα, hβ] at hyear
  refine ⟨by linarith, abs_le.mpr ⟨by linarith [hyear.1], by linarith [hyear.2]⟩, ?_,
    fun s hs => ?_⟩
  · have := hZ 0
    simpa using this
  · have h2 := hZ (s - (x n).1.1)
    have h3 : (x n).1.1 - (x 0).1.1 + (s - (x n).1.1) = s - (x 0).1.1 := by ring
    rw [h3] at h2
    simp only [h2]
    exact mul_ne_zero hc0 (hpos _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).ne'

/-- **Oscillation in the past and in the future**, for every eccentricity. -/
theorem exists_oscillatory_two_sided {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ∃ E z v : ℝ → ℝ, Kepler e E ∧ Motion (dist2 e E) 0 z v ∧
      (∀ R T, ∃ t, T ≤ t ∧ R < |z t|) ∧ (∀ T, ∃ t, T ≤ t ∧ z t = 0) ∧
      (∀ R T, ∃ t, t ≤ T ∧ R < |z t|) ∧ ∀ T, ∃ t, t ≤ T ∧ z t = 0 := by
  obtain ⟨E, K⟩ := exists_kepler h0 h1
  obtain ⟨g, hα, hβ⟩ := K.exists_gates
  obtain ⟨N, hN⟩ := g.prescribed_two_sided K.symmetric
  -- gaps that grow in both directions
  set k : ℤ → ℤ := fun n => n * (N + |n|) with hkdef
  have hgap : ∀ n, k n + N + |n| ≤ k (n + 1) := by
    intro n
    simp only [hkdef]
    rcases le_or_gt 0 n with hn | hn
    · rw [abs_of_nonneg hn, abs_of_nonneg (by omega)]; nlinarith
    · rw [abs_of_neg hn, abs_of_nonpos (by omega : n + 1 ≤ 0)]; nlinarith
  obtain ⟨x, hx⟩ := hN k fun n => by have := hgap n; have := abs_nonneg n; omega
  have hx' := fun n => (⟨(hx n).1, (hx n).2.1⟩ : _ ∧ _)
  have hπ := two_pi_pos
  have hdate (n : ℤ) : |(x n).1.1 - 2 * π * k n| ≤ π / 2 := by
    have h2 := (hx n).2.2
    rw [System.Gates.year, hα, hβ] at h2
    exact abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hflight (n : ℤ) : 2 * π * |(n : ℝ)| - π ≤ returnTime K.system.Z (x n) := by
    have h2 := System.land_date (hx n).1
    rw [(hx n).2.1] at h2
    have h3 := abs_le.mp (hdate n)
    have h4 := abs_le.mp (hdate (n + 1))
    have h5 : (k n : ℝ) + N + |(n : ℝ)| ≤ k (n + 1) := by exact_mod_cast hgap n
    have h6 : (0 : ℝ) ≤ N := N.cast_nonneg
    nlinarith
  -- a high point in every long flight
  have hhigh (R : ℝ) : ∃ n₀ : ℕ, ∀ n : ℤ, (n₀ : ℤ) ≤ |n| → ∃ t ∈ Ioo (x n).1.1 (x (n + 1)).1.1,
      R < |K.system.Z (x 0) (t - (x 0).1.1)| := by
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt
      ((π * √((R ^ 2 + K.system.M) * √(R ^ 2 + K.system.M)) + π) / (2 * π))
    rw [div_lt_iff₀ hπ] at hn₀
    refine ⟨n₀, fun n hn => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc, hZ⟩ := System.Z_two_sided hx' n
    have hd := System.land_date (hx n).1
    rw [(hx n).2.1] at hd
    have h2 := System.returnTime_le_of_bounded (hx n).1 (R := R) fun s hs => by
      have h3 := hcon ((x n).1.1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h4 : (x n).1.1 + s - (x 0).1.1 = (x n).1.1 - (x 0).1.1 + s := by ring
      rw [h4, hZ s, abs_mul, hc, one_mul] at h3
      exact (le_abs_self _).trans h3
    have h3 := hflight n
    have h4 : (n₀ : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
    nlinarith
  have hzero (n : ℤ) : K.system.Z (x 0) ((x n).1.1 - (x 0).1.1) = 0 := by
    obtain ⟨c, -, hZ⟩ := System.Z_two_sided hx' n
    have := hZ 0
    simpa using this
  -- dates go to infinity in both directions
  have hfut (n : ℕ) : 2 * π * n - π / 2 ≤ (x n).1.1 := by
    have h2 := (abs_le.mp (hdate n)).1
    have h3 : (n : ℝ) ≤ k n := by
      have h4 : (n : ℤ) ≤ k n := by
        simp only [hkdef, Nat.abs_cast]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have h5 : (1 : ℤ) ≤ n := by exact_mod_cast hn
          have h6 : (0 : ℤ) ≤ N := Int.natCast_nonneg _
          nlinarith
      exact_mod_cast h4
    nlinarith
  have hpast (n : ℕ) : (x (-n)).1.1 ≤ -(2 * π * n) + π / 2 := by
    have h2 := (abs_le.mp (hdate (-n))).2
    have h3 : (k (-n) : ℝ) ≤ -n := by
      have h4 : k (-n) ≤ -(n : ℤ) := by
        simp only [hkdef, abs_neg, Nat.abs_cast]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have h5 : (1 : ℤ) ≤ n := by exact_mod_cast hn
          have h6 : (0 : ℤ) ≤ N := Int.natCast_nonneg _
          nlinarith
      exact_mod_cast h4
    nlinarith
  refine ⟨E, _, _, K, System.motion_date (S := K.system) (x 0), fun R T => ?_, fun T => ?_,
    fun R T => ?_, fun T => ?_⟩
  · obtain ⟨n₀, hn₀⟩ := hhigh R
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((T + π / 2) / (2 * π))
    rw [div_le_iff₀ hπ] at hn₁
    obtain ⟨t, ht, hR⟩ := hn₀ (max n₀ n₁ : ℕ) (by
      rw [Nat.abs_cast]; exact_mod_cast le_max_left _ _)
    refine ⟨t, ?_, hR⟩
    have h2 := hfut (max n₀ n₁)
    have h3 : (n₁ : ℝ) ≤ (max n₀ n₁ : ℕ) := by exact_mod_cast le_max_right _ _
    have h4 := ht.1
    nlinarith
  · obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((T + π / 2) / (2 * π))
    rw [div_le_iff₀ hπ] at hn₁
    exact ⟨(x n₁).1.1, by linarith [hfut n₁], hzero n₁⟩
  · obtain ⟨n₀, hn₀⟩ := hhigh R
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((-T + π / 2) / (2 * π))
    rw [div_le_iff₀ hπ] at hn₁
    set m := max n₀ n₁ with hm
    obtain ⟨t, ht, hR⟩ := hn₀ (-((m + 1 : ℕ) : ℤ)) (by
      rw [abs_neg, Nat.abs_cast]
      exact_mod_cast (le_max_left _ _).trans (Nat.le_succ _))
    refine ⟨t, ?_, hR⟩
    have h2 := hpast m
    have h3 : (n₁ : ℝ) ≤ (m : ℕ) := by exact_mod_cast le_max_right _ _
    have h4 := ht.2
    have h5 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
    rw [h5] at h4
    nlinarith
  · obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((-T + π / 2) / (2 * π))
    rw [div_le_iff₀ hπ] at hn₁
    exact ⟨(x (-n₁)).1.1, by linarith [hpast n₁], hzero (-n₁)⟩

end ThreeBody.Sitnikov

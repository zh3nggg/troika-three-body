import ThreeBody.SitnikovReturn
import ThreeBody.Nested

/-!
# Prescribing the years of all future returns

`c` is even and `2π`-periodic.  If for some speed `w` a launch at phase `α` comes back while a
launch at the opposite phase `β ≡ -α` does not, then the dates of all future returns can be
prescribed up to a fraction of a year, as long as consecutive returns are at least `K` years
apart.  Neither transversality nor area preservation is used.
-/

open Set Filter Topology Real

namespace ThreeBody.Sitnikov

namespace System

variable (S : System)

open Classical in
/-- The next launch: date and speed of the first return, reflected in the plane. -/
noncomputable def land (p : Start) : Start :=
  if h : Returns S.Z p then
    ⟨(p.1.1 + returnTime S.Z p, -S.W p (returnTime S.Z p)), by
      have := (S.launch.spec h).2.2.2; simpa using this⟩
  else p

variable {S}

lemma land_date {p : Start} (h : Returns S.Z p) :
    (S.land p).1.1 = p.1.1 + returnTime S.Z p := by simp [land, h]

lemma land_speed {p : Start} (h : Returns S.Z p) :
    (S.land p).1.2 = -S.W p (returnTime S.Z p) := by simp [land, h]

lemma continuousAt_land {p : Start} (h : Returns S.Z p) : ContinuousAt S.land p := by
  refine (Topology.IsInducing.subtypeVal (t := {p : ℝ × ℝ | 0 < p.2})).continuousAt_iff.mpr ?_
  have hT := S.launch.continuousAt_returnTime h
  have h1 : ContinuousAt (fun q : Start => (q.1.1 + returnTime S.Z q,
      -S.W q (returnTime S.Z q))) p := by
    refine ContinuousAt.prodMk ?_ ?_
    · exact (by fun_prop : Continuous fun q : Start => q.1.1).continuousAt.add hT
    · exact (S.launch.contW.continuousAt.comp (f := fun q => (q, returnTime S.Z q))
        (continuousAt_id.prodMk hT)).neg
  refine h1.congr ?_
  filter_upwards [S.launch.isOpen_returns.mem_nhds h] with q hq
  have hq' : Returns S.Z q := hq
  simp [land, hq']

/-- After the return the motion is the mirror image of the next launch. -/
lemma Z_after {p : Start} (h : Returns S.Z p) (s : ℝ) :
    S.Z p (returnTime S.Z p + s) = -S.Z (S.land p) s ∧
      S.W p (returnTime S.Z p + s) = -S.W (S.land p) s := by
  have hM := S.motion p
  set τ := returnTime S.Z p with hτ
  have h1 : Motion S.c (p.1.1 + τ) (fun s => -S.Z p (τ + s)) (fun s => -S.W p (τ + s)) := by
    refine ⟨fun s => ((hM.dz (τ + s)).comp_const_add τ s).neg, fun s => ?_⟩
    refine ((hM.dv (τ + s)).comp_const_add τ s).neg.congr_deriv ?_
    rw [neg_sq, ← add_assoc]; ring
  have h2 := eq_Z h1 (by simpa using (S.launch.spec h).2.1) (p := S.land p) (land_date h)
    (by rw [land_speed h]; simp [hτ]) s
  constructor <;> [linarith [h2.1]; linarith [h2.2]]

variable (S)

/-- The distance of the primaries is an even, `2π`-periodic function of time. -/
structure Symmetric : Prop where
  even : ∀ t, S.c (-t) = S.c t
  periodic : ∀ t, S.c (t + 2 * π) = S.c t

variable {S}

namespace Symmetric

variable (H : S.Symmetric)

include H

lemma periodic_int (k : ℤ) (t : ℝ) : S.c (t + 2 * π * k) = S.c t := by
  have h : Function.Periodic S.c (2 * π) := H.periodic
  have := h.int_mul k t
  rwa [mul_comm] at this

lemma Z_shift {p q : Start} (k : ℤ) (h1 : q.1.1 = p.1.1 + 2 * π * k) (h2 : q.1.2 = p.1.2) :
    S.Z q = S.Z p := by
  have hM := S.motion q
  have h3 : Motion S.c p.1.1 (S.Z q) (S.W q) := by
    refine ⟨hM.dz, fun s => (hM.dv s).congr_deriv ?_⟩
    have : S.c (q.1.1 + s) = S.c (p.1.1 + s) := by
      rw [h1, ← H.periodic_int k (p.1.1 + s)]; congr 1; ring
    rw [this]
  funext s
  exact (eq_Z h3 (by simp) rfl (by simp [h2]) s).1

lemma returns_shift {p q : Start} (k : ℤ) (h1 : q.1.1 = p.1.1 + 2 * π * k)
    (h2 : q.1.2 = p.1.2) : (Returns S.Z q ↔ Returns S.Z p) ∧
      returnTime S.Z q = returnTime S.Z p := by
  have := H.Z_shift k h1 h2
  simp only [Returns, returnTime, this, and_self]

/-- **An excursion run backwards is an excursion** of the same duration. -/
lemma returns_reverse {p q : Start} (h : Returns S.Z p) (h1 : q.1.1 = -(S.land p).1.1)
    (h2 : q.1.2 = (S.land p).1.2) :
    Returns S.Z q ∧ returnTime S.Z q = returnTime S.Z p := by
  obtain ⟨hτ, hz, hpos, -⟩ := S.launch.spec h
  have hM := S.motion p
  rw [land_date h] at h1
  rw [land_speed h] at h2
  set τ := returnTime S.Z p
  have h3 : Motion S.c q.1.1 (fun s => S.Z p (τ - s)) (fun s => -S.W p (τ - s)) := by
    refine ⟨fun s => ((hM.dz (τ - s)).comp_const_sub τ s), fun s => ?_⟩
    refine ((hM.dv (τ - s)).comp_const_sub τ s).neg.congr_deriv ?_
    have : S.c (q.1.1 + s) = S.c (p.1.1 + (τ - s)) := by
      rw [h1, ← H.even (p.1.1 + (τ - s))]; congr 1; ring
    rw [this]; ring
  have h4 : ∀ s, S.Z q s = S.Z p (τ - s) := fun s =>
    ((eq_Z h3 (by simpa using hz) rfl (by simp [h2]) s).1).symm
  have hq : Returns S.Z q := ⟨τ, hτ, by rw [h4]; simp⟩
  refine ⟨hq, le_antisymm (returnTime_le hτ (by rw [h4]; simp)) ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h5, h6, -, -⟩ := S.launch.spec hq
  rw [h4] at h6
  have := hpos (τ - returnTime S.Z q) ⟨by linarith, by linarith⟩
  linarith

end Symmetric

variable (S)

/-- Opposite phases `α` and `β ≡ -α` that a speed `w` tells apart. -/
structure Gates where
  α : ℝ
  β : ℝ
  w : ℝ
  w_pos : 0 < w
  lt : α < β
  j : ℤ
  opposite : β = -α + 2 * π * j
  comes_back : Returns S.Z (start α w w_pos)
  escapes : ¬ Returns S.Z (start β w w_pos)

variable {S}

namespace Gates

variable (g : S.Gates)

/-- The longest excursion that still comes back too early to be trusted. -/
noncomputable def threshold : ℝ := returnTime S.Z (start g.α g.w g.w_pos)

/-- Landing at phase `β` after a long excursion means escaping. -/
lemma land_escapes (H : S.Symmetric) {p : Start} (h : Returns S.Z p) (k : ℤ)
    (hk : (S.land p).1.1 = g.β + 2 * π * k) (hT : g.threshold < returnTime S.Z p) :
    ¬ Returns S.Z (S.land p) := by
  set u := (S.land p).1.2 with hu
  have hu0 : 0 < u := (S.land p).2
  -- the same excursion backwards starts at phase `α`
  obtain ⟨h1, h2⟩ := H.returns_reverse (q := start (-(S.land p).1.1) u hu0) h rfl rfl
  obtain ⟨h3, h4⟩ := H.returns_shift (p := start g.α u hu0)
    (q := start (-(S.land p).1.1) u hu0) (-(g.j + k)) (by
      show -(S.land p).1.1 = g.α + 2 * π * ((-(g.j + k) : ℤ) : ℝ)
      rw [hk, g.opposite]; push_cast; ring) rfl
  have h5 : g.w < u := by
    by_contra hcon
    have := (returns_of_slower (p := start g.α u hu0) (q := start g.α g.w g.w_pos) rfl
      (not_lt.mp hcon) g.comes_back).2
    unfold threshold at hT; linarith
  intro hcon
  have h6 := (H.returns_shift (p := start g.β u hu0) (q := S.land p) k hk rfl).1.mp hcon
  exact g.escapes (returns_of_slower (p := start g.β g.w g.w_pos) (q := start g.β u hu0) rfl
    h5.le h6).1

/-- Landing at phase `α` means coming back soon. -/
lemma land_returns (H : S.Symmetric) {p : Start} (h : Returns S.Z p) (k : ℤ)
    (hk : (S.land p).1.1 = g.α + 2 * π * k) :
    Returns S.Z (S.land p) ∧ returnTime S.Z (S.land p) ≤ g.threshold := by
  set u := (S.land p).1.2 with hu
  have hu0 : 0 < u := (S.land p).2
  obtain ⟨h1, -⟩ := H.returns_reverse (q := start (-(S.land p).1.1) u hu0) h rfl rfl
  have h3 := (H.returns_shift (p := start g.β u hu0)
    (q := start (-(S.land p).1.1) u hu0) (-(g.j + k)) (by
      show -(S.land p).1.1 = g.β + 2 * π * ((-(g.j + k) : ℤ) : ℝ)
      rw [hk, g.opposite]; push_cast; ring) rfl).1.mp h1
  have h5 : u < g.w := by
    by_contra hcon
    exact g.escapes (returns_of_slower (p := start g.β g.w g.w_pos) (q := start g.β u hu0) rfl
      (not_lt.mp hcon) h3).1
  obtain ⟨h6, h7⟩ := returns_of_slower (p := start g.α u hu0) (q := start g.α g.w g.w_pos) rfl
    h5.le g.comes_back
  obtain ⟨h8, h9⟩ := H.returns_shift (p := start g.α u hu0) (q := S.land p) k hk rfl
  exact ⟨h8.mpr h6, h9.trans_le h7⟩

end Gates

end System

/-- A continuous function that climbs from below `A` to above `B` crosses the strip `[A, B]`. -/
lemma exists_crossing {f : ℝ → ℝ} {a b A B : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a < A) (hAB : A < B) (hb : B < f b) :
    ∃ s t, a < s ∧ s < t ∧ t < b ∧ f s = A ∧ f t = B ∧ ∀ x ∈ Icc s t, f x ∈ Icc A B := by
  -- the first time at the level `B`
  set U := Icc a b ∩ f ⁻¹' Ici B with hU
  have hUc : IsClosed U := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hUb : BddBelow U := ⟨a, fun x hx => hx.1.1⟩
  have hUn : U.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb.le⟩
  have ht := hUc.csInf_mem hUn hUb
  set t := sInf U with htdef
  have htbelow : ∀ x ∈ Ico a t, f x < B := fun x hx => by
    by_contra hc
    exact absurd (csInf_le hUb ⟨⟨hx.1, hx.2.le.trans ht.1.2⟩, not_lt.mp hc⟩) (not_le.mpr hx.2)
  have hat : a < t := lt_of_le_of_ne ht.1.1 fun he => by
    have h1 : B ≤ f t := ht.2
    rw [← he] at h1; linarith
  have hft : f t = B := by
    refine le_antisymm ?_ ht.2
    have hc : ContinuousWithinAt f (Ico a t) t :=
      (hf t ht.1).mono fun x hx => ⟨hx.1, hx.2.le.trans ht.1.2⟩
    have hne : (𝓝[Ico a t] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hat.ne]; exact ⟨hat.le, le_rfl⟩
    exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun x hx => (htbelow x hx).le)
  have htb : t < b := lt_of_le_of_ne ht.1.2 fun he => by rw [he] at hft; linarith
  -- the last time before that at the level `A`
  have hf' : ContinuousOn f (Icc a t) := hf.mono (Icc_subset_Icc_right ht.1.2)
  set D := Icc a t ∩ f ⁻¹' Iic A with hD
  have hDc : IsClosed D := hf'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hDb : BddAbove D := ⟨t, fun x hx => hx.1.2⟩
  have hDn : D.Nonempty := ⟨a, ⟨le_rfl, hat.le⟩, ha.le⟩
  have hs := hDc.csSup_mem hDn hDb
  set s := sSup D with hsdef
  have hst : s < t := lt_of_le_of_ne hs.1.2 fun he => by
    have h1 : f s ≤ A := hs.2
    rw [he, hft] at h1; linarith
  have habove : ∀ x ∈ Ioc s t, A < f x := fun x hx => by
    by_contra hc
    exact absurd (le_csSup hDb ⟨⟨hs.1.1.trans hx.1.le, hx.2⟩, not_lt.mp hc⟩) (not_le.mpr hx.1)
  have hfs : f s = A := by
    refine le_antisymm hs.2 ?_
    have hc : ContinuousWithinAt f (Ioc s t) s :=
      (hf' s hs.1).mono fun x hx => ⟨hs.1.1.trans hx.1.le, hx.2⟩
    have hne : (𝓝[Ioc s t] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hst.ne]; exact ⟨le_rfl, hst.le⟩
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun x hx => (habove x hx).le)
  have has : a < s := lt_of_le_of_ne hs.1.1 fun he => by rw [← he] at hfs; linarith
  refine ⟨s, t, has, hst, htb, hfs, hft, fun x hx => ⟨?_, ?_⟩⟩
  · rcases hx.1.eq_or_lt with rfl | h
    · exact hfs.ge
    · exact (habove x ⟨h, hx.2⟩).le
  · rcases hx.2.eq_or_lt with rfl | h
    · exact hft.le
    · exact (htbelow x ⟨has.le.trans hx.1, h⟩).le

namespace System.Gates

variable {S : System} (g : S.Gates)

/-- An arc of launches in the year `k`: all come back except the last one, the first one soon. -/
structure IsArc (k : ℤ) (γ : ℝ → Start) (a b : ℝ) : Prop where
  lt : a < b
  cont : ContinuousOn γ (Icc a b)
  returns : ∀ s ∈ Ico a b, Returns S.Z (γ s)
  last : ¬ Returns S.Z (γ b)
  year : ∀ s ∈ Icc a b, (γ s).1.1 ∈ Icc (g.α + 2 * π * k) (g.β + 2 * π * k)
  soon : returnTime S.Z (γ a) ≤ g.threshold

/-- **The step.**  An arc contains a smaller arc that lands, as an arc, in any prescribed later
year. -/
lemma IsArc.step (H : S.Symmetric) {k k' : ℤ} {γ : ℝ → Start} {a b : ℝ} (h : g.IsArc k γ a b)
    (hk : g.threshold + (g.β - g.α) < 2 * π * (k' - k)) :
    ∃ a' b', a < a' ∧ a' ≤ b' ∧ b' < b ∧
      (∀ s ∈ Icc a' b', Returns S.Z (γ s)) ∧ g.IsArc k' (S.land ∘ γ) a' b' := by
  have hαβ := g.lt
  set A := g.α + 2 * π * k' with hA
  set B := g.β + 2 * π * k' with hB
  have hcont : ∀ s ∈ Ico a b, ContinuousWithinAt (fun s => (S.land (γ s)).1.1) (Icc a b) s :=
    fun s hs => ((by fun_prop : Continuous fun q : Start => q.1.1).continuousAt.comp
      (continuousAt_land (h.returns s hs))).comp_continuousWithinAt (h.cont s ⟨hs.1, hs.2.le⟩)
  -- far along the arc the excursions are long
  obtain ⟨b₀, hb₀, hb₀B⟩ : ∃ b₀ ∈ Ico a b, B < (S.land (γ b₀)).1.1 := by
    have h1 : ∀ᶠ q in 𝓝 (γ b), Returns S.Z q →
        B - (g.α + 2 * π * k) < returnTime S.Z q :=
      S.launch.eventually_lt_returnTime fun s hs => pos_of_not_returns h.last hs.1
    have h2 : Tendsto γ (𝓝[Ico a b] b) (𝓝 (γ b)) :=
      (h.cont b ⟨h.lt.le, le_rfl⟩).mono Ico_subset_Icc_self
    have hne : (𝓝[Ico a b] b).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h.lt.ne]; exact ⟨h.lt.le, le_rfl⟩
    obtain ⟨s, hs1, hs2⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
    refine ⟨s, hs2, ?_⟩
    rw [land_date (h.returns s hs2)]
    have := hs1 (h.returns s hs2)
    have := (h.year s ⟨hs2.1, hs2.2.le⟩).1
    linarith
  have hstart : (S.land (γ a)).1.1 < A := by
    rw [land_date (h.returns a ⟨le_rfl, h.lt⟩)]
    have h1 := (h.year a ⟨le_rfl, h.lt.le⟩).2
    have h2 := h.soon
    rw [hA]; linarith
  obtain ⟨s, t, has, hst, htb, hfs, hft, hstrip⟩ := exists_crossing
    (f := fun s => (S.land (γ s)).1.1) hb₀.1
    (fun x hx => (hcont x ⟨hx.1, hx.2.trans_lt hb₀.2⟩).mono (Icc_subset_Icc_right hb₀.2.le))
    hstart (by rw [hA, hB]; linarith) hb₀B
  have hsub : Icc s t ⊆ Ico a b := fun x hx => ⟨has.le.trans hx.1, hx.2.trans_lt (htb.trans hb₀.2)⟩
  have hret : ∀ x ∈ Icc s t, Returns S.Z (γ x) := fun x hx => h.returns x (hsub hx)
  have hlandc : ContinuousOn (S.land ∘ γ) (Icc s t) := fun x hx =>
    (continuousAt_land (hret x hx)).comp_continuousWithinAt
      ((h.cont x (Ico_subset_Icc_self (hsub hx))).mono fun y hy => Ico_subset_Icc_self (hsub hy))
  obtain ⟨hs1, hs2⟩ := g.land_returns H (hret s ⟨le_rfl, hst.le⟩) k' hfs
  have ht1 : ¬ Returns S.Z (S.land (γ t)) := by
    have htI : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
    refine g.land_escapes H (hret t htI) k' hft ?_
    have h1 := land_date (hret t htI)
    have h2 := (h.year t (Ico_subset_Icc_self (hsub htI))).2
    have h3 : (S.land (γ t)).1.1 = g.β + 2 * π * k' := hft
    linarith
  -- the first launch after `s` that lands on an escaping launch
  set U := Icc s t ∩ (S.land ∘ γ) ⁻¹' {q | Returns S.Z q}ᶜ with hU
  have hUc : IsClosed U :=
    hlandc.preimage_isClosed_of_isClosed isClosed_Icc S.launch.isOpen_returns.isClosed_compl
  have hUb : BddBelow U := ⟨s, fun x hx => hx.1.1⟩
  have hu := hUc.csInf_mem ⟨t, ⟨hst.le, le_rfl⟩, ht1⟩ hUb
  set u := sInf U with hudef
  have hsu : s < u := lt_of_le_of_ne hu.1.1 fun he => by
    have h1 : ¬ Returns S.Z (S.land (γ u)) := hu.2
    rw [← he] at h1; exact h1 hs1
  have hsubu : Icc s u ⊆ Icc s t := Icc_subset_Icc_right hu.1.2
  refine ⟨s, u, has, hsu.le, hu.1.2.trans_lt (htb.trans hb₀.2), fun x hx => hret x (hsubu hx),
    hsu, hlandc.mono hsubu, fun x hx => ?_, hu.2, fun x hx => hstrip x (hsubu hx), hs2⟩
  by_contra hc
  exact absurd (csInf_le hUb ⟨⟨hx.1, hx.2.le.trans hu.1.2⟩, hc⟩) (not_le.mpr hx.2)

/-- There is an arc in every year. -/
lemma exists_isArc (H : S.Symmetric) (k : ℤ) : ∃ γ a b, g.IsArc k γ a b := by
  obtain ⟨p, hp1, hp2, hp3, -⟩ := exists_critical (S := S) (g.α + 2 * π * k)
  have hw := g.w_pos
  have hshift (u : ℝ) (hu : 0 < u) := H.returns_shift (p := start g.α u hu)
    (q := start (g.α + 2 * π * k) u hu) k rfl rfl
  have hwp : g.w < p.1.2 := by
    by_contra hcon
    exact hp2 (returns_of_slower (p := p) (q := start (g.α + 2 * π * k) g.w hw) hp1
      (not_lt.mp hcon) ((hshift _ hw).1.mpr g.comes_back)).1
  refine ⟨fun u => start (g.α + 2 * π * k) (max u g.w) (lt_max_of_lt_right hw), g.w, p.1.2, hwp,
    (Continuous.subtype_mk (by fun_prop) _).continuousOn, fun s hs => ?_, ?_, fun s _ => ?_, ?_⟩
  · exact hp3 _ rfl (max_lt hs.2 hwp)
  · have : start (g.α + 2 * π * k) (max p.1.2 g.w) (lt_max_of_lt_right hw) = p :=
      Subtype.ext (Prod.ext hp1.symm (max_eq_left hwp.le))
    rwa [this]
  · exact ⟨le_rfl, by have := g.lt; show g.α + _ ≤ _; linarith⟩
  · have h1 : start (g.α + 2 * π * k) (max g.w g.w) (lt_max_of_lt_right hw)
        = start (g.α + 2 * π * k) g.w hw := Subtype.ext (Prod.ext rfl (max_self _))
    rw [h1, (hshift _ hw).2]; exact le_rfl

/-- **Symbolic dynamics without transversality.**  There is `K` such that for every sequence of
years `k 0, k 1, …` with gaps at least `K` some motion returns to the plane for ever, its `n`-th
crossing lying in the prescribed part `[α, β]` of the year `k n`. -/
theorem prescribed_returns (H : S.Symmetric) : ∃ K : ℕ, ∀ k : ℕ → ℤ,
    (∀ n, k n + K ≤ k (n + 1)) → ∃ p : Start, ∀ n, Returns S.Z (S.land^[n] p) ∧
      (S.land^[n] p).1.1 ∈ Icc (g.α + 2 * π * k n) (g.β + 2 * π * k n) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((g.threshold + (g.β - g.α)) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hK
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨γ, a, b, h0⟩ := g.exists_isArc H (k 0)
  obtain ⟨s, -, hs⟩ := nested_arcs S.land
    (fun n => {q | Returns S.Z q ∧ q.1.1 ∈ Icc (g.α + 2 * π * k n) (g.β + 2 * π * k n)})
    (fun n γ a b => g.IsArc (k n) γ a b) (fun n γ a b h => by
      have h1 : (k n : ℝ) + K ≤ k (n + 1) := by exact_mod_cast hk n
      obtain ⟨a', b', h2, h3, h4, h5, h6⟩ := h.step g H (k' := k (n + 1)) (by
        have := pi_pos
        nlinarith)
      exact ⟨a', b', h2, h3, h4, fun s hs =>
        ⟨h5 s hs, h.year s ⟨h2.le.trans hs.1, hs.2.trans h4.le⟩⟩, h6⟩) h0
  exact ⟨γ s, hs⟩

end System.Gates

end ThreeBody.Sitnikov

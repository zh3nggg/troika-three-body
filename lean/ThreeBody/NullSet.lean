import Mathlib

/-!
# A delay far away that makes the oscillating orbits a null set

`S` is a return map, defined on `D` (points outside `D` escape), `δ` is the depth of a landing
(small depth: long past excursion), and `K s` moves a landing along its phase circle without
changing the depth.  If at every small depth a definite proportion of the phases escapes, then a
smooth delay `θ(δ)`, which may be prescribed for `δ ≥ e₀`, makes the set of orbits that return
for ever with `inf δ = 0` a null set for any given finite measure.

No invariance of the measure, no regularity of `S`, and no hyperbolicity is used.
-/

open Set Filter Topology MeasureTheory

namespace ThreeBody.NullSet

/-- A return map together with the kicks along the phase. -/
structure Kicked (X : Type*) [MeasurableSpace X] where
  S : X → X
  D : Set X
  δ : X → ℝ
  K : ℝ → X → X
  measS : Measurable S
  measD : MeasurableSet D
  measδ : Measurable δ
  measK : Measurable fun q : ℝ × X => K q.1 q.2
  depth : ∀ s x, δ (K s x) = δ x
  pos : ∀ x ∈ D, 0 < δ (S x)

namespace Kicked

variable {X : Type*} [MeasurableSpace X] (M : Kicked X)

/-- The return map followed by the delay `θ`. -/
def T (θ : ℝ → ℝ) (x : X) : X := M.K (θ (M.δ (M.S x))) (M.S x)

/-- Orbits that return for ever and land at arbitrarily small depths. -/
def osc (θ : ℝ → ℝ) : Set X :=
  {x | (∀ n, (M.T θ)^[n] x ∈ M.D) ∧ ∀ ε > 0, ∃ n, M.δ ((M.T θ)^[n + 1] x) < ε}

/-- Orbits whose landing number `n + 1` exists and is less deep than `e`. -/
def hit (θ : ℝ → ℝ) (e : ℝ) (n : ℕ) : Set X :=
  {x | (∀ j ≤ n, (M.T θ)^[j] x ∈ M.D) ∧ M.δ (M.S ((M.T θ)^[n] x)) < e}

/-- Orbits that reach a depth below `e`. -/
def reach (θ : ℝ → ℝ) (e : ℝ) : Set X := ⋃ n, M.hit θ e n

variable {M}

lemma depth_T (θ : ℝ → ℝ) (x : X) : M.δ (M.T θ x) = M.δ (M.S x) := M.depth _ _

lemma osc_subset_reach (θ : ℝ → ℝ) {e : ℝ} (he : 0 < e) : M.osc θ ⊆ M.reach θ e := by
  rintro x ⟨h1, h2⟩
  obtain ⟨n, hn⟩ := h2 e he
  rw [Function.iterate_succ_apply', depth_T] at hn
  exact mem_iUnion.mpr ⟨n, fun j _ => h1 j, hn⟩

lemma measurable_T {θ : ℝ → ℝ} (hθ : Measurable θ) : Measurable (M.T θ) :=
  M.measK.comp ((hθ.comp (M.measδ.comp M.measS)).prodMk M.measS)

lemma measurableSet_hit {θ : ℝ → ℝ} (hθ : Measurable θ) (e : ℝ) (n : ℕ) :
    MeasurableSet (M.hit θ e n) := by
  have hT (j : ℕ) : Measurable (M.T θ)^[j] := (measurable_T hθ).iterate j
  have h1 : M.hit θ e n = (⋂ j, ⋂ _ : j ≤ n, (M.T θ)^[j] ⁻¹' M.D) ∩
      (fun x => M.δ (M.S ((M.T θ)^[n] x))) ⁻¹' Iio e := by
    ext x; simp [hit]
  rw [h1]
  exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hT j M.measD).inter
    ((M.measδ.comp (M.measS.comp (hT n))) measurableSet_Iio)

/-- Two delays that agree on `[e, ∞)` give the same orbit up to the first landing below `e`. -/
lemma iterate_eq {θ θ' : ℝ → ℝ} {e : ℝ} (h : ∀ d, e ≤ d → θ d = θ' d) {x : X} {n : ℕ}
    (hx : ∀ j < n, e ≤ M.δ (M.S ((M.T θ)^[j] x))) :
    ∀ j ≤ n, (M.T θ)^[j] x = (M.T θ')^[j] x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih (by omega)]
    simp only [T]
    rw [h _ (hx j (by omega))]

/-- The first landing below `e`. -/
lemma exists_first {θ : ℝ → ℝ} {e : ℝ} {x : X} (hx : x ∈ M.reach θ e) :
    ∃ n, x ∈ M.hit θ e n ∧ ∀ j < n, e ≤ M.δ (M.S ((M.T θ)^[j] x)) := by
  classical
  have hex : ∃ n, x ∈ M.hit θ e n := mem_iUnion.mp hx
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  by_contra hc
  exact Nat.find_min hex hj
    ⟨fun i hi => (Nat.find_spec hex).1 i (hi.trans hj.le), not_le.mp hc⟩

lemma reach_subset {θ θ' : ℝ → ℝ} {e : ℝ} (h : ∀ d, e ≤ d → θ d = θ' d) :
    M.reach θ e ⊆ M.reach θ' e := by
  intro x hx
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := exists_first hx
  have h4 := iterate_eq h h3
  refine mem_iUnion.mpr ⟨n, fun j hj => ?_, ?_⟩
  · rw [← h4 j hj]; exact h1 j hj
  · rw [← h4 n le_rfl]; exact h2

lemma reach_mono (θ : ℝ → ℝ) {e e' : ℝ} (h : e' ≤ e) : M.reach θ e' ⊆ M.reach θ e :=
  iUnion_mono fun _ _ hx => ⟨hx.1, hx.2.trans_le h⟩

/-- The first landing below `e` as a measurable function. -/
lemma exists_landing {θ : ℝ → ℝ} (hθ : Measurable θ) (e : ℝ) :
    ∃ Y : X → X, Measurable Y ∧ ∀ x ∈ M.reach θ e, ∃ n, x ∈ M.hit θ e n ∧
      (∀ j < n, e ≤ M.δ (M.S ((M.T θ)^[j] x))) ∧ Y x = M.S ((M.T θ)^[n] x) := by
  classical
  have hm : MeasurableSet (M.reach θ e) := .iUnion fun n => measurableSet_hit hθ e n
  let p : X → ℕ → Prop := fun x n => x ∈ M.hit θ e n ∨ x ∉ M.reach θ e
  have hp : ∀ x, ∃ n, p x n := fun x => by
    by_cases hx : x ∈ M.reach θ e
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, .inl hn⟩
    · exact ⟨0, .inr hx⟩
  have hN : Measurable fun x => Nat.find (hp x) :=
    measurable_find hp fun n => (measurableSet_hit hθ e n).union hm.compl
  have hF : Measurable fun q : ℕ × X => M.S ((M.T θ)^[q.1] q.2) :=
    measurable_from_prod_countable_right fun n => M.measS.comp ((measurable_T hθ).iterate n)
  refine ⟨fun x => M.S ((M.T θ)^[Nat.find (hp x)] x), hF.comp (hN.prodMk measurable_id), ?_⟩
  intro x hx
  have h1 : x ∈ M.hit θ e (Nat.find (hp x)) :=
    (Nat.find_spec (hp x)).resolve_right (not_not.mpr hx)
  refine ⟨Nat.find (hp x), h1, fun j hj => ?_, rfl⟩
  by_contra hc
  exact Nat.find_min (hp x) hj (.inl ⟨fun i hi => h1.1 i (hi.trans hj.le), not_le.mp hc⟩)

/-- If the first landing below `e` lies between `e'` and the level where the new delay is
constant, then a later landing below `e'` needs the kicked landing to return. -/
lemma kicked_returns {θ θ' : ℝ → ℝ} {e e' Λ : ℝ} (he : e' ≤ e) (h : ∀ d, e ≤ d → θ d = θ' d)
    {x : X} {n : ℕ} (h1 : x ∈ M.hit θ e n)
    (h3 : ∀ j < n, e ≤ M.δ (M.S ((M.T θ)^[j] x)))
    (h4 : e' ≤ M.δ (M.S ((M.T θ)^[n] x))) (h5 : θ' (M.δ (M.S ((M.T θ)^[n] x))) = Λ)
    (hx : x ∈ M.reach θ' e') : M.K Λ (M.S ((M.T θ)^[n] x)) ∈ M.D := by
  have h6 := iterate_eq h h3
  obtain ⟨k, hk1, hk2⟩ := mem_iUnion.mp hx
  have hnk : n < k := by
    by_contra hc
    rw [not_lt] at hc
    rw [← h6 k hc] at hk2
    rcases hc.lt_or_eq with hc | rfl
    · exact absurd (hk2.trans_le he) (not_lt.mpr (h3 k hc))
    · exact absurd hk2 (not_lt.mpr h4)
  have h7 := hk1 (n + 1) hnk
  rw [Function.iterate_succ_apply', ← h6 n le_rfl] at h7
  simpa only [T, h5] using h7

/-- The delay changed below `e`: constant `Λ` below `e - r`. -/
noncomputable def bend (θ : ℝ → ℝ) (c Λ e r : ℝ) (d : ℝ) : ℝ :=
  θ d + (Λ - c) * Real.smoothTransition ((e - d) / r)

lemma bend_of_ge {θ : ℝ → ℝ} {c Λ e r d : ℝ} (hr : 0 < r) (h : e ≤ d) :
    bend θ c Λ e r d = θ d := by
  have : (e - d) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
  simp [bend, Real.smoothTransition.zero_of_nonpos this]

lemma bend_of_le {θ : ℝ → ℝ} {c Λ e r d : ℝ} (hr : 0 < r) (hθ : ∀ d ≤ e, θ d = c)
    (h : d ≤ e - r) : bend θ c Λ e r d = Λ := by
  have : 1 ≤ (e - d) / r := by rw [le_div_iff₀ hr]; linarith
  simp [bend, Real.smoothTransition.one_of_one_le this, hθ d (by linarith)]

lemma bend_mem {θ : ℝ → ℝ} {c Λ e r d L : ℝ} (hθ : ∀ d ≤ e, θ d = c) (hc : c ∈ Icc 0 L)
    (hΛ : Λ ∈ Icc 0 L) (h : d ≤ e) : bend θ c Λ e r d ∈ Icc 0 L := by
  have h0 := Real.smoothTransition.nonneg ((e - d) / r)
  have h1 := Real.smoothTransition.le_one ((e - d) / r)
  simp only [bend, hθ d h, mem_Icc] at *
  constructor <;> nlinarith [hc.1, hc.2, hΛ.1, hΛ.2]

lemma contDiff_bend {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (c Λ e r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bend θ c Λ e r) := by
  unfold bend
  exact hθ.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const r)))

/-- At depths below `e₁` a proportion `q` of the kicks from `[0, L]` makes the orbit escape. -/
def Leaky (M : Kicked X) (L q e₁ : ℝ) : Prop :=
  ∀ x, 0 < M.δ x → M.δ x < e₁ →
    volume {s ∈ Icc 0 L | M.K s x ∈ M.D} ≤ ENNReal.ofReal ((1 - q) * L)

variable {L q e₁ : ℝ}

/-- **One step.**  The delay can be changed below `e` so that among the orbits that got below `e`
only the proportion `1 - q / 2` gets below some smaller `e'`. -/
lemma step (μ : Measure X) [IsFiniteMeasure μ] (hL : 0 < L) (hq : 0 < q) (hq1 : q ≤ 1)
    (hM : M.Leaky L q e₁) {θ : ℝ → ℝ} (hθ : Measurable θ) {e c : ℝ} (he : 0 < e) (he₁ : e ≤ e₁)
    (hc : ∀ d ≤ e, θ d = c) : ∃ Λ ∈ Icc 0 L, ∃ r > 0, ∃ e' > 0, e' ≤ e / 2 ∧ e' ≤ e - r ∧
      μ (M.reach (bend θ c Λ e r) e') ≤ ENNReal.ofReal (1 - q / 2) * μ (M.reach θ e) := by
  classical
  obtain ⟨Y, hY, hYs⟩ := exists_landing (M := M) hθ e
  set E := M.reach θ e with hE
  have hEm : MeasurableSet E := .iUnion fun n => measurableSet_hit hθ e n
  have hYe : ∀ x ∈ E, 0 < M.δ (Y x) ∧ M.δ (Y x) < e := fun x hx => by
    obtain ⟨n, h1, -, h3⟩ := hYs x hx
    rw [h3]; exact ⟨M.pos _ (h1.1 n le_rfl), h1.2⟩
  -- landings close to the end points are rare
  let u : ℕ → ℝ := fun n => e / (n + 2)
  have hu0 : ∀ n, 0 < u n := fun n => by positivity
  have hu2 : ∀ n, u n ≤ e / 2 := fun n =>
    div_le_div_of_nonneg_left he.le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  have hanti : Antitone u := fun a b hab =>
    div_le_div_of_nonneg_left he.le (by positivity) (by gcongr)
  have hut : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let B : ℕ → Set X := fun n => E ∩ (fun x => M.δ (Y x)) ⁻¹' (Icc (u n) (e - u n))ᶜ
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    hEm.inter ((M.measδ.comp hY) measurableSet_Icc.compl)
  have hBt : Tendsto (fun n => μ (B n)) atTop (𝓝 0) := by
    have h1 : Antitone B := fun a b hab x hx => ⟨hx.1, fun h => hx.2
      ⟨(hanti hab).trans h.1, h.2.trans (by linarith [hanti hab])⟩⟩
    have h2 : ⋂ n, B n = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_iInter] at hx
      obtain ⟨h3, h4⟩ := hYe x (hx 0).1
      have h5 : ∀ᶠ n in atTop, u n < min (M.δ (Y x)) (e - M.δ (Y x)) :=
        hut.eventually_lt_const (lt_min h3 (by linarith))
      obtain ⟨n, hn⟩ := h5.exists
      have := lt_min_iff.mp hn
      exact (hx n).2 ⟨this.1.le, by linarith⟩
    have h3 := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hBm n).nullMeasurableSet) h1
      ⟨0, measure_ne_top _ _⟩
    rwa [h2, measure_empty] at h3
  -- in the mean over the kicks the proportion `q` escapes
  let G : ℝ → Set X := fun s => {x ∈ E | M.K s (Y x) ∈ M.D}
  have hGm : MeasurableSet {p : ℝ × X | p.2 ∈ G p.1} :=
    (measurable_snd hEm).inter
      ((M.measK.comp (measurable_fst.prodMk (hY.comp measurable_snd))) M.measD)
  have hmean : ∃ Λ ∈ Icc 0 L, μ (G Λ) ≤ ENNReal.ofReal (1 - q) * μ E := by
    have hv : volume (Icc 0 L) = ENNReal.ofReal L := by simp
    have hv0 : volume (Icc 0 L) ≠ 0 := by simp [hv, hL]
    have hGf : Measurable fun s => μ (G s) := measurable_measure_prodMk_left hGm
    obtain ⟨Λ, hΛ, h1⟩ := exists_le_setLAverage (μ := volume) hv0 (by simp) hGf.aemeasurable
    refine ⟨Λ, hΛ, h1.trans ?_⟩
    have h2 : ∫⁻ s in Icc 0 L, μ (G s) = ∫⁻ x, (volume.restrict (Icc 0 L)) {s | x ∈ G s} ∂μ := by
      have h3 := Measure.prod_apply (μ := volume.restrict (Icc 0 L)) (ν := μ) hGm
      have h4 := Measure.prod_apply_symm (μ := volume.restrict (Icc 0 L)) (ν := μ) hGm
      exact h3.symm.trans h4
    have h5 : ∫⁻ s in Icc 0 L, μ (G s) ≤ ENNReal.ofReal ((1 - q) * L) * μ E := by
      rw [h2, ← setLIntegral_const, ← lintegral_indicator hEm]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx, Measure.restrict_apply' measurableSet_Icc]
        obtain ⟨h6, h7⟩ := hYe x hx
        refine (measure_mono fun s hs => ?_).trans (hM (Y x) h6 (h7.trans_le he₁))
        exact ⟨hs.2, hs.1.2⟩
      · have : {s | x ∈ G s} = ∅ := by
          ext s; simp [G, hx]
        simp [this]
    rw [setLAverage_eq, hv]
    refine ENNReal.div_le_of_le_mul (h5.trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (by linarith)]; ring
  obtain ⟨Λ, hΛ, hG⟩ := hmean
  obtain ⟨n, hn⟩ : ∃ n, μ (B n) ≤ ENNReal.ofReal (q / 2) * μ E := by
    by_cases h0 : μ E = 0
    · exact ⟨0, (measure_mono inter_subset_left).trans (by simp [h0])⟩
    · have : 0 < ENNReal.ofReal (q / 2) * μ E :=
        ENNReal.mul_pos (by simpa using hq) h0
      exact ((hBt.eventually_lt_const this).exists).imp fun n hn => hn.le
  refine ⟨Λ, hΛ, u n, hu0 n, u n, hu0 n, hu2 n, by linarith [hu2 n], ?_⟩
  have hsub : M.reach (bend θ c Λ e (u n)) (u n) ⊆ B n ∪ G Λ := by
    intro x hx
    have hag : ∀ d, e ≤ d → bend θ c Λ e (u n) d = θ d := fun d hd => bend_of_ge (hu0 n) hd
    have hxE : x ∈ E := reach_subset hag (reach_mono _ (by linarith [hu2 n]) hx)
    by_cases hb : M.δ (Y x) ∈ Icc (u n) (e - u n)
    · obtain ⟨k, h1, h2, h3⟩ := hYs x hxE
      refine .inr ⟨hxE, ?_⟩
      rw [h3] at hb ⊢
      exact kicked_returns (by linarith [hu2 n]) (fun d hd => (hag d hd).symm) h1 h2 hb.1
        (bend_of_le (hu0 n) hc hb.2) hx
    · exact .inl ⟨hxE, hb⟩
  calc μ (M.reach (bend θ c Λ e (u n)) (u n)) ≤ μ (B n) + μ (G Λ) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (q / 2) * μ E + ENNReal.ofReal (1 - q) * μ E := add_le_add hn hG
    _ = ENNReal.ofReal (1 - q / 2) * μ E := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 2; ring

/-- A stage of the construction: a smooth delay that is constant below the level `e`. -/
structure Stage (L e₁ : ℝ) where
  θ : ℝ → ℝ
  e : ℝ
  c : ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) θ
  e_pos : 0 < e
  e_le : e ≤ e₁
  const : ∀ d ≤ e, θ d = c
  c_mem : c ∈ Icc 0 L

lemma exists_next (μ : Measure X) [IsFiniteMeasure μ] (hL : 0 < L) (hq : 0 < q) (hq1 : q ≤ 1)
    (hM : M.Leaky L q e₁) (s : Stage L e₁) : ∃ s' : Stage L e₁, s'.e ≤ s.e / 2 ∧
      (∀ d, s.e ≤ d → s'.θ d = s.θ d) ∧ (∀ d ≤ s.e, s'.θ d ∈ Icc 0 L) ∧
      μ (M.reach s'.θ s'.e) ≤ ENNReal.ofReal (1 - q / 2) * μ (M.reach s.θ s.e) := by
  obtain ⟨Λ, hΛ, r, hr, e', he', h1, h2, h3⟩ :=
    step μ hL hq hq1 hM s.smooth.continuous.measurable s.e_pos s.e_le s.const
  have := s.e_pos; have := s.e_le
  exact ⟨⟨bend s.θ s.c Λ s.e r, e', Λ, contDiff_bend s.smooth _ _ _ _, he', by linarith,
    fun d hd => bend_of_le hr s.const (hd.trans h2), hΛ⟩, h1, fun d hd => bend_of_ge hr hd,
    fun d hd => bend_mem s.const s.c_mem hΛ hd, h3⟩

/-- **The theorem.**  Given a delay `θ₀`, smooth on `(0, ∞)`, and a level `e₀`, there is a delay
`θ`, smooth on `(0, ∞)`, equal to `θ₀` on `[e₀, ∞)` and at most `L` larger elsewhere, for which
almost no orbit returns for ever with depths accumulating at zero. -/
theorem exists_delay (μ : Measure X) [IsFiniteMeasure μ] (hL : 0 < L) (hq : 0 < q) (hq1 : q ≤ 1)
    (he₁ : 0 < e₁) (hM : M.Leaky L q e₁) {θ₀ : ℝ → ℝ}
    (hθ₀ : ContDiffOn ℝ (⊤ : ℕ∞) θ₀ (Ioi 0)) {e₀ : ℝ} (he₀ : 0 < e₀) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) θ (Ioi 0) ∧ (∀ d, e₀ ≤ d → θ d = θ₀ d) ∧
      (∀ d > 0, |θ d| ≤ |θ₀ d| + L) ∧ μ (M.osc θ) = 0 := by
  -- the first stage: cut `θ₀` off
  set a := min e₀ e₁ with ha
  have ha0 : 0 < a := lt_min he₀ he₁
  let g : ℝ → ℝ := fun d => θ₀ d * Real.smoothTransition ((2 * d - a) / a)
  have hg0 : ∀ d ≤ a / 2, g d = 0 := fun d hd => by
    have : (2 * d - a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha0.le
    simp [g, Real.smoothTransition.zero_of_nonpos this]
  have hg1 : ∀ d, a ≤ d → g d = θ₀ d := fun d hd => by
    have : 1 ≤ (2 * d - a) / a := by rw [le_div_iff₀ ha0]; linarith
    simp [g, Real.smoothTransition.one_of_one_le this]
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := by
    refine contDiff_iff_contDiffAt.mpr fun d => ?_
    rcases lt_or_ge d (a / 2) with hd | hd
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hd] with x hx using hg0 x (le_of_lt hx)
    · have hd0 : 0 < d := by linarith
      exact (hθ₀.contDiffAt (Ioi_mem_nhds hd0)).mul (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const a)).contDiffAt
  let s₀ : Stage L e₁ := ⟨g, a / 2, 0, hgs, by linarith, by linarith [min_le_right e₀ e₁], hg0,
    ⟨le_rfl, hL.le⟩⟩
  choose nx h1 h2 h3 h4 using exists_next (M := M) (e₁ := e₁) μ hL hq hq1 hM
  let s : ℕ → Stage L e₁ := fun n => nx^[n] s₀
  have hs (n : ℕ) : s (n + 1) = nx (s n) := Function.iterate_succ_apply' _ _ _
  have hhalf (n : ℕ) : (s (n + 1)).e ≤ (s n).e / 2 := by rw [hs]; exact h1 _
  have hanti : Antitone fun n => (s n).e :=
    antitone_nat_of_succ_le fun n => (hhalf n).trans (by linarith [(s n).e_pos])
  have hpow (n : ℕ) : (s n).e ≤ (s 0).e * (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; linarith [hhalf n]
  have hlim : Tendsto (fun n => (s 0).e * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (s 0).e
  have hex : ∀ d > 0, ∃ n, (s n).e < d := fun d hd =>
    ((hlim.eventually_lt_const hd).exists).imp fun n hn => (hpow n).trans_lt hn
  have hagree : ∀ n k d, (s n).e ≤ d → (s (n + k)).θ d = (s n).θ d := by
    intro n k d hd
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc, hs, h2 _ d ((hanti (Nat.le_add_right n k)).trans hd), ih]
  have hbound : ∀ n d, (s n).θ d ∈ Icc 0 L ∨ (s n).θ d = g d := by
    intro n
    induction n with
    | zero => exact fun d => .inr rfl
    | succ n ih =>
      intro d
      rw [hs]
      rcases le_total d (s n).e with hd | hd
      · exact .inl (h3 _ d hd)
      · rw [h2 _ d hd]; exact ih d
  classical
  let θ : ℝ → ℝ := fun d => if h : 0 < d then (s (Nat.find (hex d h))).θ d else 0
  have hθ : ∀ n d, (s n).e ≤ d → θ d = (s n).θ d := by
    intro n d hd
    have hd0 : 0 < d := (s n).e_pos.trans_le hd
    have h5 := Nat.find_spec (hex d hd0)
    simp only [θ, hd0, dite_true]
    rcases le_total n (Nat.find (hex d hd0)) with h | h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk]; exact hagree n k d hd
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      conv_rhs => rw [hk]
      exact (hagree _ k d h5.le).symm
  refine ⟨θ, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hex d hd
    refine ((s n).smooth.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Ioi_mem_nhds hn] with x hx using hθ n x (le_of_lt hx)
  · have h5 : a ≤ d := (min_le_left _ _).trans hd
    rw [hθ 0 d (show a / 2 ≤ d by linarith)]
    exact hg1 d h5
  · obtain ⟨n, hn⟩ := hex d hd
    rw [hθ n d hn.le]
    have h0 := abs_nonneg (θ₀ d)
    rcases hbound n d with h | h
    · rw [abs_of_nonneg h.1]; linarith [h.2]
    · rw [h, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      nlinarith [Real.smoothTransition.le_one ((2 * d - a) / a)]
  · have hdecay (n : ℕ) : μ (M.reach (s n).θ (s n).e) ≤
        ENNReal.ofReal (1 - q / 2) ^ n * μ univ := by
      induction n with
      | zero => simpa using measure_mono (subset_univ _)
      | succ n ih =>
        rw [hs, pow_succ']
        refine (h4 (s n)).trans ?_
        rw [mul_assoc]
        gcongr
    have hle (n : ℕ) : μ (M.osc θ) ≤ ENNReal.ofReal (1 - q / 2) ^ n * μ univ :=
      (measure_mono ((osc_subset_reach θ (s n).e_pos).trans
        (reach_subset fun d hd => hθ n d hd))).trans (hdecay n)
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - q / 2) ^ n * μ univ) atTop (𝓝 0) := by
      have h5 : ENNReal.ofReal (1 - q / 2) < 1 := by
        rw [ENNReal.ofReal_lt_one]; linarith
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h5)
        (.inr (measure_ne_top μ univ))
    exact le_antisymm (ge_of_tendsto' ht hle) bot_le

end Kicked

end ThreeBody.NullSet

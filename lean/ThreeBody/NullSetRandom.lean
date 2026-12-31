import ThreeBody.NullSet

/-!
# Almost every random delay makes the oscillating orbits a null set

There are deterministic levels `e 0 > e 1 > ⋯ → 0` and widths `r k` such that for independent
values `ω k`, uniform on `[0, L]`, every smooth delay from the family below, with the value `ω k`
on `[e (k + 1), e k - r k]`, almost surely has a null set of oscillating orbits.
-/

open Set Filter Topology MeasureTheory

namespace ThreeBody.NullSet

namespace Kicked

variable {X : Type*} [MeasurableSpace X] {M : Kicked X}

/-- The first landing below `e` has number `n + 1`. -/
def first (M : Kicked X) (θ : ℝ → ℝ) (e : ℝ) (n : ℕ) : Set X :=
  {x | x ∈ M.hit θ e n ∧ ∀ j < n, e ≤ M.δ (M.S ((M.T θ)^[j] x))}

/-- The depth of the first landing below `e` is not in `[u, e - u]`. -/
def edge (M : Kicked X) (θ : ℝ → ℝ) (e u : ℝ) : Set X :=
  {x | ∃ n, x ∈ M.first θ e n ∧ M.δ (M.S ((M.T θ)^[n] x)) ∉ Icc u (e - u)}

/-- The first landing below `e`, kicked by `s`, returns. -/
def back (M : Kicked X) (θ : ℝ → ℝ) (e s : ℝ) : Set X :=
  {x | ∃ n, x ∈ M.first θ e n ∧ M.K s (M.S ((M.T θ)^[n] x)) ∈ M.D}

lemma first_unique {θ : ℝ → ℝ} {e : ℝ} {x : X} {n m : ℕ} (hn : x ∈ M.first θ e n)
    (hm : x ∈ M.first θ e m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd hn.1.2 (not_lt.mpr (hm.2 n h))
  · exact h
  · exact absurd hm.1.2 (not_lt.mpr (hn.2 m h))

lemma edge_subset (θ : ℝ → ℝ) (e u : ℝ) : M.edge θ e u ⊆ M.reach θ e :=
  fun _ ⟨n, hn, _⟩ => mem_iUnion.mpr ⟨n, hn.1⟩

lemma reach_bend_subset {θ : ℝ → ℝ} {c Λ e u : ℝ} (hu : 0 < u) (hue : u ≤ e)
    (hc : ∀ d ≤ e, θ d = c) :
    M.reach (bend θ c Λ e u) u ⊆ M.edge θ e u ∪ M.back θ e Λ := by
  intro x hx
  have hag : ∀ d, e ≤ d → bend θ c Λ e u d = θ d := fun d hd => bend_of_ge hu hd
  obtain ⟨n, h1, h2⟩ := exists_first (reach_subset hag (reach_mono _ hue hx))
  by_cases hb : M.δ (M.S ((M.T θ)^[n] x)) ∈ Icc u (e - u)
  · exact .inr ⟨n, ⟨h1, h2⟩, kicked_returns hue (fun d hd => (hag d hd).symm) h1 h2 hb.1
      (bend_of_le hu hc hb.2) hx⟩
  · exact .inl ⟨n, ⟨h1, h2⟩, hb⟩

/-! ### Joint measurability -/

section Param

variable {Ω : Type*} [MeasurableSpace Ω] {θ : Ω → ℝ → ℝ}

lemma measurable_iterate (hθ : Measurable fun q : Ω × ℝ => θ q.1 q.2) (n : ℕ) :
    Measurable fun q : Ω × X => (M.T (θ q.1))^[n] q.2 := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    simp only [Function.iterate_succ_apply', T]
    have h1 := M.measS.comp ih
    exact M.measK.comp ((hθ.comp (measurable_fst.prodMk (M.measδ.comp h1))).prodMk h1)

lemma measurableSet_first (hθ : Measurable fun q : Ω × ℝ => θ q.1 q.2) (e : ℝ) (n : ℕ) :
    MeasurableSet {q : Ω × X | q.2 ∈ M.first (θ q.1) e n} := by
  have hd (j : ℕ) : Measurable fun q : Ω × X => M.δ (M.S ((M.T (θ q.1))^[j] q.2)) :=
    M.measδ.comp (M.measS.comp (measurable_iterate hθ j))
  have h1 : {q : Ω × X | q.2 ∈ M.first (θ q.1) e n} =
      ((⋂ j, ⋂ _ : j ≤ n, {q : Ω × X | (M.T (θ q.1))^[j] q.2 ∈ M.D}) ∩
        {q | M.δ (M.S ((M.T (θ q.1))^[n] q.2)) < e}) ∩
      ⋂ j, ⋂ _ : j < n, {q : Ω × X | e ≤ M.δ (M.S ((M.T (θ q.1))^[j] q.2))} := by
    ext q; simp [first, hit]
  rw [h1]
  exact ((MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurable_iterate hθ j M.measD).inter (measurableSet_lt (hd n) measurable_const)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (hd j))

lemma measurableSet_reach (hθ : Measurable fun q : Ω × ℝ => θ q.1 q.2) (e : ℝ) :
    MeasurableSet {q : Ω × X | q.2 ∈ M.reach (θ q.1) e} := by
  have h1 : {q : Ω × X | q.2 ∈ M.reach (θ q.1) e} = ⋃ n, {q | q.2 ∈ M.first (θ q.1) e n} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => exists_first h, fun ⟨n, hn⟩ => mem_iUnion.mpr ⟨n, hn.1⟩⟩
  rw [h1]
  exact .iUnion fun n => measurableSet_first hθ e n

lemma measurableSet_edge (hθ : Measurable fun q : Ω × ℝ => θ q.1 q.2) (e u : ℝ) :
    MeasurableSet {q : Ω × X | q.2 ∈ M.edge (θ q.1) e u} := by
  have h1 : {q : Ω × X | q.2 ∈ M.edge (θ q.1) e u} = ⋃ n, {q | q.2 ∈ M.first (θ q.1) e n} ∩
      (fun q : Ω × X => M.δ (M.S ((M.T (θ q.1))^[n] q.2))) ⁻¹' (Icc u (e - u))ᶜ := by
    ext q; simp [edge]
  rw [h1]
  exact .iUnion fun n => (measurableSet_first hθ e n).inter
    ((M.measδ.comp (M.measS.comp (measurable_iterate hθ n))) measurableSet_Icc.compl)

end Param

lemma measurableSet_back {θ : ℝ → ℝ} (hθ : Measurable θ) (e : ℝ) :
    MeasurableSet {q : ℝ × X | q.2 ∈ M.back θ e q.1} := by
  have hθ' : Measurable fun q : ℝ × ℝ => (fun _ : ℝ => θ) q.1 q.2 := hθ.comp measurable_snd
  have h1 : {q : ℝ × X | q.2 ∈ M.back θ e q.1} = ⋃ n, {q | q.2 ∈ M.first θ e n} ∩
      (fun q : ℝ × X => M.K q.1 (M.S ((M.T θ)^[n] q.2))) ⁻¹' M.D := by
    ext q; simp [back]
  rw [h1]
  exact .iUnion fun n => (measurableSet_first (θ := fun _ : ℝ => θ) hθ' e n).inter
    ((M.measK.comp (measurable_fst.prodMk
      (M.measS.comp (measurable_iterate (θ := fun _ : ℝ => θ) hθ' n)))) M.measD)

variable {L q e₁ : ℝ}

/-- The uniform distribution on `[0, L]`. -/
noncomputable def unif (L : ℝ) : Measure ℝ :=
  (ENNReal.ofReal L)⁻¹ • volume.restrict (Icc 0 L)

lemma isProbabilityMeasure_unif (hL : 0 < L) : IsProbabilityMeasure (unif L) :=
  ⟨by simp [unif, ENNReal.inv_mul_cancel, hL]⟩

/-- In the mean over the kicks the proportion `q` of the first landings escapes. -/
lemma lintegral_back_le (μ : Measure X) [IsFiniteMeasure μ] (hL : 0 < L) (hq1 : q ≤ 1)
    (hM : M.Leaky L q e₁) {θ : ℝ → ℝ} (hθ : Measurable θ) {e : ℝ} (he₁ : e ≤ e₁) :
    ∫⁻ s, μ (M.back θ e s) ∂(unif L) ≤ ENNReal.ofReal (1 - q) * μ (M.reach θ e) := by
  have hGm := measurableSet_back (M := M) hθ e
  have hEm : MeasurableSet (M.reach θ e) := .iUnion fun n => measurableSet_hit hθ e n
  have h2 : ∫⁻ s in Icc 0 L, μ (M.back θ e s) =
      ∫⁻ x, (volume.restrict (Icc 0 L)) {s | x ∈ M.back θ e s} ∂μ :=
    (Measure.prod_apply (μ := volume.restrict (Icc 0 L)) (ν := μ) hGm).symm.trans
      (Measure.prod_apply_symm (μ := volume.restrict (Icc 0 L)) (ν := μ) hGm)
  have h5 : ∫⁻ s in Icc 0 L, μ (M.back θ e s) ≤
      ENNReal.ofReal ((1 - q) * L) * μ (M.reach θ e) := by
    rw [h2, ← setLIntegral_const, ← lintegral_indicator hEm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ M.reach θ e
    · rw [indicator_of_mem hx, Measure.restrict_apply' measurableSet_Icc]
      obtain ⟨n, h1, h3⟩ := exists_first hx
      refine (measure_mono fun s hs => ?_).trans (hM (M.S ((M.T θ)^[n] x))
        (M.pos _ (h1.1 n le_rfl)) (h1.2.trans_le he₁))
      obtain ⟨m, hm, hm'⟩ := hs.1
      rw [first_unique hm ⟨h1, h3⟩] at hm'
      exact ⟨hs.2, hm'⟩
    · have : {s | x ∈ M.back θ e s} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro s ⟨n, hn, -⟩
        exact hx (mem_iUnion.mpr ⟨n, hn.1⟩)
      simp [this]
  have hL0 : ENNReal.ofReal L ≠ 0 := by simpa using hL
  rw [unif, lintegral_smul_measure, smul_eq_mul]
  calc (ENNReal.ofReal L)⁻¹ * ∫⁻ s in Icc 0 L, μ (M.back θ e s)
      ≤ (ENNReal.ofReal L)⁻¹ * (ENNReal.ofReal ((1 - q) * L) * μ (M.reach θ e)) := by gcongr
    _ = (ENNReal.ofReal L * (ENNReal.ofReal L)⁻¹) *
          (ENNReal.ofReal (1 - q) * μ (M.reach θ e)) := by
        rw [ENNReal.ofReal_mul (by linarith)]; ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hL0 ENNReal.ofReal_ne_top, one_mul]

/-- **The random step**, with levels that do not depend on the noise. -/
lemma random_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure X) [IsFiniteMeasure μ] (hL : 0 < L) (hq : 0 < q) (hq1 : q ≤ 1)
    (hM : M.Leaky L q e₁) {θ : Ω → ℝ → ℝ} (hθ : Measurable fun p : Ω × ℝ => θ p.1 p.2)
    {c : Ω → ℝ} {e : ℝ} (he : 0 < e) (he₁ : e ≤ e₁) (hc : ∀ ω, ∀ d ≤ e, θ ω d = c ω) :
    ∃ u > 0, u ≤ e / 2 ∧
      ∫⁻ ω, ∫⁻ s, μ (M.reach (bend (θ ω) (c ω) s e u) u) ∂(unif L) ∂P ≤
        ENNReal.ofReal (1 - q / 2) * ∫⁻ ω, μ (M.reach (θ ω) e) ∂P := by
  have := isProbabilityMeasure_unif hL
  have hθω (ω : Ω) : Measurable (θ ω) := hθ.comp measurable_prodMk_left
  let u : ℕ → ℝ := fun n => e / (n + 2)
  have hu0 : ∀ n, 0 < u n := fun n => by positivity
  have hu2 : ∀ n, u n ≤ e / 2 := fun n =>
    div_le_div_of_nonneg_left he.le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  have hanti : Antitone u := fun a b hab =>
    div_le_div_of_nonneg_left he.le (by positivity) (by gcongr)
  have hut : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hEmeas : Measurable fun ω => μ (M.reach (θ ω) e) :=
    measurable_measure_prodMk_left (measurableSet_reach hθ e)
  have hBmeas (n : ℕ) : Measurable fun ω => μ (M.edge (θ ω) e (u n)) :=
    measurable_measure_prodMk_left (measurableSet_edge hθ e (u n))
  have hBω (ω : Ω) : Tendsto (fun n => μ (M.edge (θ ω) e (u n))) atTop (𝓝 0) := by
    have h1 : Antitone fun n => M.edge (θ ω) e (u n) := fun a b hab x ⟨n, hn, hx⟩ =>
      ⟨n, hn, fun h => hx ⟨(hanti hab).trans h.1, h.2.trans (by linarith [hanti hab])⟩⟩
    have h2 : ⋂ n, M.edge (θ ω) e (u n) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_iInter] at hx
      obtain ⟨m, hm, -⟩ := hx 0
      have h3 := M.pos _ (hm.1.1 m le_rfl)
      have h4 := hm.1.2
      have h5 : ∀ᶠ n in atTop, u n < min (M.δ (M.S ((M.T (θ ω))^[m] x)))
          (e - M.δ (M.S ((M.T (θ ω))^[m] x))) :=
        hut.eventually_lt_const (lt_min h3 (by linarith))
      obtain ⟨n, hn⟩ := h5.exists
      have h6 := lt_min_iff.mp hn
      obtain ⟨m', hm', hx'⟩ := hx n
      rw [first_unique hm' hm] at hx'
      exact hx' ⟨h6.1.le, by linarith⟩
    have h3 := tendsto_measure_iInter_atTop (μ := μ) (fun n =>
      (measurable_prodMk_left (measurableSet_edge hθ e (u n)) :
        MeasurableSet (Prod.mk ω ⁻¹' _)).nullMeasurableSet) h1 ⟨0, measure_ne_top _ _⟩
    have h4 : (⋂ n, Prod.mk ω ⁻¹' {q : Ω × X | q.2 ∈ M.edge (θ q.1) e (u n)}) = ∅ := h2
    rw [h4, measure_empty] at h3
    exact h3
  have hBt : Tendsto (fun n => ∫⁻ ω, μ (M.edge (θ ω) e (u n)) ∂P) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ => μ univ) hBmeas
      (fun n => .of_forall fun ω => measure_mono (subset_univ _)) (by simp)
      (.of_forall hBω)
    simpa using this
  set m := ∫⁻ ω, μ (M.reach (θ ω) e) ∂P with hm
  obtain ⟨n, hn⟩ : ∃ n, ∫⁻ ω, μ (M.edge (θ ω) e (u n)) ∂P ≤ ENNReal.ofReal (q / 2) * m := by
    by_cases h0 : m = 0
    · refine ⟨0, (lintegral_mono fun ω => measure_mono (edge_subset _ _ _)).trans ?_⟩
      rw [← hm, h0]; simp
    · have : 0 < ENNReal.ofReal (q / 2) * m := ENNReal.mul_pos (by simpa using hq) h0
      exact ((hBt.eventually_lt_const this).exists).imp fun n hn => hn.le
  refine ⟨u n, hu0 n, hu2 n, ?_⟩
  have hpt (ω : Ω) : ∫⁻ s, μ (M.reach (bend (θ ω) (c ω) s e (u n)) (u n)) ∂(unif L) ≤
      μ (M.edge (θ ω) e (u n)) + ENNReal.ofReal (1 - q) * μ (M.reach (θ ω) e) := by
    calc _ ≤ ∫⁻ s, (μ (M.edge (θ ω) e (u n)) + μ (M.back (θ ω) e s)) ∂(unif L) :=
          lintegral_mono fun s => (measure_mono (reach_bend_subset (hu0 n)
            (by linarith [hu2 n]) (hc ω))).trans (measure_union_le _ _)
      _ = μ (M.edge (θ ω) e (u n)) + ∫⁻ s, μ (M.back (θ ω) e s) ∂(unif L) := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ _ := by gcongr; exact lintegral_back_le μ hL hq1 hM (hθω ω) he₁
  calc _ ≤ ∫⁻ ω, (μ (M.edge (θ ω) e (u n)) + ENNReal.ofReal (1 - q) * μ (M.reach (θ ω) e)) ∂P :=
        lintegral_mono hpt
    _ = ∫⁻ ω, μ (M.edge (θ ω) e (u n)) ∂P + ENNReal.ofReal (1 - q) * m := by
        rw [lintegral_add_left (hBmeas n), lintegral_const_mul _ hEmeas]
    _ ≤ ENNReal.ofReal (q / 2) * m + ENNReal.ofReal (1 - q) * m := by gcongr
    _ = ENNReal.ofReal (1 - q / 2) * m := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 2; ring

/-! ### The infinite product -/

/-- The law of independent values, uniform on `[0, L]`. -/
noncomputable def noise (L : ℝ) (hL : 0 < L) : Measure (ℕ → ℝ) :=
  haveI := isProbabilityMeasure_unif hL
  Measure.infinitePi fun _ : ℕ => unif L

instance (hL : 0 < L) : IsProbabilityMeasure (noise L hL) := by
  have := isProbabilityMeasure_unif hL
  unfold noise; infer_instance

lemma ae_mem_noise (hL : 0 < L) : ∀ᵐ ω ∂(noise L hL), ∀ i, ω i ∈ Icc 0 L := by
  have := isProbabilityMeasure_unif hL
  refine ae_all_iff.mpr fun i => ?_
  have h1 : ∀ᵐ s ∂(unif L), s ∈ Icc 0 L :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => unif L) i).quasiMeasurePreserving.ae h1

/-- Replacing one value by a fresh one does not change the law. -/
lemma map_update_noise (hL : 0 < L) (k : ℕ) :
    ((noise L hL).prod (unif L)).map (fun p : (ℕ → ℝ) × ℝ => Function.update p.1 k p.2) =
      noise L hL := by
  have := isProbabilityMeasure_unif hL
  have hmeas : Measurable fun p : (ℕ → ℝ) × ℝ => Function.update p.1 k p.2 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = k
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  unfold noise
  refine Measure.eq_infinitePi (fun _ : ℕ => unif L) fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  by_cases hk : k ∈ s
  · have h1 : (fun p : (ℕ → ℝ) × ℝ => Function.update p.1 k p.2) ⁻¹' (Set.pi s t) =
        (Set.pi (s.erase k) t) ×ˢ t k := by
      ext p
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨fun i hi => by simpa [Function.update_of_ne hi.1] using h i hi.2,
          by simpa using h k hk⟩
      · rintro ⟨h2, h3⟩ i hi
        by_cases hik : i = k
        · subst hik; simpa using h3
        · simpa [Function.update_of_ne hik] using h2 i ⟨hik, hi⟩
    rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ fun i hi => ht i (Finset.mem_of_mem_erase hi),
      Finset.prod_erase_mul _ _ hk]
  · have h1 : (fun p : (ℕ → ℝ) × ℝ => Function.update p.1 k p.2) ⁻¹' (Set.pi s t) =
        (Set.pi s t) ×ˢ univ := by
      ext p
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, and_true]
      refine forall₂_congr fun i hi => ?_
      have hik : i ≠ k := by rintro rfl; exact hk hi
      rw [Function.update_of_ne hik]
    rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ fun i hi => ht i hi]
    simp

lemma lintegral_noise (hL : 0 < L) (k : ℕ) {f : (ℕ → ℝ) → ENNReal} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(noise L hL) =
      ∫⁻ ω, ∫⁻ s, f (Function.update ω k s) ∂(unif L) ∂(noise L hL) := by
  have := isProbabilityMeasure_unif hL
  have hmeas : Measurable fun p : (ℕ → ℝ) × ℝ => Function.update p.1 k p.2 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = k
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  conv_lhs => rw [← map_update_noise hL k, lintegral_map hf hmeas]
  exact lintegral_prod _ (hf.comp hmeas).aemeasurable

/-- A stage: a delay that depends on the first `k` values and is constant below the level `e`. -/
structure RStage (L e₁ : ℝ) (k : ℕ) where
  θ : (ℕ → ℝ) → ℝ → ℝ
  e : ℝ
  c : (ℕ → ℝ) → ℝ
  smooth : ∀ ω, ContDiff ℝ (⊤ : ℕ∞) (θ ω)
  meas : Measurable fun p : (ℕ → ℝ) × ℝ => θ p.1 p.2
  measc : Measurable c
  e_pos : 0 < e
  e_le : e ≤ e₁
  const : ∀ ω, ∀ d ≤ e, θ ω d = c ω
  indep : ∀ ω i s, k ≤ i → θ (Function.update ω i s) = θ ω ∧ c (Function.update ω i s) = c ω
  c_mem : ∀ ω, (∀ i, ω i ∈ Icc 0 L) → c ω ∈ Icc 0 L

lemma exists_next_random (μ : Measure X) [IsFiniteMeasure μ] (hL : 0 < L) (hq : 0 < q)
    (hq1 : q ≤ 1) (hM : M.Leaky L q e₁) (k : ℕ) (s : RStage L e₁ k) :
    ∃ s' : RStage L e₁ (k + 1), s'.e ≤ s.e / 2 ∧
      (∀ ω d, s.e ≤ d → s'.θ ω d = s.θ ω d) ∧
      (∀ ω, ∀ d ≤ s.e - s'.e, s'.θ ω d = ω k) ∧
      (∀ ω, (∀ i, ω i ∈ Icc 0 L) → ∀ d ≤ s.e, s'.θ ω d ∈ Icc 0 L) ∧
      ∫⁻ ω, μ (M.reach (s'.θ ω) s'.e) ∂(noise L hL) ≤
        ENNReal.ofReal (1 - q / 2) * ∫⁻ ω, μ (M.reach (s.θ ω) s.e) ∂(noise L hL) := by
  obtain ⟨u, hu, hu2, hle⟩ := random_step (noise L hL) μ hL hq hq1 hM s.meas s.e_pos s.e_le s.const
  have he := s.e_pos
  have hmeas : Measurable fun p : (ℕ → ℝ) × ℝ => bend (s.θ p.1) (s.c p.1) (p.1 k) s.e u p.2 := by
    unfold bend
    exact s.meas.add ((((measurable_pi_apply k).comp measurable_fst).sub
      (s.measc.comp measurable_fst)).mul (Real.smoothTransition.continuous.measurable.comp
        ((measurable_const.sub measurable_snd).div_const u)))
  refine ⟨⟨fun ω => bend (s.θ ω) (s.c ω) (ω k) s.e u, u, fun ω => ω k,
    fun ω => contDiff_bend (s.smooth ω) _ _ _ _, hmeas, measurable_pi_apply k, hu,
    by linarith [s.e_le], fun ω d hd => bend_of_le hu (s.const ω) (by linarith),
    fun ω i t hi => ?_, fun ω h => h k⟩, hu2, fun ω d hd => bend_of_ge hu hd,
    fun ω d hd => bend_of_le hu (s.const ω) hd,
    fun ω h d hd => bend_mem (s.const ω) (s.c_mem ω h) (h k) hd, ?_⟩
  · obtain ⟨h1, h2⟩ := s.indep ω i t (by omega)
    have h3 : Function.update ω i t k = ω k := Function.update_of_ne (by omega) _ _
    exact ⟨by rw [h1, h2, h3], h3⟩
  · refine le_trans (le_of_eq ?_) hle
    have hf : Measurable fun ω => μ (M.reach (bend (s.θ ω) (s.c ω) (ω k) s.e u) u) :=
      measurable_measure_prodMk_left
        (measurableSet_reach (θ := fun ω => bend (s.θ ω) (s.c ω) (ω k) s.e u) hmeas u)
    refine (lintegral_noise hL k hf).trans ?_
    refine lintegral_congr fun ω => lintegral_congr fun t => ?_
    obtain ⟨h1, h2⟩ := s.indep ω k t le_rfl
    simp only [h1, h2, Function.update_self]

/-- **The almost sure theorem.**  The levels `e k` and the widths `r k` do not depend on the noise
`ω`.  For almost every sequence `ω` of independent uniform values the delay with the value `ω k`
on `[e (k + 1), e k - r k]` has a null set of oscillating orbits. -/
theorem ae_null (μ : Measure X) [IsFiniteMeasure μ] (hL : 0 < L) (hq : 0 < q) (hq1 : q ≤ 1)
    (he₁ : 0 < e₁) (hM : M.Leaky L q e₁) :
    ∃ (e r : ℕ → ℝ) (θ : (ℕ → ℝ) → ℝ → ℝ), e 0 = e₁ ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ k, 0 < r k ∧ 0 < e (k + 1) ∧ e (k + 1) ≤ e k - r k) ∧
      (∀ ω, ContDiffOn ℝ (⊤ : ℕ∞) (θ ω) (Ioi 0)) ∧
      (∀ ω, ∀ d ≥ e₁, θ ω d = 0) ∧
      (∀ ω k, ∀ d ∈ Icc (e (k + 1)) (e k - r k), θ ω d = ω k) ∧
      (∀ ω, (∀ i, ω i ∈ Icc 0 L) → ∀ d > 0, θ ω d ∈ Icc 0 L) ∧
      ∀ᵐ ω ∂(noise L hL), μ (M.osc (θ ω)) = 0 := by
  let s₀ : RStage L e₁ 0 := ⟨fun _ _ => 0, e₁, fun _ => 0, fun _ => contDiff_const,
    measurable_const, measurable_const, he₁, le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩,
    fun _ _ => ⟨le_rfl, hL.le⟩⟩
  choose nx h1 h2 h2' h3 h4 using exists_next_random (M := M) (e₁ := e₁) μ hL hq hq1 hM
  let s : (n : ℕ) → RStage L e₁ n := fun n => Nat.rec s₀ (fun n t => nx n t) n
  have hhalf (n : ℕ) : (s (n + 1)).e ≤ (s n).e / 2 := h1 _ _
  have hanti : Antitone fun n => (s n).e :=
    antitone_nat_of_succ_le fun n => (hhalf n).trans (by linarith [(s n).e_pos])
  have hpow (n : ℕ) : (s n).e ≤ e₁ * (1 / 2) ^ n := by
    induction n with
    | zero => simp [s, s₀]
    | succ n ih => rw [pow_succ]; linarith [hhalf n]
  have hlim : Tendsto (fun n => e₁ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul e₁
  have hex : ∀ d > 0, ∃ n, (s n).e < d := fun d hd =>
    ((hlim.eventually_lt_const hd).exists).imp fun n hn => (hpow n).trans_lt hn
  have hagree : ∀ ω n k d, (s n).e ≤ d → (s (n + k)).θ ω d = (s n).θ ω d := by
    intro ω n k d hd
    induction k with
    | zero => rfl
    | succ k ih => exact (h2 _ _ ω d ((hanti (Nat.le_add_right n k)).trans hd)).trans ih
  have hbound : ∀ ω, (∀ i, ω i ∈ Icc 0 L) → ∀ n d, (s n).θ ω d ∈ Icc 0 L := by
    intro ω hω n
    induction n with
    | zero => exact fun d => ⟨le_rfl, hL.le⟩
    | succ n ih =>
      intro d
      rcases le_total d (s n).e with hd | hd
      · exact h3 _ _ ω hω d hd
      · exact (h2 _ _ ω d hd).symm ▸ ih d
  classical
  let θ : (ℕ → ℝ) → ℝ → ℝ := fun ω d => if h : 0 < d then (s (Nat.find (hex d h))).θ ω d else 0
  have hθ : ∀ ω n d, (s n).e ≤ d → θ ω d = (s n).θ ω d := by
    intro ω n d hd
    have hd0 : 0 < d := (s n).e_pos.trans_le hd
    have h5 := Nat.find_spec (hex d hd0)
    simp only [θ, hd0, dite_true]
    rcases le_total n (Nat.find (hex d hd0)) with h | h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk]; exact hagree ω n k d hd
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      conv_rhs => rw [hk]
      exact (hagree ω _ k d h5.le).symm
  refine ⟨fun n => (s n).e, fun n => (s (n + 1)).e, θ, rfl,
    squeeze_zero (fun n => (s n).e_pos.le) hpow hlim,
    fun k => ⟨(s (k + 1)).e_pos, (s (k + 1)).e_pos, by linarith [hhalf k]⟩, fun ω d hd => ?_,
    fun ω d hd => hθ ω 0 d hd, fun ω k d hd => ?_, fun ω hω d hd => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hex d hd
    refine (((s n).smooth ω).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Ioi_mem_nhds hn] with x hx using hθ ω n x (le_of_lt hx)
  · rw [hθ ω (k + 1) d hd.1]; exact h2' _ _ ω d hd.2
  · obtain ⟨n, hn⟩ := hex d hd
    rw [hθ ω n d hn.le]; exact hbound ω hω n d
  · have hdecay (n : ℕ) : ∫⁻ ω, μ (M.reach ((s n).θ ω) (s n).e) ∂(noise L hL) ≤
        ENNReal.ofReal (1 - q / 2) ^ n * μ univ := by
      induction n with
      | zero =>
        refine (lintegral_mono fun ω => measure_mono (subset_univ _)).trans ?_
        simp
      | succ n ih =>
        rw [pow_succ']
        refine (h4 n (s n)).trans ?_
        rw [mul_assoc]
        gcongr
    have hle (ω : ℕ → ℝ) (n : ℕ) : μ (M.osc (θ ω)) ≤ μ (M.reach ((s n).θ ω) (s n).e) :=
      measure_mono ((osc_subset_reach (θ ω) (s n).e_pos).trans
        (reach_subset fun d hd => hθ ω n d hd))
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - q / 2) ^ n * μ univ) atTop (𝓝 0) := by
      have h5 : ENNReal.ofReal (1 - q / 2) < 1 := by
        rw [ENNReal.ofReal_lt_one]; linarith
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h5)
        (.inr (measure_ne_top μ univ))
    have hm : Measurable fun ω => ⨅ n, μ (M.reach ((s n).θ ω) (s n).e) :=
      Measurable.iInf fun n => measurable_measure_prodMk_left (measurableSet_reach (s n).meas _)
    have h0 : ∫⁻ ω, ⨅ n, μ (M.reach ((s n).θ ω) (s n).e) ∂(noise L hL) = 0 :=
      le_antisymm (ge_of_tendsto' ht fun n =>
        (lintegral_mono fun ω => iInf_le _ n).trans (hdecay n)) bot_le
    filter_upwards [(lintegral_eq_zero_iff hm).mp h0] with ω hω
    exact le_antisymm ((le_iInf (hle ω)).trans hω.le) bot_le

end Kicked

end ThreeBody.NullSet

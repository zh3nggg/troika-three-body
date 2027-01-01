import ThreeBody.KSHamiltonian

/-!
# The complex domain

The core consists of `|(u, U)| ≤ R` and *real* slow variables with `ρ ≤ |r| `, `|r| ≤ M`, `|P| ≤ Q`.
The domains are neighbourhoods of the core in `ℂ¹⁴`, of width at most `2 δ`.  The bound `M` only serves
to make the core compact; no estimate depends on it.
-/

open Set Matrix

open scoped Pointwise

namespace ThreeBody.KS

open FastPhase

/-- The core of the region. -/
def core (R ρ Q M : ℝ) : Set Phase :=
  {z | ‖z.1‖ ≤ R ∧ ∃ r P : Fin 3 → ℝ, ρ ≤ len r ∧ ‖r‖ ≤ M ∧ ‖P‖ ≤ Q ∧
    z.2 = (fun j => (r j : ℂ), fun j => (P j : ℂ))}

lemma isCompact_core (R ρ Q M : ℝ) : IsCompact (core R ρ Q M) := by
  let F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Slow := fun y => (fun j => (y.1 j : ℂ), fun j => (y.2 j : ℂ))
  have hF : Continuous F := by fun_prop
  have h1 : IsCompact {r : Fin 3 → ℝ | ρ ≤ len r ∧ ‖r‖ ≤ M} := by
    have : {r : Fin 3 → ℝ | ρ ≤ len r ∧ ‖r‖ ≤ M} = len ⁻¹' Ici ρ ∩ Metric.closedBall 0 M := by
      ext r; simp
    rw [this]
    exact (isCompact_closedBall _ _).inter_left (isClosed_Ici.preimage continuous_len)
  have h2 : IsCompact (Metric.closedBall (0 : Fin 3 → ℝ) Q) := isCompact_closedBall _ _
  have h3 : IsCompact (Metric.closedBall (0 : Fast) R) := isCompact_closedBall _ _
  have e : core R ρ Q M = Metric.closedBall (0 : Fast) R ×ˢ
      (F '' ({r : Fin 3 → ℝ | ρ ≤ len r ∧ ‖r‖ ≤ M} ×ˢ Metric.closedBall 0 Q)) := by
    ext z
    constructor
    · rintro ⟨a, r, P, b, c, d, e⟩
      exact ⟨by simpa using a, (r, P), ⟨⟨b, c⟩, by simpa using d⟩, e.symm⟩
    · rintro ⟨a, ⟨r, P⟩, ⟨⟨b, c⟩, d⟩, e⟩
      exact ⟨by simpa using a, r, P, b, c, by simpa using d, e.symm⟩
  rw [e]
  exact h3.prod ((h1.prod h2).image hF)

lemma turn_core {R ρ Q M : ℝ} {z : Phase} (hz : z ∈ core R ρ Q M) (s : ℝ) :
    turn s z ∈ core R ρ Q M := by
  obtain ⟨a, r, P, b⟩ := hz
  exact ⟨by rwa [norm_turn_fst], r, P, by rwa [turn_snd]⟩

/-- The open domain. -/
def region (R ρ Q M δ : ℝ) : Dom Phase where
  e := 0
  U := {z | ∃ z₀ ∈ core R ρ Q M, ‖z - z₀‖ < 2 * δ}
  isOpen := by
    have : {z | ∃ z₀ ∈ core R ρ Q M, ‖z - z₀‖ < 2 * δ}
        = ⋃ z₀ ∈ core R ρ Q M, Metric.ball z₀ (2 * δ) := by
      ext z; simp [dist_eq_norm]
    rw [this]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  inv x hx r := by rwa [smul_zero, add_zero]

/-- The exhausting closed neighbourhoods. -/
def layer (R ρ Q M δ s : ℝ) : Set Phase := {z | ∃ z₀ ∈ core R ρ Q M, ‖z - z₀‖ ≤ δ * min s 1}

lemma exhaustion {R ρ Q M δ : ℝ} (hδ : 0 < δ) :
    Exhaustion (region R ρ Q M δ) (layer R ρ Q M δ) δ where
  subset s z := by
    rintro ⟨z₀, h0, h⟩
    refine ⟨z₀, h0, h.trans_lt ?_⟩
    have := mul_le_mul_of_nonneg_left (min_le_right s 1) hδ.le
    linarith
  inv s x hx r := by
    change x + (r : ℂ) • (0 : Phase) ∈ _
    rwa [smul_zero, add_zero]
  compact s := by
    refine ⟨core R ρ Q M + Metric.closedBall 0 δ, ?_,
      (isCompact_core R ρ Q M).add (isCompact_closedBall _ _), fun x hx => ⟨0, ?_⟩⟩
    · rintro _ ⟨z₀, h0, w, hw, rfl⟩
      refine ⟨z₀, h0, ?_⟩
      have : ‖w‖ ≤ δ := by simpa using hw
      rw [add_sub_cancel_left]; linarith
    · obtain ⟨z₀, h0, h⟩ := hx
      change x + ((0 : ℤ) : ℂ) • (0 : Phase) ∈ _
      rw [smul_zero, add_zero]
      refine ⟨z₀, h0, x - z₀, ?_, by simp⟩
      have := mul_le_mul_of_nonneg_left (min_le_right s 1) hδ.le
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith
  mono := by
    rintro s t hst z ⟨z₀, h0, h⟩
    exact ⟨z₀, h0, h.trans (mul_le_mul_of_nonneg_left (min_le_min_right 1 hst) hδ.le)⟩
  pos := hδ
  thick := by
    rintro s t _ hst ht x ⟨z₀, h0, h⟩ y hy
    refine ⟨z₀, h0, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [min_eq_left (hst.le.trans ht)] at h
    rw [min_eq_left ht]
    have := norm_add_le (y - x) (x - z₀)
    rw [sub_add_sub_cancel] at this
    nlinarith

lemma core_subset_layer {R ρ Q M δ : ℝ} (hδ : 0 < δ) : core R ρ Q M ⊆ layer R ρ Q M δ (1 / 2) :=
  fun z hz => ⟨z, hz, by rw [sub_self, norm_zero]; positivity⟩

/-- The fast oscillator acts on the region. -/
lemma region_symmetry (σ : ℂ) (R ρ Q M δ : ℝ) :
    CircleSymmetry (region R ρ Q M δ) (poisson σ) (layer R ρ Q M δ) circle oscillator := by
  refine circleSymmetry σ rfl ?_ ?_
  · rintro z ⟨z₀, h0, h⟩ s
    exact ⟨turn s z₀, turn_core h0 s, by rwa [← map_sub, norm_turn]⟩
  · rintro r z ⟨z₀, h0, h⟩ s
    exact ⟨turn s z₀, turn_core h0 s, by rwa [← map_sub, norm_turn]⟩

/-! ### Norms of Hamiltonian vectors -/

lemma norm_eu (i : Fin 4) : ‖eu i‖ = 1 := by simp [eu, Prod.norm_def]
lemma norm_eU (i : Fin 4) : ‖eU i‖ = 1 := by simp [eU, Prod.norm_def]
lemma norm_er (i : Fin 3) : ‖er i‖ = 1 := by simp [er, Prod.norm_def, Pi.norm_single]
lemma norm_eP (i : Fin 3) : ‖eP i‖ = 1 := by simp [eP, Prod.norm_def, Pi.norm_single]

lemma norm_jay_le (σ : ℂ) (b : Phase →L[ℂ] ℂ) {a₁ a₂ a₃ a₄ : ℝ} (h1 : ∀ i, ‖b (eU i)‖ ≤ a₁)
    (h2 : ∀ i, ‖b (eu i)‖ ≤ a₂) (h3 : ∀ j, ‖σ * b (eP j)‖ ≤ a₃) (h4 : ∀ j, ‖σ * b (er j)‖ ≤ a₄) :
    ‖jay σ b‖ ≤ 4 * (a₁ + a₂) + 3 * (a₃ + a₄) := by
  rw [jay_apply, Finset.smul_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖b (eU i) • eu i - b (eu i) • eU i‖ ≤ a₁ + a₂ := fun i _ => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_eu, norm_eU, mul_one, mul_one]
      exact add_le_add (h1 i) (h2 i)
    refine (Finset.sum_le_sum this).trans ?_
    simp; linarith
  · refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.univ, ‖σ • (b (eP j) • er j - b (er j) • eP j)‖ ≤ a₃ + a₄ := fun j _ => by
      rw [smul_sub, smul_smul, smul_smul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_er, norm_eP, mul_one, mul_one]
      exact add_le_add (h3 j) (h4 j)
    refine (Finset.sum_le_sum this).trans ?_
    simp; linarith

lemma norm_coord_le (z : Phase) :
    (∀ i, ‖cu i z‖ ≤ ‖z‖) ∧ (∀ i, ‖cU i z‖ ≤ ‖z‖) ∧ (∀ j, ‖cr j z‖ ≤ ‖z‖) ∧ ∀ j, ‖cP j z‖ ≤ ‖z‖ :=
  ⟨fun i => (PiLp.norm_apply_le z.1 _).trans (norm_fst_le z),
   fun i => (PiLp.norm_apply_le z.1 _).trans (norm_fst_le z),
   fun j => (norm_le_pi_norm z.2.1 j).trans ((norm_fst_le z.2).trans (norm_snd_le z)),
   fun j => (norm_le_pi_norm z.2.2 j).trans ((norm_snd_le z.2).trans (norm_snd_le z))⟩

/-- A covector is controlled by its Hamiltonian vector. -/
lemma le_norm_jay (σ : ℂ) (b : Phase →L[ℂ] ℂ) :
    (∀ i, ‖b (eU i)‖ ≤ ‖jay σ b‖) ∧ (∀ i, ‖b (eu i)‖ ≤ ‖jay σ b‖) ∧
    (∀ j, ‖σ * b (eP j)‖ ≤ ‖jay σ b‖) ∧ ∀ j, ‖σ * b (er j)‖ ≤ ‖jay σ b‖ := by
  obtain ⟨n1, n2, n3, n4⟩ := norm_coord_le (jay σ b)
  refine ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
  · have : cu i (jay σ b) = b (eU i) := by simp [jay_apply, map_sum]
    rw [← this]; exact n1 i
  · have : cU i (jay σ b) = -b (eu i) := by simp [jay_apply, map_sum]
    rw [← norm_neg, ← this]; exact n2 i
  · have : cr j (jay σ b) = σ * b (eP j) := by simp [jay_apply, map_sum]
    rw [← this]; exact n3 j
  · have : cP j (jay σ b) = -(σ * b (er j)) := by simp [jay_apply, map_sum]
    rw [← norm_neg, ← this]; exact n4 j

/-- Brackets are bounded by the norms of the Hamiltonian vectors; the constant grows like `1 / σ`. -/
lemma jay_nondeg {σ : ℝ} (hσ : 0 < σ) (p q : Phase →L[ℂ] ℂ) :
    ‖p (jay σ q)‖ ≤ (8 + 6 / σ) * (‖jay σ p‖ * ‖jay σ q‖) := by
  obtain ⟨p1, p2, p3, p4⟩ := le_norm_jay σ p
  obtain ⟨q1, q2, q3, q4⟩ := le_norm_jay σ q
  set a := ‖jay σ p‖
  set b := ‖jay σ q‖
  have a0 : 0 ≤ a := norm_nonneg _
  have b0 : 0 ≤ b := norm_nonneg _
  have hs : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have ns : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ.le]
  rw [jay_apply, map_add, map_smul, map_sum, map_sum, Finset.smul_sum]
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖∑ i, p (q (eU i) • eu i - q (eu i) • eU i)‖ ≤ 8 * (a * b) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖p (q (eU i) • eu i - q (eu i) • eU i)‖ ≤ 2 * (a * b) := fun i _ => by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have := mul_le_mul (q1 i) (p2 i) (norm_nonneg _) b0
      have := mul_le_mul (q2 i) (p1 i) (norm_nonneg _) b0
      linarith
    refine (Finset.sum_le_sum this).trans ?_
    simp; linarith
  have t2 : ‖∑ j, (σ : ℂ) • p (q (eP j) • er j - q (er j) • eP j)‖ ≤ 6 / σ * (a * b) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.univ, ‖(σ : ℂ) • p (q (eP j) • er j - q (er j) • eP j)‖
        ≤ 2 / σ * (a * b) := fun j _ => by
      have e : (σ : ℂ) • p (q (eP j) • er j - q (er j) • eP j)
          = (σ : ℂ)⁻¹ * ((σ * q (eP j)) * (σ * p (er j)) - (σ * q (er j)) * (σ * p (eP j))) := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; field_simp
      rw [e, norm_mul, norm_inv, ns]
      have h : ‖(σ * q (eP j)) * (σ * p (er j)) - (σ * q (er j)) * (σ * p (eP j))‖
          ≤ 2 * (a * b) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul (σ * q (eP j)), norm_mul (σ * q (er j))]
        have := mul_le_mul (q3 j) (p4 j) (norm_nonneg _) b0
        have := mul_le_mul (q4 j) (p3 j) (norm_nonneg _) b0
        linarith
      refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hσ.le)).trans (le_of_eq ?_)
      field_simp
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp; ring
  linarith

end ThreeBody.KS

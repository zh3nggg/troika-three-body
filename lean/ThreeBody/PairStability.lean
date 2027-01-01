import ThreeBody.EnergyStep
import ThreeBody.HillSpace

/-!
# The pair keeps its energy for exponentially long times

`NBody.pair_energy_stable`: three bodies of arbitrary positive masses in space, without collisions.
Fix the total energy `-η < 0` and let the angular momentum `J` be large.  If at time `0` the bodies
`i, j` are the closest pair and their energy `E₁` satisfies `-η - b / J² ≤ E₁ ≤ -η / 2`, then
`|E₁(t) - E₁(0)| ≤ C / J³` for `0 ≤ t ≤ exp (a J²)`.  The constants depend only on the masses, on `η`
and on `b`.  The eccentricity of the pair is arbitrary (close encounters are allowed), and so are
the inclination and the outer orbit.
-/

open Set

namespace ThreeBody

/-- A quantity that cannot reach a barrier never does. -/
lemma trap {f : ℝ → ℝ} {T d e : ℝ} (hf : ContinuousOn f (Icc 0 T)) (hd : 0 < d) (he : e < d)
    (step : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, |f s - f 0| ≤ d) → |f t - f 0| ≤ e) :
    ∀ t ∈ Icc 0 T, |f t - f 0| ≤ e := by
  have inside : ∀ t ∈ Icc 0 T, |f t - f 0| < d := by
    intro t ht
    by_contra hcon
    have hcont : ContinuousOn (fun s => |f s - f 0|) (Icc 0 t) :=
      ((hf.mono (Icc_subset_Icc le_rfl ht.2)).sub continuousOn_const).abs
    set B := {s ∈ Icc 0 t | d ≤ |f s - f 0|} with hB
    have hBc : IsClosed B := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBb : BddBelow B := ⟨0, fun s hs => hs.1.1⟩
    have hr := hBc.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, not_lt.mp hcon⟩ hBb
    set r := sInf B
    have before : ∀ s ∈ Ico 0 r, |f s - f 0| < d := fun s hs => by
      by_contra h
      exact absurd (csInf_le hBb ⟨⟨hs.1, hs.2.le.trans hr.1.2⟩, not_lt.mp h⟩) (not_le.mpr hs.2)
    have hr0 : 0 < r := by
      refine hr.1.1.lt_of_ne fun h => ?_
      have := hr.2
      rw [← h, sub_self, abs_zero] at this
      exact absurd hd (not_lt.mpr this)
    have hC : IsClosed {s ∈ Icc 0 t | |f s - f 0| ≤ d} :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ico 0 r ⊆ {s ∈ Icc 0 t | |f s - f 0| ≤ d} := fun s hs =>
      ⟨⟨hs.1, hs.2.le.trans hr.1.2⟩, (before s hs).le⟩
    have hmem : r ∈ closure (Ico 0 r) := by rw [closure_Ico hr0.ne]; exact ⟨hr0.le, le_rfl⟩
    have h1 := (closure_minimal hsub hC hmem).2
    have h2 := step r ⟨hr.1.1, hr.1.2.trans ht.2⟩ fun s hs => by
      rcases hs.2.eq_or_lt with h | h
      · rw [h]; exact h1
      · exact (before s ⟨hs.1, h⟩).le
    linarith [hr.2]
  exact fun t ht => step t ht fun s hs => (inside s ⟨hs.1, hs.2.trans ht.2⟩).le

open KS Hill

lemma bound_pos {l μ ν g₁ g₂ R ρ Q : ℝ} (hl : 0 < l) (hμ : 0 < μ) (hν : 0 < ν) (h1 : 0 < g₁)
    (h2 : 0 < g₂) (hR : 0 ≤ R) (hρ : 0 < ρ) (hQ : 0 ≤ Q) : 0 < bound l μ ν g₁ g₂ R ρ Q := by
  unfold bound; positivity

/-- The arithmetic of the final estimate. -/
lemma final_bound {J T S c lam k Δ Cb ε δ A₁ a P Z : ℝ} (hJ : 1 ≤ J) (hc : 0 < c) (hlam : 0 < lam)
    (hk : 0 < k) (hCb : 0 < Cb) (hδ : 0 < δ) (hε : ε = Cb / J ^ 2) (hA₁ : 0 ≤ A₁) (S0 : 0 ≤ S)
    (hZ : 0 ≤ Z) (hS : S ≤ A₁ * (1 + T)) (ha : a = Real.log 2 * δ / (256 * Cb))
    (hT : T ≤ Real.exp (a * J ^ 2)) (hP : P = Z / J ^ 4)
    (h : c * (lam * k * Δ) ≤ 60 * (8 + 6 * J) * ε ^ 2
      + 40 * (8 + 6 * J) * ε ^ 2 * 2 ^ (-(δ / (256 * ε))) * S + P) :
    Δ ≤ (840 * Cb ^ 2 + 1120 * Cb ^ 2 * A₁ + Z) / (c * lam * k) / J ^ 3 := by
  have J0 : 0 < J := by linarith
  have j14 : 8 + 6 * J ≤ 14 * J := by linarith
  have e1 : (2 : ℝ) ^ (-(δ / (256 * ε))) = Real.exp (-(a * J ^ 2)) := by
    rw [Real.rpow_def_of_pos two_pos, ha, hε]; congr 1; field_simp
  have a0 : 0 ≤ a * J ^ 2 := by
    have := Real.log_pos one_lt_two
    rw [ha]; positivity
  have e2 : Real.exp (-(a * J ^ 2)) * S ≤ 2 * A₁ := by
    have h1 : 1 + T ≤ 2 * Real.exp (a * J ^ 2) := by linarith [Real.one_le_exp a0]
    calc Real.exp (-(a * J ^ 2)) * S ≤ Real.exp (-(a * J ^ 2)) * (A₁ * (2 * Real.exp (a * J ^ 2))) := by
          gcongr; exact hS.trans (by gcongr)
      _ = 2 * A₁ * (Real.exp (-(a * J ^ 2)) * Real.exp (a * J ^ 2)) := by ring
      _ = 2 * A₁ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have e3 : (8 + 6 * J) * ε ^ 2 ≤ 14 * Cb ^ 2 / J ^ 3 := by
    calc (8 + 6 * J) * ε ^ 2 ≤ 14 * J * ε ^ 2 := by gcongr
      _ = _ := by rw [hε]; field_simp
  have e4 : P ≤ Z / J ^ 3 := by
    rw [hP]
    exact div_le_div_of_nonneg_left hZ (by positivity) (pow_le_pow_right₀ hJ (by norm_num))
  have e5 : 0 ≤ (8 + 6 * J) * ε ^ 2 := by positivity
  have e6 : 40 * (8 + 6 * J) * ε ^ 2 * 2 ^ (-(δ / (256 * ε))) * S
      ≤ 40 * (14 * Cb ^ 2 / J ^ 3) * (2 * A₁) := by
    rw [e1]
    calc 40 * (8 + 6 * J) * ε ^ 2 * Real.exp (-(a * J ^ 2)) * S
        = 40 * ((8 + 6 * J) * ε ^ 2) * (Real.exp (-(a * J ^ 2)) * S) := by ring
      _ ≤ _ := by gcongr
  rw [div_div, le_div_iff₀ (by positivity)]
  have e7 : c * (lam * k * Δ) ≤ (840 * Cb ^ 2 + 1120 * Cb ^ 2 * A₁ + Z) / J ^ 3 := by
    have : (840 * Cb ^ 2 + 1120 * Cb ^ 2 * A₁ + Z) / J ^ 3
        = 60 * (14 * Cb ^ 2 / J ^ 3) + 40 * (14 * Cb ^ 2 / J ^ 3) * (2 * A₁) + Z / J ^ 3 := by ring
    rw [this]; linarith
  rw [le_div_iff₀ (by positivity)] at e7
  linarith

set_option maxHeartbeats 1000000 in
theorem Hill.Motion.pair_energy_stable {m₀ m₁ m₂ η b : ℝ} (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂)
    (hη : 0 < η) (hb : 0 ≤ b) : ∃ J₀ C a : ℝ, 0 < J₀ ∧ 0 < C ∧ 0 < a ∧
    ∀ (q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → Space) (A : Space →L[ℝ] Space) (J : ℝ),
      Motion m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ → (∀ x, inner ℝ (A x) x = 0) → (∀ x, ‖A x‖ ≤ ‖x‖) →
      energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ 0 = -η → spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ 0 = J →
      J₀ ≤ J → ‖q₁ 0 - q₀ 0‖ < ‖q₂ 0 - q₀ 0‖ → ‖q₁ 0 - q₀ 0‖ < ‖q₂ 0 - q₁ 0‖ →
      -η - b / J ^ 2 ≤ innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ 0 →
      innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ 0 ≤ -(η / 2) →
      ∀ t, 0 ≤ t → t ≤ Real.exp (a * J ^ 2) →
        |innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t - innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ 0| ≤ C / J ^ 3 := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = m₀ * m₁ / (m₀ + m₁) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have ν0 : 0 < ν := by rw [hν]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = capρ m₀ m₁ m₂ (b + 1) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; exact capρ_pos h0 h1 h2 (by linarith)
  obtain ⟨D, hD⟩ : ∃ D, D = capD m₀ m₁ m₂ (b + 1) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD, capD, ← hρ]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = 4 * (m₀ * m₁) / η := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = capG m₀ m₁ η := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG, capG]; positivity
  obtain ⟨l, hl, unit⟩ : ∃ l : ℝ, 0 < l ∧ 8 * μ * η * l ^ 4 = 1 := by
    refine ⟨√(√(1 / (8 * μ * η))), by positivity, ?_⟩
    rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨R, hR, hR2⟩ : ∃ R : ℝ, 0 ≤ R ∧ R ^ 2 = 40 * μ * l ^ 2 * (m₀ * m₁) :=
    ⟨√(40 * μ * l ^ 2 * (m₀ * m₁)), by positivity, Real.sq_sqrt (by positivity)⟩
  obtain ⟨Q, hQ, hQ2⟩ : ∃ Q : ℝ, 0 ≤ Q ∧ Q ^ 2 = 2 * ν * D :=
    ⟨√(2 * ν * D), by positivity, Real.sq_sqrt (by positivity)⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ρ / 64) 1 := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) one_pos
  have δ1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have δρ : δ ≤ ρ / 64 := by rw [hδ]; exact min_le_left _ _
  obtain ⟨Cb, hCb⟩ : ∃ Cb, Cb = bound l μ ν (m₀ * m₂) (m₁ * m₂) R ρ Q := ⟨_, rfl⟩
  have Cb0 : 0 < Cb := by
    rw [hCb]; exact bound_pos hl μ0 ν0 (by positivity) (by positivity) hR ρ0 hQ
  obtain ⟨c, hc⟩ : ∃ c, c = 8 * Real.pi * μ * l ^ 2 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨CT, hCT⟩ : ∃ CT, CT = 2 * (η + D) + X * (4 * (m₂ * (m₀ + m₁)) / ρ ^ 2) := ⟨_, rfl⟩
  have CT0 : 0 < CT := by rw [hCT]; positivity
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = (2 * G + CT) / (m₀ * m₁ * c) := ⟨_, rfl⟩
  have A₁0 : 0 < A₁ := by rw [hA₁]; positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = c * (2 * (l ^ 2 * R ^ 2 * ((m₀ * m₂ + m₁ * m₂)
      * (8 * (X + l ^ 2 * R ^ 2) / ρ ^ 2))) + 2 * (4 * μ * l ^ 4 * (X * D ^ 2))) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = (840 * Cb ^ 2 + 1120 * Cb ^ 2 * A₁ + Z)
      / (c * (4 * μ * l ^ 4) * (m₀ * m₁)) := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  have log2 := Real.log_pos one_lt_two
  obtain ⟨Hc, hHc⟩ : ∃ Hc, Hc = 2 * (m₀ * m₁ + m₀ * m₂ + m₁ * m₂) ^ 3 / (m₀ + m₁ + m₂) / η := ⟨_, rfl⟩
  have Hc0 : 0 < Hc := by rw [hHc]; positivity
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, F₁ = 128 * (l * (R + 2)) ^ 2 / ρ := ⟨_, rfl⟩
  have F₁0 : 0 ≤ F₁ := by rw [hF₁]; positivity
  obtain ⟨F₂, hF₂⟩ : ∃ F₂, F₂ = 2 * (X + l ^ 2 * R ^ 2) / ρ := ⟨_, rfl⟩
  have F₂0 : 0 ≤ F₂ := by rw [hF₂]; positivity
  obtain ⟨F₃, hF₃⟩ : ∃ F₃, F₃ = 512 * Cb / δ := ⟨_, rfl⟩
  have F₃0 : 0 ≤ F₃ := by rw [hF₃]; positivity
  have F₄0 : 0 < 4 / η := by positivity
  refine ⟨1 + 2 * G + Hc + F₁ + F₂ + F₃ + 4 / η + C, C, Real.log 2 * δ / (256 * Cb),
    by positivity, C0, by positivity, ?_⟩
  intro q₀ q₁ q₂ v₀ v₁ v₂ A J H hA hA' en spinJ hJ cl0 cl1 lo hi t ht hexp
  have J1 : 1 ≤ J := by linarith only [hJ, G0, Hc0, F₁0, F₂0, F₃0, F₄0, C0]
  have J0 : 0 < J := by linarith only [J1]
  have JJ : J ≤ J ^ 2 := le_self_pow₀ J1 two_ne_zero
  have J2 : 0 < J ^ 2 := by positivity
  have enT (t) : energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = -η := by rw [← en]; exact H.energy_const t 0
  have spT (t) : spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = J := by rw [← spinJ]; exact H.spin_const hA t 0
  have far : J ^ 2 * (2 * δ) + 4 * (l * (R + 2)) ^ 2 ≤ J ^ 2 * ρ / 16 := by
    have : F₁ ≤ J ^ 2 := by linarith only [hJ, G0, Hc0, F₁0, F₂0, F₃0, F₄0, C0, JJ]
    rw [hF₁, div_le_iff₀ ρ0] at this
    have h := mul_le_mul_of_nonneg_left δρ J2.le
    linarith only [this, h]
  have far2 : 2 * (X + l ^ 2 * R ^ 2) ≤ J ^ 2 * ρ := by
    have : F₂ ≤ J ^ 2 := by linarith only [hJ, G0, Hc0, F₁0, F₂0, F₃0, F₄0, C0, JJ]
    rwa [hF₂, div_le_iff₀ ρ0] at this
  have small : 512 * (Cb / J ^ 2) ≤ δ := by
    have : F₃ ≤ J ^ 2 := by linarith only [hJ, G0, Hc0, F₁0, F₂0, F₃0, F₄0, C0, JJ]
    rw [hF₃, div_le_iff₀ δ0] at this
    rw [← mul_div_assoc, div_le_iff₀ J2]; linarith only [this]
  have pair (s) := H.closest_pair hA hA' h0 h1 h2 (t₀ := 0) (by rw [en]; linarith) (by
    rw [en, spinJ, abs_neg, abs_of_pos hη]
    have : Hc < J ^ 2 := by linarith only [hJ, G0, Hc0, F₁0, F₂0, F₃0, F₄0, C0, JJ]
    rwa [hHc, div_lt_iff₀ hη] at this) cl0 cl1 s
  have dη : 1 / J ^ 2 ≤ η / 4 := by
    have : 4 / η ≤ J ^ 2 := by linarith only [hJ, G0, Hc0, F₁0, F₂0, F₃0, F₄0, C0, JJ]
    rw [div_le_iff₀ hη] at this
    rw [div_le_iff₀ J2]; linarith only [this]
  set f := innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ with hf
  have cf : Continuous f := by
    have c0 : Continuous q₀ := continuous_iff_continuousAt.mpr fun t => (H.dq₀ t).continuousAt
    have c1 : Continuous q₁ := continuous_iff_continuousAt.mpr fun t => (H.dq₁ t).continuousAt
    have d0 : Continuous v₀ := continuous_iff_continuousAt.mpr fun t => (H.dv₀ t).continuousAt
    have d1 : Continuous v₁ := continuous_iff_continuousAt.mpr fun t => (H.dv₁ t).continuousAt
    exact ((continuous_const.mul ((d1.sub d0).norm.pow 2)).div_const 2).sub
      (continuous_const.div (c1.sub c0).norm fun t => norm_ne_zero_iff.mpr (H.ne₀₁ t))
  refine trap cf.continuousOn (d := 1 / J ^ 2) (by positivity) ?_ ?_ t ⟨ht, le_rfl⟩
  · rw [div_lt_div_iff₀ (by positivity) J2]
    have : C < J := by linarith only [hJ, G0, Hc0, F₁0, F₂0, F₃0, F₄0, C0]
    have h := mul_lt_mul_of_pos_right this J2
    linarith only [h]
  intro T hT near
  have range (s) (hs : s ∈ Icc 0 T) : -η - (b + 1) / J ^ 2 ≤ f s ∧ f s ≤ -(η / 4) := by
    have a := abs_le.mp (near s hs)
    have e : (b + 1) / J ^ 2 = b / J ^ 2 + 1 / J ^ 2 := by ring
    rw [e]; constructor <;> linarith only [a.1, a.2, lo, hi, dη, hη]
  have good (s) (hs : s ∈ Icc 0 T) : Good m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ η (b + 1) J s :=
    H.good hA' h0 h1 h2 hη (by linarith) J0 (by rw [← hG]; linarith only [hJ, G0, Hc0, F₁0, F₂0, F₃0, F₄0, C0]) (spT s) (enT s)
      (pair s).1 (pair s).2 (range s hs).1 (range s hs).2
  obtain ⟨S, S0, hS, key⟩ := energy_step H h0 h1 h2 hη (by linarith) hl J1 hT.1 hμ hν unit enT
    hρ hD hX hR hR2 hQ hQ2 δ0 δ1 far far2 hCb rfl (by positivity) small good
    (fun s hs => (range s hs).2.trans (by linarith))
  rw [← hc, ← hG, ← hCT] at hS
  rw [← hc] at key
  have hS' : S ≤ A₁ * (1 + T) := by
    rw [hA₁, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h := mul_nonneg G0 hT.1
    linarith only [h, hS, CT0]
  rw [hC]
  refine final_bound (S := S) (T := T) (P := Z / J ^ 4) J1 c0 (by positivity) (by positivity) Cb0 δ0
    rfl A₁0.le S0 Z0 hS' rfl (hT.2.trans hexp) rfl (key.trans (le_of_eq ?_))
  rw [hZ]; field_simp

/-- **Stability of the pair for exponentially long times.**  Three bodies with arbitrary positive
masses obey Newton's equations in space without collisions, with the centre of mass at rest at the
origin. -/
theorem NBody.pair_energy_stable {m : Fin 3 → ℝ} (hm : ∀ l, 0 < m l) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) {η b : ℝ} (hη : 0 < η) (hb : 0 ≤ b) :
    ∃ J₀ C a : ℝ, 0 < J₀ ∧ 0 < C ∧ 0 < a ∧ ∀ q v : Fin 3 → ℝ → Space, NBody m q v →
      ∑ l, m l • q l 0 = 0 → ∑ l, m l • v l 0 = 0 → totalEnergy m q v 0 = -η →
      J₀ ≤ ‖angularMomentum m q v 0‖ →
      ‖q j 0 - q i 0‖ < ‖q k 0 - q i 0‖ → ‖q j 0 - q i 0‖ < ‖q k 0 - q j 0‖ →
      -η - b / ‖angularMomentum m q v 0‖ ^ 2
        ≤ Hill.innerEnergy (m i) (m j) (q i) (q j) (v i) (v j) 0 →
      Hill.innerEnergy (m i) (m j) (q i) (q j) (v i) (v j) 0 ≤ -(η / 2) →
      ∀ t, 0 ≤ t → t ≤ Real.exp (a * ‖angularMomentum m q v 0‖ ^ 2) →
        |Hill.innerEnergy (m i) (m j) (q i) (q j) (v i) (v j) t
          - Hill.innerEnergy (m i) (m j) (q i) (q j) (v i) (v j) 0|
            ≤ C / ‖angularMomentum m q v 0‖ ^ 3 := by
  obtain ⟨J₀, C, a, hJ₀, hC, ha, key⟩ :=
    Hill.Motion.pair_energy_stable (hm i) (hm j) (hm k) hη hb
  refine ⟨J₀, C, a, hJ₀, hC, ha, fun q v H hq hv en hJ c0 c1 lo hi t ht ht' => ?_⟩
  exact key _ _ _ _ _ _ _ _ (H.motion hij hik hjk hq hv) (inner_crossL_self _)
    (norm_crossL_le (norm_unit_le (angularMomentum m q v 0)))
    ((totalEnergy_eq hij hik hjk 0).symm.trans en) (spin_eq hij hik hjk 0) hJ c0 c1 lo hi t ht ht'

end ThreeBody

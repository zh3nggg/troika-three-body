import ThreeBody.CubicStep
import ThreeBody.PairStability

/-!
# A close pair keeps its energy up to `C / J⁴` for a time `exp (a J³)`

Three bodies with arbitrary positive masses, in space.  The result improves `NBody.pair_energy_stable`
both in the size of the change and in the exponent.
-/

open Set Matrix

namespace ThreeBody

open KS Hill

/-- The arithmetic of the final estimate. -/
lemma final_bound_cubic {J T S w Δ L δ A₁ a : ℝ} (hJ : 1 ≤ J) (hw : 0 < w) (hL : 0 < L) (hδ : 0 < δ)
    (hA₁ : 0 ≤ A₁) (S0 : 0 ≤ S) (hS : S ≤ A₁ * (1 + T)) (ha : a = Real.log 2 * δ / (256 * L ^ 38))
    (hT : T ≤ Real.exp (a * J ^ 3))
    (h : w * Δ ≤ 60 * (8 + 6 * J) * (L ^ 38 / J ^ 3) ^ 2
      + 40 * (8 + 6 * J) * (L ^ 38 / J ^ 3) ^ 2 * 2 ^ (-(δ / (256 * (L ^ 38 / J ^ 3)))) * (2 * S)
      + 2 * (L ^ 34 / J ^ 4)) :
    Δ ≤ (840 * L ^ 76 + 2240 * L ^ 76 * A₁ + 2 * L ^ 34) / w / J ^ 4 := by
  have J0 : 0 < J := by linarith
  have j14 : 8 + 6 * J ≤ 14 * J := by linarith
  have e1 : (2 : ℝ) ^ (-(δ / (256 * (L ^ 38 / J ^ 3)))) = Real.exp (-(a * J ^ 3)) := by
    rw [Real.rpow_def_of_pos two_pos, ha]; congr 1; field_simp
  have a0 : 0 ≤ a * J ^ 3 := by
    have := Real.log_pos one_lt_two
    rw [ha]; positivity
  have e2 : Real.exp (-(a * J ^ 3)) * S ≤ 2 * A₁ := by
    have h1 : 1 + T ≤ 2 * Real.exp (a * J ^ 3) := by linarith [Real.one_le_exp a0]
    calc Real.exp (-(a * J ^ 3)) * S ≤ Real.exp (-(a * J ^ 3)) * (A₁ * (2 * Real.exp (a * J ^ 3))) := by
          gcongr; exact hS.trans (by gcongr)
      _ = 2 * A₁ * (Real.exp (-(a * J ^ 3)) * Real.exp (a * J ^ 3)) := by ring
      _ = 2 * A₁ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have e3 : (8 + 6 * J) * (L ^ 38 / J ^ 3) ^ 2 ≤ 14 * L ^ 76 / J ^ 4 := by
    calc (8 + 6 * J) * (L ^ 38 / J ^ 3) ^ 2 ≤ 14 * J * (L ^ 38 / J ^ 3) ^ 2 := by gcongr
      _ = 14 * L ^ 76 / J ^ 5 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hJ (by norm_num))
  have e5 : 0 ≤ (8 + 6 * J) * (L ^ 38 / J ^ 3) ^ 2 := by positivity
  have e6 : 40 * (8 + 6 * J) * (L ^ 38 / J ^ 3) ^ 2 * 2 ^ (-(δ / (256 * (L ^ 38 / J ^ 3)))) * (2 * S)
      ≤ 80 * (14 * L ^ 76 / J ^ 4) * (2 * A₁) := by
    rw [e1]
    calc 40 * (8 + 6 * J) * (L ^ 38 / J ^ 3) ^ 2 * Real.exp (-(a * J ^ 3)) * (2 * S)
        = 80 * ((8 + 6 * J) * (L ^ 38 / J ^ 3) ^ 2) * (Real.exp (-(a * J ^ 3)) * S) := by ring
      _ ≤ _ := by gcongr
  rw [div_div, le_div_iff₀ (by positivity)]
  have e7 : w * Δ ≤ (840 * L ^ 76 + 2240 * L ^ 76 * A₁ + 2 * L ^ 34) / J ^ 4 := by
    have : (840 * L ^ 76 + 2240 * L ^ 76 * A₁ + 2 * L ^ 34) / J ^ 4
        = 60 * (14 * L ^ 76 / J ^ 4) + 80 * (14 * L ^ 76 / J ^ 4) * (2 * A₁)
          + 2 * (L ^ 34 / J ^ 4) := by ring
    rw [this]; linarith
  rw [le_div_iff₀ (by positivity)] at e7
  linarith

set_option maxHeartbeats 1000000 in
theorem Hill.Motion.pair_energy_stable_cubic {m₀ m₁ m₂ η b : ℝ} (h0 : 0 < m₀) (h1 : 0 < m₁)
    (h2 : 0 < m₂) (hη : 0 < η) (hb : 0 ≤ b) : ∃ J₀ C a : ℝ, 0 < J₀ ∧ 0 < C ∧ 0 < a ∧
    ∀ (q₀ q₁ q₂ v₀ v₁ v₂ : ℝ → Space) (A : Space →L[ℝ] Space) (J : ℝ),
      Motion m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ → (∀ x, inner ℝ (A x) x = 0) → (∀ x, ‖A x‖ ≤ ‖x‖) →
      energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ 0 = -η → spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ 0 = J →
      J₀ ≤ J → ‖q₁ 0 - q₀ 0‖ < ‖q₂ 0 - q₀ 0‖ → ‖q₁ 0 - q₀ 0‖ < ‖q₂ 0 - q₁ 0‖ →
      -η - b / J ^ 2 ≤ innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ 0 →
      innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ 0 ≤ -(η / 2) →
      ∀ t, 0 ≤ t → t ≤ Real.exp (a * J ^ 3) →
        |innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ t - innerEnergy m₀ m₁ q₀ q₁ v₀ v₁ 0| ≤ C / J ^ 4 := by
  have hm : 0 < m₀ + m₁ := by positivity
  have hM : 0 < m₀ + m₁ + m₂ := by positivity
  have hpi := Real.pi_pos
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = m₀ * m₁ / (m₀ + m₁) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = m₂ * (m₀ + m₁) / (m₀ + m₁ + m₂) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have ν0 : 0 < ν := by rw [hν]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, 2 * ρ = capρ m₀ m₁ m₂ (b + 1) := ⟨capρ m₀ m₁ m₂ (b + 1) / 2, by ring⟩
  have ρ0 : 0 < ρ := by have := capρ_pos h0 h1 h2 (b := b + 1) (by linarith); linarith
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
  obtain ⟨R, hR, hR2⟩ : ∃ R : ℝ, 0 ≤ R - 1 ∧ (R - 1) ^ 2 = 40 * μ * l ^ 2 * (m₀ * m₁) :=
    ⟨√(40 * μ * l ^ 2 * (m₀ * m₁)) + 1, by rw [add_sub_cancel_right]; positivity,
      by rw [add_sub_cancel_right]; exact Real.sq_sqrt (by positivity)⟩
  obtain ⟨Q, hQ, hQ2⟩ : ∃ Q : ℝ, 0 ≤ Q - 1 ∧ (Q - 1) ^ 2 = 2 * ν * D :=
    ⟨√(2 * ν * D) + 1, by rw [add_sub_cancel_right]; positivity,
      by rw [add_sub_cancel_right]; exact Real.sq_sqrt (by positivity)⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ρ / 192) (1 / 3) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by norm_num)
  have δ1 : δ ≤ 1 / 3 := by rw [hδ]; exact min_le_right _ _
  have δρ : 3 * δ ≤ ρ / 64 := by
    have : δ ≤ ρ / 192 := by rw [hδ]; exact min_le_left _ _
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = 8 * Real.pi * μ * l ^ 2 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have k0 : 0 < m₀ * m₁ := by positivity
  have g0 : 0 < m₀ * m₂ := by positivity
  have g1 : 0 < m₁ * m₂ := by positivity
  -- the large constant
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2 + m₀ * m₂ + m₁ * m₂ + 1 / η + 1 / ν + l ^ 2 + c * (m₀ * m₁) + 1 / ρ
    + 1 / δ + (R + 1) + (Q + 1) := ⟨_, rfl⟩
  have p1 : 0 < 1 / η := by positivity
  have p2 : 0 < 1 / ν := by positivity
  have p3 : 0 < l ^ 2 := by positivity
  have p4 : 0 < c * (m₀ * m₁) := by positivity
  have p5 : 0 < 1 / ρ := by positivity
  have p6 : 0 < 1 / δ := by positivity
  have Λ2 : 2 ≤ Λ := by linarith only [hΛ, g0, g1, p1, p2, p3, p4, p5, p6, hR, hQ]
  have Λ0 : 0 < Λ := by linarith only [Λ2]
  obtain ⟨CT, hCT⟩ : ∃ CT, CT = 2 * (η + D) + X * (4 * (m₂ * (m₀ + m₁)) / (2 * ρ) ^ 2) := ⟨_, rfl⟩
  have CT0 : 0 < CT := by rw [hCT]; positivity
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = (2 * G + CT) / (m₀ * m₁ * c) := ⟨_, rfl⟩
  have A₁0 : 0 < A₁ := by rw [hA₁]; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = c * (m₀ * m₁) / (2 * η) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = (840 * Λ ^ 76 + 2240 * Λ ^ 76 * A₁ + 2 * Λ ^ 34) / w := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  have log2 := Real.log_pos one_lt_two
  obtain ⟨Hc, hHc⟩ : ∃ Hc, Hc = 2 * (m₀ * m₁ + m₀ * m₂ + m₁ * m₂) ^ 3 / (m₀ + m₁ + m₂) / η := ⟨_, rfl⟩
  have Hc0 : 0 < Hc := by rw [hHc]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = Λ ^ 40 := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; positivity
  have F0 : 0 < 4 / η := by positivity
  refine ⟨1 + 2 * G + Hc + W + 4 / η + C, C, Real.log 2 * δ / (256 * Λ ^ 38),
    by positivity, C0, by positivity, ?_⟩
  intro q₀ q₁ q₂ v₀ v₁ v₂ A J H hA hA' en spinJ hJ cl0 cl1 lo hi t ht hexp
  have J1 : 1 ≤ J := by linarith only [hJ, G0, Hc0, W0, F0, C0]
  have J0 : 0 < J := by linarith only [J1]
  have JJ : J ≤ J ^ 2 := le_self_pow₀ J1 two_ne_zero
  have J2 : 0 < J ^ 2 := by positivity
  have enT (t) : energy m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = -η := by rw [← en]; exact H.energy_const t 0
  have spT (t) : spin A m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ t = J := by rw [← spinJ]; exact H.spin_const hA t 0
  let d : Data := ⟨l, J, μ, ν, η, m₀ * m₁, m₀ * m₂, m₁ / (m₀ + m₁), m₁ * m₂, -(m₀ / (m₀ + m₁)),
    hl, J0, μ0, ν0, hη, unit⟩
  have eck : d.ck = c * (m₀ * m₁) := by rw [hc]; rfl
  have B : d.Big R ρ Q δ Λ :=
    { two := Λ2
      g₁ := g0.le
      g₂ := g1.le
      g_le := by
        change m₀ * m₂ + m₁ * m₂ ≤ Λ; linarith only [hΛ, g0, g1, p1, p2, p3, p4, p5, p6, hR, hQ]
      η_le := by change 1 / η ≤ Λ; linarith only [hΛ, g0, g1, p1, p2, p3, p4, p5, p6, hR, hQ]
      ν_le := by change 1 / ν ≤ Λ; linarith only [hΛ, g0, g1, p1, p2, p3, p4, p5, p6, hR, hQ]
      l_le := by change l ^ 2 ≤ Λ; linarith only [hΛ, g0, g1, p1, p2, p3, p4, p5, p6, hR, hQ]
      ck_le := by
        rw [eck, abs_of_pos p4]; linarith only [hΛ, g0, g1, p1, p2, p3, p4, p5, p6, hR, hQ]
      β₁ := by
        change |m₁ / (m₀ + m₁)| ≤ 1
        rw [abs_of_pos (by positivity)]; exact (div_le_one hm).mpr (by linarith)
      β₂ := by
        change |-(m₀ / (m₀ + m₁))| ≤ 1
        rw [abs_neg, abs_of_pos (by positivity)]; exact (div_le_one hm).mpr (by linarith)
      ρ0 := ρ0
      ρ_le := by linarith only [hΛ, g0, g1, p1, p2, p3, p4, p5, p6, hR, hQ]
      δ0 := δ0
      δ_le := by linarith only [hΛ, g0, g1, p1, p2, p3, p4, p5, p6, hR, hQ]
      δ1 := δ1
      δρ := δρ
      R_le := by linarith only [hΛ, g0, g1, p1, p2, p3, p4, p5, p6, hR, hQ]
      Q_le := by linarith only [hΛ, g0, g1, p1, p2, p3, p4, p5, p6, hR, hQ]
      J_le := by change Λ ^ 40 ≤ J; rw [← hW]; linarith only [hJ, G0, Hc0, W0, F0, C0] }
  have pair (s) := H.closest_pair hA hA' h0 h1 h2 (t₀ := 0) (by rw [en]; linarith) (by
    rw [en, spinJ, abs_neg, abs_of_pos hη]
    have : Hc < J ^ 2 := by linarith only [hJ, G0, Hc0, W0, F0, C0, JJ]
    rwa [hHc, div_lt_iff₀ hη] at this) cl0 cl1 s
  have dη : 1 / J ^ 2 ≤ η / 4 := by
    have : 4 / η ≤ J ^ 2 := by linarith only [hJ, G0, Hc0, W0, F0, C0, JJ]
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
    have : C < J ^ 2 := by linarith only [hJ, G0, Hc0, W0, F0, C0, JJ]
    have h := mul_lt_mul_of_pos_right this J2
    linarith only [h]
  intro T hT near
  have range (s) (hs : s ∈ Icc 0 T) : -η - (b + 1) / J ^ 2 ≤ f s ∧ f s ≤ -(η / 4) := by
    have a := abs_le.mp (near s hs)
    have e : (b + 1) / J ^ 2 = b / J ^ 2 + 1 / J ^ 2 := by ring
    rw [e]; constructor <;> linarith only [a.1, a.2, lo, hi, dη, hη]
  have good (s) (hs : s ∈ Icc 0 T) : Good m₀ m₁ m₂ q₀ q₁ q₂ v₀ v₁ v₂ η (b + 1) J s :=
    H.good hA' h0 h1 h2 hη (by linarith) J0 (by rw [← hG]; linarith only [hJ, G0, Hc0, W0, F0, C0])
      (spT s) (enT s) (pair s).1 (pair s).2 (range s hs).1 (range s hs).2
  obtain ⟨S, S0, hS, key⟩ := energy_step_cubic H h0 h1 h2 B (b := b + 1) (by linarith) hT.1 hμ hν
    rfl rfl rfl rfl rfl enT hρ hD hX hR hR2 hQ hQ2 good
    (fun s hs => (range s hs).2.trans (by linarith))
  change m₀ * m₁ * (8 * Real.pi * μ * l ^ 2 * S) ≤ 2 * capG m₀ m₁ η
    + (2 * (η + D) + X * (4 * (m₂ * (m₀ + m₁)) / (2 * ρ) ^ 2)) * T at hS
  rw [← hc, ← hG, ← hCT] at hS
  rw [eck] at key
  change c * (m₀ * m₁) / (2 * η) * _ ≤ _ at key
  rw [← hw] at key
  have hS' : S ≤ A₁ * (1 + T) := by
    rw [hA₁, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h := mul_nonneg G0 hT.1
    linarith only [h, hS, CT0]
  rw [hC]
  exact final_bound_cubic J1 w0 Λ0 δ0 A₁0.le S0 hS' rfl (hT.2.trans hexp) key

/-- **Stability of the pair for exponentially long times, with the cubic exponent.**  Three bodies
with arbitrary positive masses obey Newton's equations in space without collisions, with the centre of
mass at rest at the origin.  If `i`, `j` is initially the closest pair, and its energy is between
`-η - b / J²` and `-η / 2`, where `-η` is the total energy and `J` the size of the angular momentum,
then for `J ≥ J₀` its energy changes by at most `C / J⁴` during the time `exp (a J³)`.  The constants
depend only on the masses, `η` and `b`. -/
theorem NBody.pair_energy_stable_cubic {m : Fin 3 → ℝ} (hm : ∀ l, 0 < m l) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {η b : ℝ} (hη : 0 < η) (hb : 0 ≤ b) :
    ∃ J₀ C a : ℝ, 0 < J₀ ∧ 0 < C ∧ 0 < a ∧ ∀ q v : Fin 3 → ℝ → Space, NBody m q v →
      ∑ l, m l • q l 0 = 0 → ∑ l, m l • v l 0 = 0 → totalEnergy m q v 0 = -η →
      J₀ ≤ ‖angularMomentum m q v 0‖ →
      ‖q j 0 - q i 0‖ < ‖q k 0 - q i 0‖ → ‖q j 0 - q i 0‖ < ‖q k 0 - q j 0‖ →
      -η - b / ‖angularMomentum m q v 0‖ ^ 2
        ≤ Hill.innerEnergy (m i) (m j) (q i) (q j) (v i) (v j) 0 →
      Hill.innerEnergy (m i) (m j) (q i) (q j) (v i) (v j) 0 ≤ -(η / 2) →
      ∀ t, 0 ≤ t → t ≤ Real.exp (a * ‖angularMomentum m q v 0‖ ^ 3) →
        |Hill.innerEnergy (m i) (m j) (q i) (q j) (v i) (v j) t
          - Hill.innerEnergy (m i) (m j) (q i) (q j) (v i) (v j) 0|
            ≤ C / ‖angularMomentum m q v 0‖ ^ 4 := by
  obtain ⟨J₀, C, a, hJ₀, hC, ha, key⟩ :=
    Hill.Motion.pair_energy_stable_cubic (hm i) (hm j) (hm k) hη hb
  refine ⟨J₀, C, a, hJ₀, hC, ha, fun q v H hq hv en hJ c0 c1 lo hi t ht ht' => ?_⟩
  exact key _ _ _ _ _ _ _ _ (H.motion hij hik hjk hq hv) (inner_crossL_self _)
    (norm_crossL_le (norm_unit_le (angularMomentum m q v 0)))
    ((totalEnergy_eq hij hik hjk 0).symm.trans en) (spin_eq hij hik hjk 0) hJ c0 c1 lo hi t ht ht'

end ThreeBody

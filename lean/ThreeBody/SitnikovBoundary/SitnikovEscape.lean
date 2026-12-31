import ThreeBody.SitnikovBoundary.PlaneStatistics
import ThreeBody.SitnikovBoundary.ParabolicPlane

/-!
# Elliptic Sitnikov problem, all eccentricities strictly between zero and one

Entry points using the actual Kepler law. The launch section uses absolute
dates and positive velocities. The state-plane statements allow both signs
of both coordinates at the same fixed date.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

variable {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E)

/-- The physical return count cannot be read from unrestricted total-map
preimages, since the total map freezes once a return fails. -/
theorem kepler_layers (n : ℕ) :
    closure (parabolicAt K.system n) = {p | ∃ k ≤ n, p ∈ parabolicAt K.system k} ∧
    closure (hyperbolicAt K.system n) = closure (escapeAt K.system n) ∧
    closure (escapeAt K.system n) =
      hyperbolicAt K.system n ∪ {p | ∃ k ≤ n, p ∈ parabolicAt K.system k} ∧
    (0 < n → ¬ IsClosed (escapeAt K.system n)) := by
  obtain ⟨g, _, _⟩ := K.exists_gates
  exact ⟨closure_parabolicAt g K.symmetric,
    closure_hyperbolicAt_eq_closure_escapeAt K.symmetric,
    closure_escapeAt g K.symmetric, not_isClosed_escapeAt g K.symmetric⟩

theorem kepler_selection {A : Set ℕ} {B : Set Start}
    (hlo : selectCounts A (hyperbolicAt K.system) ⊆ B)
    (hhi : B ⊆ selectCounts A (escapeAt K.system)) :
    interior B = selectCounts A (hyperbolicAt K.system) ∧
    frontier B = closure (seams K.system A) ∧
    (A.Infinite → frontier B = closure K.system.oscillatory) := by
  obtain ⟨g, _, _⟩ := K.exists_gates
  exact ⟨interior_selectCounts g K.symmetric hlo hhi,
    frontier_selectCounts g K.symmetric hlo hhi,
    fun h => frontier_infinite g K.symmetric h hlo hhi⟩

theorem kepler_counts (hp : p ∈ closure K.system.oscillatory)
    {U : Set Start} (hu : U ∈ 𝓝 p) :
    ∀ᶠ n in atTop, (U ∩ parabolicAt K.system n).Nonempty ∧
      (U ∩ hyperbolicAt K.system n).Nonempty := by
  obtain ⟨g, _, _⟩ := K.exists_gates
  exact all_late_counts g K.symmetric hp hu

lemma eventually_allowed (g : S.Gates) : ∃ M : ℕ, ∀ d : ℤ, (M : ℤ) ≤ d → allowed g d := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((g.threshold + (g.β - g.α)) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hM
  refine ⟨M, fun d hd => ?_⟩
  have h : (M : ℝ) ≤ d := by exact_mod_cast hd
  unfold allowed
  nlinarith [pi_pos]

/-- Every neighbourhood of the common boundary realizes every allowable
tail starting after every sufficiently late entry count, with arbitrarily
late prescribed initial year. A realization can be chosen on the boundary. -/
theorem kepler_late_codes :
    ∃ M : ℕ, ∀ p ∈ closure K.system.oscillatory, ∀ U ∈ 𝓝 p,
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, ∀ᶠ k : ℤ in atTop,
    ∀ d : ℕ → ℤ, (∀ i, (M : ℤ) ≤ d i) →
    ∃ q ∈ U, q ∈ closure K.system.oscillatory ∧
      (∀ j, Returns K.system.Z (K.system.land^[j] q)) ∧
      T < returnTime K.system.Z (K.system.land^[n] q) ∧
      ∀ i, |(K.system.land^[n+1+i] q).1.1 - 2 * π * calendar k d i| ≤ π / 2 ∧
        |returnTime K.system.Z (K.system.land^[n+1+i] q) - 2 * π * d i| < π := by
  obtain ⟨g, hα, hβ⟩ := K.exists_gates
  obtain ⟨M, hM⟩ := eventually_allowed g
  refine ⟨M, fun p hp U hu => ?_⟩
  filter_upwards [accessible_all_late g K.symmetric hp hu] with n hn
  intro T
  filter_upwards [hn T] with k hk
  intro d hd
  obtain ⟨q, hq, hc, hr, ht, h⟩ := infinite_realization g K.symmetric hk d
    (fun i => hM _ (hd i))
  refine ⟨q, hq, hc, hr, ht, fun i => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, _, h₃, h₄⟩ := h i
  rw [hα, hβ] at h₃ h₄
  rw [hα] at h₁
  rw [hβ] at h₂
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem kepler_plane_boundary (d : ℝ) :
    (Oscillatory (dist2 e E) d).Nonempty ∧
    interior (closure (Oscillatory (dist2 e E) d)) = ∅ ∧
    frontier (Escaping (dist2 e E) d) = closure (Oscillatory (dist2 e E) d) ∧
    frontier (planeUp K.system d) = closure (Oscillatory (dist2 e E) d) ∧
    frontier (planeDown K.system d) = closure (Oscillatory (dist2 e E) d) ∧
    frontier (planeUp K.system d \ planeZeroSpeed K.system d) = closure (Oscillatory (dist2 e E) d) ∧
    frontier (planeDown K.system d \ planeZeroSpeed K.system d) = closure (Oscillatory (dist2 e E) d) ∧
    closure (planeUp K.system d ∩ planeZeroSpeed K.system d) = closure (Oscillatory (dist2 e E) d) ∧
    closure (planeDown K.system d ∩ planeZeroSpeed K.system d) = closure (Oscillatory (dist2 e E) d) := by
  obtain ⟨g, _, _⟩ := K.exists_gates
  obtain ⟨hn, _, hi⟩ := g.constraint_plane K.symmetric d
  obtain ⟨hu, hl, hu', hl'⟩ := plane_signed_frontiers g K.symmetric d
  exact ⟨hn, hi, plane_frontier g K.symmetric d, hu, hl, hu', hl',
    plane_parabolic_frontiers g K.symmetric d⟩

/-- Uniform in the absolute date. The residual subset is allowed to
depend on the date and on the chosen countable family of schedules. -/
theorem kepler_statistics :
    ∃ C > 0, ∀ d : ℝ, ∀ {ι : Type} [Countable ι] {A : ι → Set ℕ}, (∀ j, (A j).Infinite) →
      ∀ F : ι → ℕ → ℝ,
      (∀ᶠ x : PlaneEdge K.system d in residual (PlaneEdge K.system d),
        planeHistoric K.system d C x.1 ∧ ∀ j, signalRegimes (K.system.state d x.1) C (A j) (F j)) ∧
      Dense {x : PlaneEdge K.system d |
        planeHistoric K.system d C x.1 ∧ ∀ j, signalRegimes (K.system.state d x.1) C (A j) (F j)} := by
  obtain ⟨g, _, _⟩ := K.exists_gates
  exact plane_historic_schedules g K.symmetric

/-- Explicit non-vacuity, with only inequalities on the eccentricity
as hypotheses and the equation of motion in the conclusion. -/
theorem sitnikov_historic {e : ℝ} (h₀ : 0 < e) (h₁ : e < 1) :
    ∃ E : ℝ → ℝ, Kepler e E ∧ ∃ C > 0, ∀ d : ℝ,
      ∃ z v : ℝ → ℝ, Motion (dist2 e E) d z v ∧
        (∀ R T, ∃ t, T ≤ t ∧ R < |z t|) ∧ (∀ T, ∃ t, T ≤ t ∧ z t = 0) ∧
        (∀ D > 0, cluster (mean fun t => max (-1) (min 1 (z t / D))) = Icc (-1) 1) ∧
        (∀ D ≥ C, cluster (mean fun t => max 0 (min 1 (|z t| - D))) = Icc 0 1) := by
  obtain ⟨E, K⟩ := exists_kepler h₀ h₁
  obtain ⟨C, hC, h⟩ := kepler_statistics K
  refine ⟨E, K, C, hC, fun d => ?_⟩
  obtain ⟨x₀, hx₀⟩ := (kepler_plane_boundary K d).1
  let : Nonempty (PlaneEdge K.system d) := ⟨⟨x₀, subset_closure hx₀⟩⟩
  obtain ⟨x, ⟨ho, hs, hu⟩, _⟩ := (h d (A := fun _ : Unit => univ)
    (fun _ => Set.infinite_univ) (fun _ => squareEnd)).2.nonempty
  obtain ⟨hheight, hzero⟩ := mem_Oscillatory_iff.mp ho
  exact ⟨_, _, K.system.motion_state d x.1, hheight, hzero, hs, hu⟩

end ThreeBody.Sitnikov.EscapeStrata

import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The pinning lemma

If, on a connected set `K`, a phase advance `τ` agrees modulo `2π` with a *bounded*
continuous function `φ`, and `K` contains a point where `τ` is large, then all of `K`
stays in the collar `C` and `τ` varies by at most `2 M` along `K`.
No dimension and no measure enters here.
-/

open Set Filter Topology

namespace ThreeBody

variable {X : Type*} [TopologicalSpace X]

/-- An integer multiple of `2π` of absolute value `< 2π` vanishes. -/
lemma int_mul_two_pi_eq_zero {n : ℤ} (h : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi) : n = 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [abs_mul, abs_of_pos hpi] at h
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h2 : |n| < 1 := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.mp h2

theorem pinning {K C : Set X} (hK : IsPreconnected K) (hC : IsOpen C)
    {τ φ : X → ℝ} (hτ : ContinuousOn τ (K ∩ C)) (hφ : ContinuousOn φ (K ∩ C))
    {M T₀ : ℝ} (hM : ∀ x ∈ K ∩ C, |φ x| ≤ M)
    (hper : ∀ x ∈ K ∩ C, ∃ n : ℤ, τ x - φ x = n * (2 * Real.pi))
    (hcl : ∀ x ∈ K, x ∈ closure {y ∈ K ∩ C | T₀ ≤ τ y} → x ∈ C)
    {x₀ : X} (hx₀ : x₀ ∈ K ∩ C) (hT : T₀ + 2 * M ≤ τ x₀) :
    K ⊆ C ∧ ∀ x ∈ K, |τ x - τ x₀| ≤ 2 * M := by
  classical
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set g : X → ℝ := fun x => τ x - φ x with hg
  have hgc : ContinuousOn g (K ∩ C) := hτ.sub hφ
  -- `g` is locally constant on `K ∩ C`
  have hloc : ∀ x : K, (x : X) ∈ C → ∀ᶠ y : K in 𝓝 x, (y : X) ∈ C ∧ g y = g x := by
    intro x hxC
    have h1 : ∀ᶠ y : K in 𝓝 x, (y : X) ∈ C :=
      continuous_subtypeVal.continuousAt.eventually (hC.mem_nhds hxC)
    have h2 : Tendsto (fun y : K => g y) (𝓝 x) (𝓝 (g x)) := by
      have h3 : Tendsto (fun y : K => (y : X)) (𝓝 x) (𝓝[K ∩ C] (x : X)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨continuous_subtypeVal.continuousAt, ?_⟩
        filter_upwards [h1] with y hy using ⟨y.2, hy⟩
      exact (hgc x ⟨x.2, hxC⟩).tendsto.comp h3
    have h4 : ∀ᶠ y : K in 𝓝 x, |g y - g x| < 2 * Real.pi := by
      have := (Metric.tendsto_nhds.mp h2) (2 * Real.pi) hpi
      simpa [Real.dist_eq] using this
    filter_upwards [h1, h4] with y hyC hy
    refine ⟨hyC, ?_⟩
    obtain ⟨m, hm⟩ := hper y ⟨y.2, hyC⟩
    obtain ⟨n, hn⟩ := hper x ⟨x.2, hxC⟩
    have h5 : g y - g x = ((m - n : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [hg]; rw [hm, hn]; push_cast; ring
    have h6 : m - n = 0 := int_mul_two_pi_eq_zero (by rw [← h5]; exact hy)
    have h7 : g y - g x = 0 := by rw [h5, h6]; simp
    linarith
  -- the set on which `g` keeps its value at `x₀`
  set W : Set K := {x | (x : X) ∈ C ∧ g x = g x₀} with hW
  have hWopen : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxC, hxg⟩
    filter_upwards [hloc x hxC] with y hy using ⟨hy.1, hy.2.trans hxg⟩
  have hWdeep : ∀ y : K, y ∈ W → T₀ ≤ τ y := by
    rintro y ⟨hyC, hyg⟩
    have h1 := hM y ⟨y.2, hyC⟩
    have h2 := hM x₀ hx₀
    simp only [hg] at hyg
    rw [abs_le] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hWclosed : IsClosed W := by
    refine isClosed_of_closure_subset ?_
    intro x hx
    have hxC : (x : X) ∈ C := by
      refine hcl x x.2 ?_
      have h1 : (x : X) ∈ closure (Subtype.val '' W) := closure_subtype.mp hx
      refine closure_mono ?_ h1
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨y.2, hy.1⟩, hWdeep y hy⟩
    obtain ⟨y, hy1, hy2⟩ := (mem_closure_iff_nhds.mp hx) _ (hloc x hxC)
    exact ⟨hxC, hy1.2.symm.trans hy2.2⟩
  have huniv : W = univ :=
    IsClopen.eq_univ ⟨hWclosed, hWopen⟩ ⟨⟨x₀, hx₀.1⟩, hx₀.2, rfl⟩
  have hall : ∀ x (hx : x ∈ K), x ∈ C ∧ g x = g x₀ := by
    intro x hx
    have : (⟨x, hx⟩ : K) ∈ W := by rw [huniv]; trivial
    exact this
  refine ⟨fun x hx => (hall x hx).1, fun x hx => ?_⟩
  obtain ⟨hxC, hxg⟩ := hall x hx
  have h1 := hM x ⟨hx, hxC⟩
  have h2 := hM x₀ hx₀
  simp only [hg] at hxg
  have h3 : τ x - τ x₀ = φ x - φ x₀ := by linarith
  rw [h3]
  calc |φ x - φ x₀| ≤ |φ x| + |φ x₀| := abs_sub _ _
    _ ≤ 2 * M := by linarith

end ThreeBody

import ThreeBody.SitnikovSize.Both
import ThreeBody.SitnikovBoundary.Coding

/-!
Seeding symbolic orbits with the date fixed. A single entering year works
uniformly on a short interval of dates and for any prescribed tail.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open scoped ENNReal
namespace ThreeBody.SitnikovSize

variable {S : System} {U : Set Start} {p q : Start}

/-- The vertical arc may depend on the date. Its left endpoint has a
uniform upper bound on the date of the first return. -/
lemma uniform_edges (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) :
    ∃ δ > 0, ∃ M : ℝ, ∀ t ∈ Icc p.1.1 (p.1.1+δ),
      ∃ (γ : ℝ → Start) (a b : ℝ), EdgeOfReturns S γ a b ∧
        (∀ s ∈ Icc a b, (γ s).1.1 = t) ∧ (∀ s ∈ Ico a b, γ s ∈ U) ∧
        (S.land (γ a)).1.1 < M := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  have hv := p.2
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt (show 0 < p.1.2 from hv)
    (show p.1.2-ε < p.1.2 by linarith))
  have hap := (le_max_left _ _).trans_lt ha
  have hae := (le_max_right _ _).trans_lt ha
  let l (t : ℝ) := start t a hap
  let u (t : ℝ) := start t (p.1.2+ε) (by linarith)
  have hc : Continuous l := Continuous.subtype_mk (by fun_prop) _
  have hd : Continuous u := Continuous.subtype_mk (by fun_prop) _
  have hl : Returns S.Z (l p.1.1) := slower_returns hp rfl ha'
  have hu : u p.1.1 ∈ S.hyperbolic :=
    exists_escape_speed (p := p) (q := u p.1.1) rfl
      (show p.1.2 < p.1.2+ε by linarith) (mem_parabolicAt_zero.mp hp).1
  let M := (S.land (l p.1.1)).1.1+1
  have hlim : ContinuousAt (fun t => (S.land (l t)).1.1) p.1.1 :=
    (by fun_prop : Continuous (fun q : Start => q.1.1)).continuousAt.comp
      ((continuousAt_land hl).comp hc.continuousAt)
  have hn : ∀ᶠ t in 𝓝 p.1.1, Returns S.Z (l t) ∧ u t ∈ S.hyperbolic ∧
      (S.land (l t)).1.1 < M ∧ |t-p.1.1| < ε := by
    refine (hc.continuousAt.eventually (S.launch.isOpen_returns.mem_nhds hl)).and ?_
    refine (hd.continuousAt.eventually (isOpen_hyperbolic.mem_nhds hu)).and ?_
    refine (hlim.eventually (gt_mem_nhds (show (S.land (l p.1.1)).1.1 < M by
      unfold M; linarith))).and ?_
    filter_upwards [Metric.ball_mem_nhds p.1.1 hε] with t ht
    simpa only [Real.dist_eq] using Metric.mem_ball.mp ht
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ/2, by linarith,M,fun t ht => ?_⟩
  have hball' : t ∈ Metric.ball p.1.1 δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨hr,he,hf,ht'⟩ := hh hball'
  have h₁ : a < S.speed t := by
    by_contra! h
    exact not_returns_of_speed_le (q := l t) h hr
  have h₂ : S.speed t ≤ p.1.2+ε := by
    by_contra! h
    exact he.1 (returns_of_lt_speed (S := S) (q := u t) h)
  let γ (s : ℝ) := start t (max s a) (lt_max_of_lt_right hap)
  have eq : γ a = l t := Subtype.ext (Prod.ext rfl (max_self a))
  have cl : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  refine ⟨γ,a,S.speed t,⟨h₁,cl.continuousOn,?_,?_⟩,fun _ _ => rfl,?_,by rwa [eq]⟩
  · intro s hs
    exact returns_of_lt_speed (q := γ s) (max_lt hs.2 h₁)
  · apply not_returns_of_speed_le
    exact le_max_left _ _
  · intro s hs
    apply hball
    change dist (t,max s a) p.1 < ε
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,max_eq_left hs.1]
    exact ⟨ht',abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩⟩

lemma tail_entry (g : S.Gates) (H : S.Symmetric) {t a b T : ℝ} {γ : ℝ → Start}
    (h : EdgeOfReturns S γ a b) (ht : ∀ s ∈ Icc a b, (γ s).1.1 = t)
    (hu : ∀ s ∈ Ico a b, γ s ∈ U) {k : ℤ}
    (hk : (S.land (γ a)).1.1 < g.α + 2 * π * k)
    (hl : t + max T g.threshold < g.α + 2 * π * k)
    {K : ℕ} (hK : g.threshold + (g.β-g.α) < 2*π*K) (u : ℕ → ℕ) :
    ∃ q ∈ U, q.1.1 = t ∧ Returns S.Z q ∧ T < returnTime S.Z q ∧
      (S.land q).1.1 ≤ g.β + 2*π*k ∧ Tracks S (2*π*K) (g.β-g.α) (S.land q) u := by
  obtain ⟨c,d,hsub,hlong,hcd⟩ := enter_strip g H h ht hk hl
  obtain ⟨f,h0,_,hf⟩ := years K u
  have hy (i : ℕ) : g.threshold+(g.β-g.α) <
      2*π*(((f (i+1)+k:ℤ):ℝ)-((f i+k:ℤ):ℝ)) := by
    rw [hf]
    push_cast
    linarith only [hK,mul_nonneg (show 0 ≤ 2*π*K by positivity)
      (Nat.cast_nonneg (α := ℝ) (u i))]
  have hh : g.IsArc (f 0+k) (S.land ∘ γ) c d := by simpa [h0] using hcd
  obtain ⟨s,hs,_,hh'⟩ := arc_schedule g H (fun i => f i+k) hy hh
  have hi := hsub hs
  refine ⟨γ s, hu s hi, ht s (Ico_subset_Icc_self hi), h.returns s hi,
    (le_max_left _ _).trans_lt (hlong s hs), ?_,tracks_years g (b := k) hf hh'⟩
  have hd := (hh' 0).2
  simp only [strip,h0,zero_add,Function.iterate_zero_apply,Function.comp_apply] at hd
  exact hd.2

end ThreeBody.SitnikovSize

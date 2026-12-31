import ThreeBody.Nested
import ThreeBody.SitnikovGates
import Mathlib.Topology.MetricSpace.Basic

/-!
# Oscillation from topological crossings, with inner degrees of freedom

`X` is a section of departures, `D` the open set of departures that come back, `Γ` the parabolic
departures.  The *label* in `Y` of a parabolic departure is the inner state that it carries to
infinity.  `L : X → X₂` is the passage near infinity, defined on `D`, and `G : X₂ → X` the passage
near the inner bodies, needed only on an open set `V`.  `loop y` is the closed curve of parabolic
arrivals that bring the inner state `y`, parametrised by the phase.

Two facts are used.  *Spiral*: along an arc of departures that ends on `Γ`, the arrivals follow
the loop of the final label while the phase tends to infinity.  *Crossing*: the image under `G` of
the loop of `y` leaves `D` through a point of `Γ` with label `y'`.  If `A` is an open set of labels
and every `y ∈ A` crosses to some `y' ∈ A`, then every arc that ends on `Γ` with a label in `A`
contains an orbit that comes back for ever, with flight times growing without bound.  The crossing
may be tangent to any order, and nothing is assumed on the dynamics in `Y`: it may be a rotation.
-/

open Set Filter Topology

namespace ThreeBody

/-- An arc in `D` whose last point lies in `Γ`. -/
structure EdgeArc {X : Type*} [TopologicalSpace X] (D Γ : Set X) (γ : ℝ → X) (a b : ℝ) :
    Prop where
  lt : a < b
  cont : ContinuousOn γ (Icc a b)
  inside : ∀ s ∈ Ico a b, γ s ∈ D
  last : γ b ∈ Γ

/-- Scattering data seen from two sections. -/
structure SoftScattering (X X₂ Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace X₂]
    [TopologicalSpace Y] where
  D : Set X
  Γ : Set X
  V : Set X₂
  L : X → X₂
  G : X₂ → X
  τ : X → ℝ
  label : X → Y
  loop : Y → ℝ → X₂
  isOpen_D : IsOpen D
  isOpen_V : IsOpen V
  cont_L : ContinuousOn L D
  cont_G : ContinuousOn G V
  cont_label : ContinuousOn label Γ
  period : ∀ y θ, loop y (θ + 2 * Real.pi) = loop y θ
  long : ∀ γ a b, EdgeArc D Γ γ a b → Tendsto (fun s => τ (γ s)) (𝓝[<] b) atTop
  spiral : ∀ γ a b, EdgeArc D Γ γ a b → ∃ θ : ℝ → ℝ, ContinuousOn θ (Ico a b) ∧
    Tendsto θ (𝓝[<] b) atTop ∧
    Tendsto (fun s => dist (L (γ s)) (loop (label (γ b)) (θ s))) (𝓝[<] b) (𝓝 0)

namespace SoftScattering

variable {X X₂ Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace X₂] [TopologicalSpace Y]
  (F : SoftScattering X X₂ Y)

/-- The image of the loop of `y` leaves `D` through a point of `Γ` with label `y'`: before it,
arbitrarily close, it is in `D`, and after it, arbitrarily close, outside the closure of `D`. -/
def Crosses (y y' : Y) : Prop :=
  ∃ θ₀, ContinuousAt (F.loop y) θ₀ ∧ F.loop y θ₀ ∈ F.V ∧ F.G (F.loop y θ₀) ∈ F.Γ ∧
    (∀ᶠ x in 𝓝 (F.G (F.loop y θ₀)), x ∈ closure F.D \ F.D → x ∈ F.Γ) ∧
    F.label (F.G (F.loop y θ₀)) = y' ∧
    (∃ᶠ θ in 𝓝[<] θ₀, F.G (F.loop y θ) ∈ F.D) ∧
    ∃ᶠ θ in 𝓝[>] θ₀, F.G (F.loop y θ) ∉ closure F.D

lemma period_nat (y : Y) (k : ℕ) (θ : ℝ) :
    F.loop y (θ + 2 * Real.pi * k) = F.loop y θ := by
  have h : Function.Periodic (F.loop y) (2 * Real.pi) := F.period y
  have := h.nat_mul k θ
  rwa [mul_comm] at this

/-- `G` maps a ball around a point of `V` into `V ∩ G ⁻¹' O` when `O` is a neighbourhood of the
image. -/
lemma exists_ball {x : X₂} (hx : x ∈ F.V) {O : Set X} (hO : O ∈ 𝓝 (F.G x)) :
    ∃ r > 0, ∀ y, dist y x < r → y ∈ F.V ∧ F.G y ∈ O := by
  have h1 : F.G ⁻¹' O ∈ 𝓝 x := (F.cont_G.continuousAt (F.isOpen_V.mem_nhds hx)) hO
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem (F.isOpen_V.mem_nhds hx) h1)
  exact ⟨r, hr, fun y hy => h hy⟩

/-- **The step.**  Beyond any point of the arc there is a smaller arc whose image is again an arc
that ends on `Γ`, with a label in any prescribed neighbourhood of `y'`. -/
lemma step {y y' : Y} (hc : F.Crosses y y') {A : Set Y} (hA : A ∈ 𝓝 y') {γ : ℝ → X} {a b : ℝ}
    (hγ : EdgeArc F.D F.Γ γ a b) (hy : F.label (γ b) = y) (N : ℝ) :
    ∃ a' b', a < a' ∧ a' ≤ b' ∧ b' < b ∧
      (∀ s ∈ Icc a' b', γ s ∈ F.D ∧ F.L (γ s) ∈ F.V ∧ N ≤ F.τ (γ s)) ∧
      EdgeArc F.D F.Γ ((F.G ∘ F.L) ∘ γ) a' b' ∧ F.label (((F.G ∘ F.L) ∘ γ) b') ∈ A := by
  obtain ⟨θ₀, hcont, hV₀, hΓ₀, hedge, hlabel, hbefore, hafter⟩ := hc
  obtain ⟨θ, hθc, hθ, hdist⟩ := F.spiral γ a b hγ
  rw [hy] at hdist
  -- near the crossing point the edge of `D` lies in `Γ` and has labels in `A`
  have h1 : ∀ᶠ x in 𝓝 (F.G (F.loop y θ₀)), x ∈ closure F.D \ F.D →
      x ∈ F.Γ ∧ F.label x ∈ A := by
    have h2 : ∀ᶠ x in 𝓝 (F.G (F.loop y θ₀)), x ∈ F.Γ → F.label x ∈ A :=
      eventually_nhdsWithin_iff.mp (F.cont_label _ hΓ₀ (by rwa [hlabel]))
    filter_upwards [hedge, h2] with x h3 h4 h5 using ⟨h3 h5, h4 (h3 h5)⟩
  obtain ⟨ε, hε, hball⟩ := F.exists_ball hV₀ h1
  -- a window of phases on which the loop stays in half of that ball
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
  obtain ⟨θ₁, hθ₁D, hθ₁⟩ := (hbefore.and_eventually
    (Ioo_mem_nhdsLT (show θ₀ - δ < θ₀ by linarith))).exists
  obtain ⟨θ₂, hθ₂D, hθ₂⟩ := (hafter.and_eventually
    (Ioo_mem_nhdsGT (show θ₀ < θ₀ + δ by linarith))).exists
  have hwin : ∀ x, θ₀ - δ < x → x < θ₀ + δ → dist (F.loop y x) (F.loop y θ₀) < ε / 2 :=
    fun x hx1 hx2 => hδb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hV₁ : F.loop y θ₁ ∈ F.V :=
    (hball _ ((hwin _ hθ₁.1 (by linarith [hθ₁.2])).trans (by linarith))).1
  have hV₂ : F.loop y θ₂ ∈ F.V :=
    (hball _ ((hwin _ (by linarith [hθ₂.1]) hθ₂.2).trans (by linarith))).1
  obtain ⟨r₁, hr₁, hb₁⟩ := F.exists_ball hV₁ (F.isOpen_D.mem_nhds hθ₁D)
  obtain ⟨r₂, hr₂, hb₂⟩ := F.exists_ball hV₂ (isClosed_closure.isOpen_compl.mem_nhds hθ₂D)
  set η := min (ε / 2) (min r₁ r₂) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min hr₁ hr₂)
  -- near the end of the arc the arrivals follow the loop closely and the flights are long
  have hev := (hdist.eventually (gt_mem_nhds hη0)).and
    ((F.long γ a b hγ).eventually (eventually_ge_atTop N))
  obtain ⟨c, hcb, hcs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp hev
  set c' := max c ((a + b) / 2) with hc'
  have hab := hγ.lt
  have hc'b : c' < b := max_lt hcb (by linarith)
  have hac' : a < c' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set c'' := (c' + b) / 2
  have h2 : c' < c'' := by simp only [c'']; linarith
  have h3 : c'' < b := by simp only [c'']; linarith
  have hnear : ∀ s ∈ Ico c'' b, dist (F.L (γ s)) (F.loop y (θ s)) < η ∧ N ≤ F.τ (γ s) :=
    fun s hs => hcs ⟨(le_max_left _ _).trans_lt (h2.trans_le hs.1), hs.2⟩
  -- a revolution in which the whole window of phases is run through
  obtain ⟨k, hk⟩ := exists_nat_gt ((θ c'' - θ₁) / (2 * Real.pi))
  rw [div_lt_iff₀ (by positivity)] at hk
  obtain ⟨d, hd1, hd2⟩ := ((hθ.eventually (eventually_gt_atTop (θ₂ + 2 * Real.pi * k))).and
    (Ioo_mem_nhdsLT h3)).exists
  have hsubd : Icc c'' d ⊆ Ico a b := fun x hx =>
    ⟨(hac'.trans h2).le.trans hx.1, hx.2.trans_lt hd2.2⟩
  obtain ⟨s, t, hs, hst, ht, hfs, hft, hstrip⟩ := Sitnikov.exists_crossing
    (A := θ₁ + 2 * Real.pi * k) (B := θ₂ + 2 * Real.pi * k) hd2.1.le (hθc.mono hsubd)
    (by nlinarith) (by linarith [hθ₁.2, hθ₂.1]) hd1
  have hsub : Icc s t ⊆ Ico c'' b := fun x hx =>
    ⟨hs.le.trans hx.1, hx.2.trans_lt (ht.trans hd2.2)⟩
  have hsub' : Icc s t ⊆ Ico a b := fun x hx =>
    ⟨(hac'.trans h2).le.trans (hsub hx).1, (hsub hx).2⟩
  -- all arrivals of this sub-arc are close to the crossing point
  have hclose : ∀ x ∈ Icc s t, dist (F.L (γ x)) (F.loop y θ₀) < ε := fun x hx => by
    have h4 := (hnear x (hsub hx)).1
    have h5 := hstrip x hx
    have h7 : F.loop y (θ x) = F.loop y (θ x - 2 * Real.pi * k) := by
      rw [← F.period_nat y k (θ x - 2 * Real.pi * k)]; congr 1; ring
    have h6 : dist (F.loop y (θ x)) (F.loop y θ₀) < ε / 2 := by
      rw [h7]
      exact hwin _ (by linarith [h5.1, hθ₁.1]) (by linarith [h5.2, hθ₂.2])
    calc dist (F.L (γ x)) (F.loop y θ₀)
        ≤ dist (F.L (γ x)) (F.loop y (θ x)) + dist (F.loop y (θ x)) (F.loop y θ₀) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h4.trans_le (min_le_left _ _)) h6
      _ = ε := by ring
  have hLc : ContinuousOn (F.L ∘ γ) (Icc s t) :=
    F.cont_L.comp (hγ.cont.mono (hsub'.trans Ico_subset_Icc_self)) fun x hx =>
      hγ.inside x (hsub' hx)
  have hSc : ContinuousOn ((F.G ∘ F.L) ∘ γ) (Icc s t) :=
    F.cont_G.comp hLc fun x hx => (hball _ (hclose x hx)).1
  have hsD : F.G (F.L (γ s)) ∈ F.D := (hb₁ _ (by
    have h4 := (hnear s (hsub ⟨le_rfl, hst.le⟩)).1
    rw [hfs, F.period_nat] at h4
    exact h4.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2
  have htD : F.G (F.L (γ t)) ∉ closure F.D := (hb₂ _ (by
    have h4 := (hnear t (hsub ⟨hst.le, le_rfl⟩)).1
    rw [hft, F.period_nat] at h4
    exact h4.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
  -- the first exit
  set U := Icc s t ∩ ((F.G ∘ F.L) ∘ γ) ⁻¹' F.Dᶜ with hU
  have hUc : IsClosed U :=
    hSc.preimage_isClosed_of_isClosed isClosed_Icc F.isOpen_D.isClosed_compl
  have hUb : BddBelow U := ⟨s, fun x hx => hx.1.1⟩
  have hu := hUc.csInf_mem ⟨t, ⟨hst.le, le_rfl⟩, fun h => htD (subset_closure h)⟩ hUb
  set u := sInf U
  have hsu : s < u := lt_of_le_of_ne hu.1.1 fun he => by
    have h4 : F.G (F.L (γ u)) ∉ F.D := hu.2
    rw [← he] at h4; exact h4 hsD
  have hsubu : Icc s u ⊆ Icc s t := Icc_subset_Icc_right hu.1.2
  have hin : ∀ x ∈ Ico s u, ((F.G ∘ F.L) ∘ γ) x ∈ F.D := fun x hx => by
    by_contra hcon
    exact absurd (csInf_le hUb ⟨⟨hx.1, hx.2.le.trans hu.1.2⟩, hcon⟩) (not_le.mpr hx.2)
  have hcu : ((F.G ∘ F.L) ∘ γ) u ∈ closure F.D := by
    have hcw : ContinuousWithinAt ((F.G ∘ F.L) ∘ γ) (Ico s u) u :=
      (hSc u hu.1).mono fun x hx => hsubu (Ico_subset_Icc_self hx)
    have hne : (𝓝[Ico s u] u).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hsu.ne]; exact ⟨hsu.le, le_rfl⟩
    exact mem_closure_of_tendsto hcw (eventually_nhdsWithin_of_forall hin)
  obtain ⟨hΓu, hAu⟩ := (hball _ (hclose u hu.1)).2 ⟨hcu, hu.2⟩
  exact ⟨s, u, (hac'.trans h2).trans hs, hsu.le, hu.1.2.trans_lt (ht.trans hd2.2),
    fun x hx => ⟨hγ.inside x (hsub' (hsubu hx)), (hball _ (hclose x (hsubu hx))).1,
      (hnear x (hsub (hsubu hx))).2⟩, ⟨hsu, hSc.mono hsubu, hin, hΓu⟩, hAu⟩

/-- **Oscillation without transversality, in any dimension.**  Let `A` be an open set of inner
states such that every `y ∈ A` crosses to some `y' ∈ A`.  Then every arc in `D` that ends on `Γ`
with a label in `A` contains a departure that comes back for ever, the `n`-th flight lasting at
least `N n`, for any prescribed sequence `N`. -/
theorem exists_oscillating {A : Set Y} (hA : IsOpen A)
    (hσ : ∀ y ∈ A, ∃ y' ∈ A, F.Crosses y y') {γ : ℝ → X} {a b : ℝ}
    (hγ : EdgeArc F.D F.Γ γ a b) (hy : F.label (γ b) ∈ A) (N : ℕ → ℝ) :
    ∃ s ∈ Ioo a b, ∀ n, (F.G ∘ F.L)^[n] (γ s) ∈ F.D ∧ F.L ((F.G ∘ F.L)^[n] (γ s)) ∈ F.V ∧
      N n ≤ F.τ ((F.G ∘ F.L)^[n] (γ s)) := by
  refine nested_arcs (F.G ∘ F.L) (fun n => {x | x ∈ F.D ∧ F.L x ∈ F.V ∧ N n ≤ F.τ x})
    (fun _ γ a b => EdgeArc F.D F.Γ γ a b ∧ F.label (γ b) ∈ A) ?_ ⟨hγ, hy⟩
  rintro n γ a b ⟨h1, h2⟩
  obtain ⟨y', hy', hc⟩ := hσ _ h2
  obtain ⟨a', b', h3, h4, h5, h6, h7, h8⟩ := F.step hc (hA.mem_nhds hy') h1 rfl (N n)
  exact ⟨a', b', h3, h4, h5, h6, h7, h8⟩

end SoftScattering

end ThreeBody

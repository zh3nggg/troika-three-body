import ThreeBody.SoftShadowing
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The soft theorem in coordinates near parabolic infinity

Coordinates `(q, t, z)` on a section of departures: `q = 0` is the stable manifold of infinity,
`q > 0` are the departures that come back, `t` is the phase of the inner binary, a point of the
circle, and `z` its shape.  (The phase must not be lifted to `ℝ`: over an annulus of shapes the
phase of the crossing may turn once.)
On the section of arrivals the coordinates are `(p, phase, z)` and `p = 0` is the unstable
manifold.  The structure `ParabolicInfinity` lists what is known about the passage near infinity:
as `q → 0` the arrival tends to the unstable manifold, the shape is kept, and the duration tends
to infinity.  For the planar three-body problem these are items of Theorems 5.2 and 5.4 (1) of
Guardia, Martin, Paradela and Seara (arXiv:2207.14351).  `Splits z z'` says that the
stable manifold is crossed, on the way back from infinity with shape `z`, by a parabolic
departure with shape `z'`.
-/

open Set Filter Topology

namespace ThreeBody

/-- What is used about the passage near infinity (`p₁`, `T`, `z₁`) and near the inner binary
(`G`, only on an open set `V`). -/
structure ParabolicInfinity (Z : Type*) [NormedAddCommGroup Z] where
  W : Set Z
  δ : ℝ
  p₁ : ℝ × Circle × Z → ℝ
  T : ℝ × Circle × Z → ℝ
  z₁ : ℝ × Circle × Z → Z
  V : Set (ℝ × Circle × Z)
  G : ℝ × Circle × Z → ℝ × Circle × Z
  δ_pos : 0 < δ
  isOpen_W : IsOpen W
  isOpen_V : IsOpen V
  cont_p : ContinuousOn p₁ {x | 0 < x.1 ∧ x.1 < δ ∧ x.2.2 ∈ W}
  cont_T : ContinuousOn T {x | 0 < x.1 ∧ x.1 < δ ∧ x.2.2 ∈ W}
  cont_z : ContinuousOn z₁ {x | 0 < x.1 ∧ x.1 < δ ∧ x.2.2 ∈ W}
  cont_G : ContinuousOn G V
  lim_p : ∀ t : Circle, ∀ z ∈ W, Tendsto p₁ (𝓝[{x | 0 < x.1 ∧ x.1 < δ ∧ x.2.2 ∈ W}] (0, t, z)) (𝓝 0)
  lim_T : ∀ t : Circle, ∀ z ∈ W, Tendsto T (𝓝[{x | 0 < x.1 ∧ x.1 < δ ∧ x.2.2 ∈ W}] (0, t, z)) atTop
  lim_z : ∀ t : Circle, ∀ z ∈ W, Tendsto z₁ (𝓝[{x | 0 < x.1 ∧ x.1 < δ ∧ x.2.2 ∈ W}] (0, t, z)) (𝓝 z)

namespace ParabolicInfinity

variable {Z : Type*} [NormedAddCommGroup Z] (P : ParabolicInfinity Z)

/-- Departures that come back. -/
def D : Set (ℝ × Circle × Z) := {x | 0 < x.1 ∧ x.1 < P.δ ∧ x.2.2 ∈ P.W}

/-- Passage near infinity. -/
noncomputable def L (x : ℝ × Circle × Z) : ℝ × Circle × Z := (P.p₁ x, x.2.1 * Circle.exp (P.T x), P.z₁ x)

/-- From one departure to the next. -/
noncomputable def next : ℝ × Circle × Z → ℝ × Circle × Z := P.G ∘ P.L

/-- Coming back with shape `z` one crosses the stable manifold, at some phase, from the side
`q > 0` to the side `q < 0`, at a parabolic departure with shape `z'`. -/
def Splits (z z' : Z) : Prop :=
  ∃ θ₀ : ℝ, ((0 : ℝ), Circle.exp θ₀, z) ∈ P.V ∧ (P.G (0, Circle.exp θ₀, z)).1 = 0 ∧
    (P.G (0, Circle.exp θ₀, z)).2.2 = z' ∧
    (∃ᶠ θ in 𝓝[<] θ₀, 0 < (P.G (0, Circle.exp θ, z)).1) ∧
    ∃ᶠ θ in 𝓝[>] θ₀, (P.G (0, Circle.exp θ, z)).1 < 0

/-- A transversal crossing in the right direction is a crossing. -/
lemma splits_of_deriv {z z' : Z} {θ₀ d : ℝ} (hV : ((0 : ℝ), Circle.exp θ₀, z) ∈ P.V)
    (h0 : (P.G (0, Circle.exp θ₀, z)).1 = 0) (hz : (P.G (0, Circle.exp θ₀, z)).2.2 = z')
    (hd : HasDerivAt (fun θ => (P.G (0, Circle.exp θ, z)).1) d θ₀) (hneg : d < 0) :
    P.Splits z z' := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (gt_mem_nhds hneg)
  refine ⟨θ₀, hV, h0, hz, Eventually.frequently ?_, Eventually.frequently ?_⟩
  · have h2 := (h1.filter_mono (nhdsWithin_mono θ₀ (s := Iio θ₀) (t := {θ₀}ᶜ)
      fun _ hx => ne_of_lt hx)).and
      self_mem_nhdsWithin
    filter_upwards [h2] with θ hθ
    have h3 : θ - θ₀ < 0 := sub_neg.mpr hθ.2
    have h4 := hθ.1
    simp only [slope_def_field, h0, sub_zero] at h4
    by_contra hcon
    exact absurd h4 (not_lt.mpr (div_nonneg_of_nonpos (not_lt.mp hcon) h3.le))
  · have h2 := (h1.filter_mono (nhdsWithin_mono θ₀ (s := Ioi θ₀) (t := {θ₀}ᶜ)
      fun _ hx => ne_of_gt hx)).and
      self_mem_nhdsWithin
    filter_upwards [h2] with θ hθ
    have h3 : 0 < θ - θ₀ := sub_pos.mpr hθ.2
    have h4 := hθ.1
    simp only [slope_def_field, h0, sub_zero] at h4
    by_contra hcon
    exact absurd h4 (not_lt.mpr (div_nonneg (not_lt.mp hcon) h3.le))

lemma isOpen_D : IsOpen P.D := by
  have h1 : IsOpen {x : ℝ × Circle × Z | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {x : ℝ × Circle × Z | x.1 < P.δ} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {x : ℝ × Circle × Z | x.2.2 ∈ P.W} :=
    P.isOpen_W.preimage (continuous_snd.comp continuous_snd)
  exact h1.inter (h2.inter h3)

/-- Along an arc in `D` ending at `q = 0`, everything takes its limit. -/
lemma tendsto_of_arc {γ : ℝ → ℝ × Circle × Z} {a b : ℝ}
    (h : EdgeArc P.D {x | x.1 = 0 ∧ x.2.2 ∈ P.W} γ a b) :
    Tendsto γ (𝓝[<] b) (𝓝[P.D] (0, (γ b).2.1, (γ b).2.2)) := by
  have h0 : γ b = (0, (γ b).2.1, (γ b).2.2) := Prod.ext h.last.1 rfl
  rw [← h0, ← nhdsWithin_Ico_eq_nhdsLT h.lt]
  exact tendsto_nhdsWithin_iff.mpr
    ⟨(h.cont b ⟨h.lt.le, le_rfl⟩).mono Ico_subset_Icc_self,
      eventually_nhdsWithin_of_forall h.inside⟩

/-- The data of the soft theorem. -/
noncomputable def toSoft : SoftScattering (ℝ × Circle × Z) (ℝ × Circle × Z) Z where
  D := P.D
  Γ := {x | x.1 = 0 ∧ x.2.2 ∈ P.W}
  V := P.V
  L := P.L
  G := P.G
  τ := P.T
  label := fun x => x.2.2
  loop := fun z θ => (0, Circle.exp θ, z)
  isOpen_D := P.isOpen_D
  isOpen_V := P.isOpen_V
  cont_L := P.cont_p.prodMk (((by fun_prop :
    Continuous fun x : ℝ × Circle × Z => x.2.1).continuousOn.mul
      (Circle.exp.continuous.comp_continuousOn P.cont_T)).prodMk P.cont_z)
  cont_G := P.cont_G
  cont_label := (continuous_snd.comp continuous_snd).continuousOn
  period z θ := by simp [Circle.exp_add]
  long γ a b h := (P.lim_T _ _ h.last.2).comp (P.tendsto_of_arc h)
  spiral γ a b h := by
    have hγ := P.tendsto_of_arc h
    have hW := h.last.2
    set u := (γ b).2.1 with hu
    -- near the end the phase of departure is close to `u`, so it has a continuous logarithm
    have hphase : Tendsto (fun s => ((γ s).2.1 / u : Circle)) (𝓝[<] b) (𝓝 1) := by
      have h1 : Tendsto (fun s => (γ s).2.1) (𝓝[<] b) (𝓝 u) :=
        ((by fun_prop : Continuous fun x : ℝ × Circle × Z => x.2.1).tendsto
          (0, (γ b).2.1, (γ b).2.2)).comp (hγ.mono_right nhdsWithin_le_nhds)
      simpa using h1.div_const' u
    have hphase' : Tendsto (fun s => (((γ s).2.1 / u : Circle) : ℂ)) (𝓝[<] b) (𝓝 1) := by
      have h1 := ((continuous_subtypeVal (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).tendsto
        (1 : Circle)).comp hphase
      exact h1
    have hslit : ∀ᶠ s in 𝓝[<] b, (((γ s).2.1 / u : Circle) : ℂ) ∈ Complex.slitPlane :=
      hphase'.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    obtain ⟨c, hcb, hcs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp
      (hslit.and (Ioo_mem_nhdsLT h.lt))
    have hcb' : c < b := hcb
    set c' := (c + b) / 2 with hc'
    have hcc' : c < c' := by linarith
    have hc'b : c' < b := by linarith
    -- the phase of arrival, continued by a constant to the left of `c'`
    have hmax : ∀ s ∈ Ico a b, max s c' ∈ Ioo a b ∧
        (((γ (max s c')).2.1 / u : Circle) : ℂ) ∈ Complex.slitPlane := fun s hs => by
      have h1 := hcs ⟨hcc'.trans_le (le_max_right s c'), max_lt hs.2 hc'b⟩
      exact ⟨h1.2, h1.1⟩
    refine ⟨fun s => Complex.arg u + Complex.arg ((γ (max s c')).2.1 / u : Circle)
      + P.T (γ (max s c')), ?_, ?_, ?_⟩
    · have h1 : ContinuousOn (fun s => γ (max s c')) (Ico a b) :=
        h.cont.comp (by fun_prop) fun s hs => Ioo_subset_Icc_self (hmax s hs).1
      refine (continuousOn_const.add ?_).add
        (P.cont_T.comp h1 fun s hs => h.inside _ (Ioo_subset_Ico_self (hmax s hs).1))
      intro s hs
      have h2 : ContinuousWithinAt (fun s => (((γ (max s c')).2.1 / u : Circle) : ℂ))
          (Ico a b) s :=
        ((by fun_prop : Continuous fun x : ℝ × Circle × Z => ((x.2.1 / u : Circle) : ℂ)
          ).continuousAt.comp_continuousWithinAt (h1 s hs))
      exact ContinuousAt.comp_continuousWithinAt
        (f := fun s => (((γ (max s c')).2.1 / u : Circle) : ℂ))
        (Complex.continuousAt_arg (hmax s hs).2) h2
    · have h1 : Tendsto (fun s => Complex.arg (((γ s).2.1 / u : Circle) : ℂ)) (𝓝[<] b)
          (𝓝 (Complex.arg 1)) :=
        (Complex.continuousAt_arg (by simp)).tendsto.comp hphase'
      have h2 := (h1.const_add (Complex.arg u)).add_atTop ((P.lim_T _ _ hW).comp hγ)
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hc'b] with s hs
      rw [max_eq_left hs.1.le]; rfl
    · have h1 : Tendsto (fun s => dist (P.p₁ (γ s)) 0) (𝓝[<] b) (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp ((P.lim_p _ _ hW).comp hγ)
      have h2 : Tendsto (fun s => dist (P.z₁ (γ s)) (γ b).2.2) (𝓝[<] b) (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp ((P.lim_z _ _ hW).comp hγ)
      have h3 := h1.max h2
      rw [max_self] at h3
      refine h3.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hc'b] with s hs
      have h4 : Circle.exp (Complex.arg u + Complex.arg ((γ (max s c')).2.1 / u : Circle)
          + P.T (γ (max s c'))) = (γ s).2.1 * Circle.exp (P.T (γ s)) := by
        rw [max_eq_left hs.1.le, Circle.exp_add, Circle.exp_add, Circle.exp_arg, Circle.exp_arg,
          mul_div_cancel]
      simp only [L, h4, Prod.dist_eq, dist_self]
      rw [max_eq_right dist_nonneg]

/-- **Oscillation near parabolic infinity.**  Let `A` be an open set of shapes such that every
`z ∈ A` splits to some `z' ∈ A`.  Then for every phase `t`, every shape `z ∈ A` and every `ε`
there is a departure `(q, t, z)` with `0 < q < ε` that comes back for ever, the `n`-th flight
lasting at least `N n`. -/
theorem exists_oscillating {A : Set Z} (hA : IsOpen A) (hAW : A ⊆ P.W)
    (hsplit : ∀ z ∈ A, ∃ z' ∈ A, P.Splits z z') (t : Circle) {z : Z} (hz : z ∈ A) {ε : ℝ}
    (hε : 0 < ε) (N : ℕ → ℝ) : ∃ q, 0 < q ∧ q < ε ∧ ∀ n, P.next^[n] (q, t, z) ∈ P.D ∧
      P.L (P.next^[n] (q, t, z)) ∈ P.V ∧ N n ≤ P.T (P.next^[n] (q, t, z)) := by
  have hcross : ∀ z ∈ A, ∃ z' ∈ A, P.toSoft.Crosses z z' := by
    intro z hz
    obtain ⟨z', hz', θ₀, hV, h0, hlab, hbef, haft⟩ := hsplit z hz
    have hW' : (P.G (0, Circle.exp θ₀, z)).2.2 ∈ P.W := by rw [hlab]; exact hAW hz'
    refine ⟨z', hz', θ₀, ?_, hV, ⟨h0, hW'⟩, ?_, hlab, ?_, ?_⟩
    · exact (continuous_const.prodMk (Circle.exp.continuous.prodMk continuous_const)).continuousAt
    · -- near this point the edge of `D` is `q = 0`
      have h1 : ∀ᶠ x in 𝓝 (P.G (0, Circle.exp θ₀, z)), x.1 < P.δ ∧ x.2.2 ∈ P.W := by
        refine (continuous_fst.continuousAt.eventually (gt_mem_nhds ?_)).and
          ((continuous_snd.comp continuous_snd).continuousAt.eventually
            (P.isOpen_W.mem_nhds ?_))
        · rw [h0]; exact P.δ_pos
        · show (P.G _).2.2 ∈ P.W; rw [hlab]; exact hAW hz'
      filter_upwards [h1] with x hx1 hx2
      have h2 : 0 ≤ x.1 := by
        have h3 : closure P.D ⊆ {x : ℝ × Circle × Z | 0 ≤ x.1} :=
          closure_minimal (fun y hy => hy.1.le) (isClosed_le continuous_const continuous_fst)
        exact h3 hx2.1
      have h4 : ¬ 0 < x.1 := fun h5 => hx2.2 ⟨h5, hx1.1, hx1.2⟩
      exact ⟨le_antisymm (not_lt.mp h4) h2, hx1.2⟩
    · -- before the crossing we are in `D`
      have hcG : ContinuousAt (fun θ : ℝ => P.G (0, Circle.exp θ, z)) θ₀ :=
        (P.cont_G.continuousAt (P.isOpen_V.mem_nhds hV)).comp
          (f := fun θ : ℝ => ((0 : ℝ), Circle.exp θ, z))
          (continuous_const.prodMk (Circle.exp.continuous.prodMk continuous_const)).continuousAt
      have h1 : ∀ᶠ θ in 𝓝 θ₀, (P.G (0, Circle.exp θ, z)).1 < P.δ ∧
          (P.G (0, Circle.exp θ, z)).2.2 ∈ P.W := by
        refine ((continuousAt_fst.comp hcG).eventually (gt_mem_nhds ?_)).and
          (((continuous_snd.comp continuous_snd).continuousAt.comp hcG).eventually
            (P.isOpen_W.mem_nhds ?_))
        · show (P.G _).1 < P.δ; rw [h0]; exact P.δ_pos
        · show (P.G _).2.2 ∈ P.W; rw [hlab]; exact hAW hz'
      exact (hbef.and_eventually (h1.filter_mono nhdsWithin_le_nhds)).mono
        fun θ hθ => ⟨hθ.1, hθ.2.1, hθ.2.2⟩
    · refine haft.mono fun θ hθ hcon => ?_
      have h3 : closure P.D ⊆ {x : ℝ × Circle × Z | 0 ≤ x.1} :=
        closure_minimal (fun y hy => hy.1.le) (isClosed_le continuous_const continuous_fst)
      exact absurd (h3 hcon) (not_le.mpr hθ)
  -- the vertical arc over `(t, z)`
  set ε' := min ε P.δ with hε'
  have hε0 : 0 < ε' := lt_min hε P.δ_pos
  have harc : EdgeArc P.toSoft.D P.toSoft.Γ (fun s => (ε' - s, t, z)) (ε' / 2) ε' := by
    refine ⟨by linarith, by fun_prop, fun s hs => ⟨by simpa using hs.2, ?_, hAW hz⟩,
      ⟨by simp, hAW hz⟩⟩
    have : ε' ≤ P.δ := min_le_right _ _
    show ε' - s < P.δ
    linarith [hs.1]
  obtain ⟨s, hs, hosc⟩ := P.toSoft.exists_oscillating hA hcross harc hz N
  exact ⟨ε' - s, by linarith [hs.2], by linarith [hs.1, min_le_left ε P.δ], hosc⟩

/-- Departures that come back for ever with flights at least as long as prescribed. -/
def LongFlights (N : ℕ → ℝ) : Set (ℝ × Circle × Z) :=
  {x | ∀ n, P.next^[n] x ∈ P.D ∧ P.L (P.next^[n] x) ∈ P.V ∧ N n ≤ P.T (P.next^[n] x)}

/-- **Dimension.**  These departures have at most codimension one in the section: their Hausdorff
dimension is at least that of the space of phases and shapes. -/
theorem le_dimH [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {A : Set Z} (hA : IsOpen A)
    (hne : A.Nonempty) (hAW : A ⊆ P.W) (hsplit : ∀ z ∈ A, ∃ z' ∈ A, P.Splits z z')
    (N : ℕ → ℝ) : (Module.finrank ℝ (ℝ × Z) : ENNReal) ≤ dimH (P.LongFlights N) := by
  -- the projection `(q, t, z) ↦ (Im t, z)` does not increase distances
  have hf : LipschitzWith 1 fun x : ℝ × Circle × Z => ((x.2.1 : ℂ).im, x.2.2) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    refine max_le ?_ ((le_max_right _ _).trans (le_max_right _ _))
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans_eq (dist_eq_norm _ _).symm
  have h1 : Ioo (-1 : ℝ) 1 ×ˢ A ⊆
      (fun x : ℝ × Circle × Z => ((x.2.1 : ℂ).im, x.2.2)) '' P.LongFlights N := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    obtain ⟨q, -, -, hq⟩ :=
      P.exists_oscillating hA hAW hsplit (Circle.exp (Real.arcsin y)) hz one_pos N
    refine ⟨(q, Circle.exp (Real.arcsin y), z), hq, Prod.ext ?_ rfl⟩
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_arcsin hy.1.le hy.2.le
  have h2 : dimH (Ioo (-1 : ℝ) 1 ×ˢ A : Set (ℝ × Z)) = Module.finrank ℝ (ℝ × Z) := by
    refine Real.dimH_of_nonempty_interior ?_
    rw [(isOpen_Ioo.prod hA).interior_eq]
    obtain ⟨z, hz⟩ := hne
    exact ⟨(0, z), by norm_num, hz⟩
  rw [← h2]
  exact (dimH_mono h1).trans (hf.dimH_image_le _)

end ParabolicInfinity

end ThreeBody

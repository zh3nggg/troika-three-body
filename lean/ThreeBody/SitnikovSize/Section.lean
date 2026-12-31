import ThreeBody.SitnikovConstraintPlane
import ThreeBody.SitnikovMeasureStep
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
A launch is parametrised by the date of transverse crossing and the positive velocity.
Evaluation on any common physical date is locally bi-Lipschitz. Distinct visits by
a single solution may nevertheless have the same image.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory ThreeBody.Sitnikov ThreeBody.Sitnikov.System
open scoped ENNReal NNReal
namespace ThreeBody.SitnikovSize

variable {S : System} {p q : Start} {a s d : ℝ}

/-- Displacement from the tangent line around a crossing. -/
lemma section_tangent (S : System) (q : Start) (s : ℝ) :
    |S.Z q s - s*q.1.2| ≤ (1 / S.m * |s|) * |s| := by
  have hd : ∀ t ∈ uIcc 0 s, HasDerivWithinAt (fun x => S.Z q x - x*q.1.2)
      (S.W q t - q.1.2) (uIcc 0 s) t := by
    intro t _
    simpa [Pi.sub_def] using (((S.motion q).dz t).sub ((hasDerivAt_id' t).mul_const q.1.2)).hasDerivWithinAt
      (s := uIcc 0 s)
  have hb : ∀ t ∈ uIcc 0 s, ‖S.W q t - q.1.2‖ ≤ 1 / S.m * |s| := by
    intro t ht
    have hu : |t| ≤ |s| := by simpa using abs_sub_left_of_mem_uIcc ht
    have hw := (S.motion q).abs_speed_sub_le t
    rw [W_zero] at hw
    rw [Real.norm_eq_abs]
    exact hw.trans (mul_le_mul_of_nonneg_left hu (by have := S.m_pos; positivity))
  have hi := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs, Z_zero] using hi

/-- Uniform transversality for a sufficiently short interval around a positive launch. -/
lemma section_transverse (hq : 2*a ≤ q.1.2) (hs : 1 / S.m * |s| ≤ a) :
    a * |s| ≤ |S.Z q s| := by
  have ht := abs_sub_le 0 (S.Z q s) (s*q.1.2)
  rw [zero_sub, abs_neg, zero_sub, abs_neg, abs_mul, abs_of_pos q.2] at ht
  linarith only [ht, section_tangent S q s, mul_le_mul_of_nonneg_right hs (abs_nonneg s),
    mul_le_mul_of_nonneg_left hq (abs_nonneg s)]

/-- A common physical date, expressed in the two different elapsed-time coordinates. -/
lemma section_state (S : System) (d t : ℝ) (p : Start) :
    S.state d (S.stateAt d p) (t-d) =
      (S.Z p (t-p.1.1), S.W p (t-p.1.1)) := by
  have hh := S.state_add p.1.1 (0, p.1.2) (d-p.1.1) (t-d)
  rw [add_sub_cancel, show d-p.1.1+(t-d) = t-p.1.1 by ring] at hh
  exact hh.symm

lemma section_est (S : System) (d : ℝ) (p q : Start) :
    max |S.Z q (p.1.1-q.1.1)| |p.1.2 - S.W q (p.1.1-q.1.1)| ≤
      dist (S.stateAt d p) (S.stateAt d q) * exp (S.rate * |p.1.1-d|) := by
  have hh := S.dist_state_le d (S.stateAt d p) (S.stateAt d q) (p.1.1-d)
  rwa [section_state, section_state, sub_self, W_zero, Z_zero, Prod.dist_eq, Real.dist_eq,
    Real.dist_eq, zero_sub, abs_neg] at hh

/-- Recover both launch coordinates by applying the flow to the first crossing date. -/
lemma section_inverse (ha : 0 < a) (hq : 2*a ≤ q.1.2)
    (ht : 1 / S.m * |p.1.1-q.1.1| ≤ a)
    {r : ℝ} (hd : |p.1.1-d| ≤ r) :
    dist p q ≤ (max (1/a) (1 + 1 / S.m * (1/a)) * exp (S.rate*r)) *
      dist (S.stateAt d p) (S.stateAt d q) := by
  let D := exp (S.rate*r) * dist (S.stateAt d p) (S.stateAt d q)
  have hD : 0 ≤ D := by unfold D; positivity
  have hh := (section_est S d p q).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd S.rate_pos.le))
      dist_nonneg)
  rw [mul_comm] at hh
  have hx : |p.1.1-q.1.1| ≤ 1/a*D := by
    rw [one_div, le_inv_mul_iff₀ ha]
    exact (section_transverse hq ht).trans ((le_max_left _ _).trans hh)
  have hv : |p.1.2 - q.1.2| ≤ (1 + 1 / S.m * (1/a))*D := by
    have h1 := (S.motion q).abs_speed_sub_le (p.1.1-q.1.1)
    rw [W_zero] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hx (by have := S.m_pos; positivity))
    have h3 : |p.1.2 - S.W q (p.1.1-q.1.1)| ≤ D := (le_max_right _ _).trans hh
    linarith only [h2, h3, abs_sub_le p.1.2 (S.W q (p.1.1-q.1.1)) q.1.2]
  rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, mul_assoc]
  exact max_le (hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD))
    (hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hD))

/-- A relative neighborhood of a transverse crossing on which both comparisons
can be used, with constants chosen at the center of the neighborhood. -/
lemma section_neighborhood (S : System) (d : ℝ) (x : Start) :
    ∃ a : ℝ, 0 < a ∧ ∃ U ∈ 𝓝 x, ∀ p ∈ U, ∀ q ∈ U,
      2*a ≤ q.1.2 ∧ q.1.2 ≤ x.1.2+1 ∧ 1 / S.m * |p.1.1-q.1.1| ≤ a ∧
        |p.1.1-d| ≤ |x.1.1-d|+1 := by
  let a := x.1.2/3
  have ha : 0 < a := div_pos x.2 (by norm_num)
  let ε := min 1 (min a (a*S.m/2))
  have hm := S.m_pos
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := min_le_left _ _
  have he2 : ε ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : ε ≤ a*S.m/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a, ha, Metric.ball x ε, Metric.ball_mem_nhds x he, ?_⟩
  intro p hp q hq
  rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hp hq
  have hqv := abs_lt.mp hq.2
  have hxt : x.1.2 = 3*a := by unfold a; ring
  refine ⟨by linarith only [hqv.1,he2,hxt], by linarith only [hqv.2,he1], ?_, ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hm]
    have ht := abs_sub_le p.1.1 x.1.1 q.1.1
    rw [abs_sub_comm x.1.1 q.1.1] at ht
    linarith only [ht,hp.1,hq.1,he3]
  · linarith only [abs_sub_le p.1.1 x.1.1 d, hp.1,he1]

theorem stateAt_local_lower (S : System) (d : ℝ) (x : Start) :
    ∃ C : ℝ≥0, ∃ U ∈ 𝓝 x, ∀ p ∈ U, ∀ q ∈ U,
      dist p q ≤ (C : ℝ) * dist (S.stateAt d p) (S.stateAt d q) := by
  obtain ⟨a,ha,U,hU,h⟩ := section_neighborhood S d x
  have := S.m_pos
  refine ⟨⟨max (1/a) (1 + 1 / S.m * (1/a)) * exp (S.rate*(|x.1.1-d|+1)), by positivity⟩,
    U,hU,?_⟩
  intro p hp q hq
  obtain ⟨hv,_,ht,hd⟩ := h p hp q hq
  exact section_inverse ha hv ht hd

/-- A locally lower Lipschitz map can have multiple preimages. Second countability
is enough to pass from the injective pieces to an arbitrary set. -/
theorem dimH_le_image_of_local_lower {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [SecondCountableTopology X] {f : X → Y}
    (h : ∀ x, ∃ C : ℝ≥0, ∃ U ∈ 𝓝 x, ∀ p ∈ U, ∀ q ∈ U,
      dist p q ≤ (C : ℝ) * dist (f p) (f q)) (E : Set X) :
    dimH E ≤ dimH (f '' E) := by
  choose C U hU hC using h
  obtain ⟨u,_,hu,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := E) (f := U) (fun x _ => mem_nhdsWithin_of_mem_nhds (hU x))
  have hc : E = ⋃ x ∈ u, E ∩ U x := by
    rw [← inter_iUnion₂]
    exact (inter_eq_self_of_subset_left hcov).symm
  apply le_trans (dimH_mono hc.subset)
  rw [dimH_bUnion hu]
  refine iSup₂_le fun x _ => ?_
  let t := E ∩ U x
  have hl : AntilipschitzWith (C x) (fun p : t => f p.val) :=
    AntilipschitzWith.of_le_mul_dist fun p q => hC x p.1 p.2.2 q.1 q.2.2
  have he : Subtype.val '' (univ : Set t) = t := by simp
  calc
    _ = dimH (univ : Set t) := by rw [← (isometry_subtypeVal (s := t)).dimH_image (univ : Set t), he]
    _ ≤ _ := hl.le_dimH_image _
    _ ≤ _ := dimH_mono (by
      rintro _ ⟨p,_,rfl⟩
      exact ⟨p.1,p.2.1,rfl⟩)

theorem dimH_stateAt (S : System) (d : ℝ) (E : Set Start) :
    dimH E ≤ dimH (S.stateAt d '' E) :=
  dimH_le_image_of_local_lower (stateAt_local_lower S d) E

/-- The direct estimate uses only bounded crossing velocities on the chosen chart. -/
theorem stateAt_local_upper (S : System) (d : ℝ) (x : Start) :
    ∃ C : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith C (S.stateAt d) U := by
  obtain ⟨a,ha,U,hU,h⟩ := section_neighborhood S d x
  let L := max (x.1.2 + 1 + a) (1 + 1 / S.m)
  have hm := S.m_pos
  have hx := x.2
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨⟨L * exp (S.rate*(|x.1.1-d|+1)), by positivity⟩, U,hU,
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  obtain ⟨_,hv,ht,hd⟩ := h p hp q hq
  let s := p.1.1-q.1.1
  have hs : |s| ≤ dist p q := by
    rw [Subtype.dist_eq,Prod.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  have hw : |p.1.2-q.1.2| ≤ dist p q := by
    rw [Subtype.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact le_max_right _ _
  have h1 := (S.motion q).abs_height_sub_le s
  rw [Z_zero, sub_zero, W_zero, abs_of_pos q.2] at h1
  have h2 := (S.motion q).abs_speed_sub_le s
  rw [W_zero,abs_sub_comm] at h2
  have h3 : dist ((0, p.1.2) : ℝ × ℝ) (S.Z q s, S.W q s) ≤ L * dist p q := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg]
    refine max_le (h1.trans (mul_le_mul ?_ hs (abs_nonneg _) hL)) ?_
    · exact le_trans (by linarith only [hv,ht] : q.1.2 + 1 / S.m * |s| ≤ x.1.2 + 1 + a)
        (le_max_left _ _)
    · apply le_trans _ (mul_le_mul_of_nonneg_right (show 1 + 1 / S.m ≤ L from le_max_right _ _)
        dist_nonneg)
      linarith only [abs_sub_le p.1.2 q.1.2 (S.W q s),h2,hw,
        mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / S.m)]
  have he : S.state p.1.1 (S.Z q s, S.W q s) (d-p.1.1) = S.stateAt d q := by
    have hh := S.state_add q.1.1 (0, q.1.2) (p.1.1-q.1.1) (d-p.1.1)
    rw [add_sub_cancel, show p.1.1-q.1.1+(d-p.1.1) = d-q.1.1 by ring] at hh
    exact hh.symm
  have h4 := S.dist_state_le p.1.1 (0, p.1.2) (S.Z q s,S.W q s) (d-p.1.1)
  rw [he, abs_sub_comm d] at h4
  apply h4.trans
  change _ ≤ L*exp (S.rate*(|x.1.1-d|+1)) * dist p q
  rw [mul_right_comm L]
  exact mul_le_mul h3 (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd S.rate_pos.le))
    (exp_pos _).le (mul_nonneg hL dist_nonneg)

/-- No regularity assumption on E and no injectivity assumption on its full orbit. -/
theorem dimH_stateAt_eq (S : System) (d : ℝ) (E : Set Start) :
    dimH (S.stateAt d '' E) = dimH E := by
  refine le_antisymm (dimH_image_le_of_locally_lipschitzOn ?_) (dimH_stateAt S d E)
  intro x _
  obtain ⟨C,U,hU,h⟩ := stateAt_local_upper S d x
  exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,h⟩

lemma start_val_isometry : Isometry (Subtype.val : Start → ℝ × ℝ) := fun _ _ => rfl

/-- A launch regarded as an actual point of the Euclidean coordinate plane. -/
theorem dimH_section_coordinates (S : System) (d : ℝ) (E : Set Start) :
    dimH (S.stateAt d '' E) = dimH (Subtype.val '' E) := by
  rw [dimH_stateAt_eq, start_val_isometry.dimH_image]

open scoped Pointwise

/-- Adding the opposite sign gives exactly the same Hausdorff dimension. -/
theorem dimH_trace (S : System) (d : ℝ) (E : Set Start) :
    dimH (S.trace d E) = dimH E := by
  have hn : Isometry (fun x : ℝ × ℝ => -x) := isometry_iff_dist_eq.mpr dist_neg_neg
  have him (F : Set (ℝ × ℝ)) : (fun x => -x) '' F = -F := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change - -y ∈ F
      simpa only [neg_neg]
    · intro hx
      exact ⟨-x,hx,neg_neg x⟩
  rw [trace,dimH_union,← him,hn.dimH_image,max_self,dimH_stateAt_eq]

theorem dimH_oscillatory_plane (S : System) (d : ℝ) :
    dimH (ThreeBody.Sitnikov.Oscillatory S.c d) = dimH S.oscillatory := by
  have he : ThreeBody.Sitnikov.Oscillatory S.c d = S.trace d S.oscillatory := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp⟩ := exists_start_of_Oscillatory hx
      exact trace_mono (singleton_subset_iff.mpr ((mem_Oscillatory_of_trace hp).mp hx)) hp
    · intro hx
      obtain ⟨p,hp,hx'⟩ := exists_of_trace hx
      exact (mem_Oscillatory_of_trace hx').mpr hp
  rw [he,dimH_trace]

end ThreeBody.SitnikovSize

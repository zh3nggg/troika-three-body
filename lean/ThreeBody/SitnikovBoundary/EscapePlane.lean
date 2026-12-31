import ThreeBody.SitnikovBoundary.Exits
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The boundary in the full plane of states at a fixed date

Every nonzero state has a transverse crossing somewhere on its complete
orbit. Signed launch charts are therefore open and cover the punctured
plane. Antipodal symmetry and connectedness of circles handle the missing
state without assuming that the origin has a stable neighbourhood.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

open scoped Pointwise

variable {d : ℝ} {x : ℝ × ℝ}

def planeUp (S : System) (d : ℝ) : Set (ℝ × ℝ) :=
  {x | Tendsto (fun t => (S.state d x t).1) atTop atTop}

def planeDown (S : System) (d : ℝ) : Set (ℝ × ℝ) :=
  {x | Tendsto (fun t => (S.state d x t).1) atTop atBot}

def planeZeroSpeed (S : System) (d : ℝ) : Set (ℝ × ℝ) :=
  {x | Tendsto (fun t => (S.state d x t).2) atTop (𝓝 0)}

/-- A positive global height would be strictly concave, and thus would
have a nonhorizontal supporting line which crosses zero. -/
lemma not_always_positive {z v : ℝ → ℝ} (h : Motion S.c d z v) :
    ¬ ∀ t, 0 < z t := by
  intro hz
  have ha : StrictAnti v := strictAnti_of_hasDerivAt_neg h.dv fun t => by
    have := S.pos (d+t)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hz t)) (by positivity)
  have tangent (t u : ℝ) : z t ≤ z u + v u * (t - u) := by
    rcases le_total t u with htu | htu
    · have h' := mono_of_deriv (f := fun s => z s - v u * s) (f' := fun s => v s - v u * 1)
        htu ((h.continuous_z.sub (by fun_prop)).continuousOn)
        (fun s _ => (h.dz s).sub ((hasDerivAt_id s).const_mul (v u))) fun s hs => by
          simpa using sub_nonneg.mpr (ha hs.2).le
      linarith
    · have h' := mono_of_deriv (f := fun s => v u * s - z s) (f' := fun s => v u * 1 - v s)
        htu ((by fun_prop : Continuous fun s : ℝ => v u * s).sub h.continuous_z).continuousOn
        (fun s _ => ((hasDerivAt_id s).const_mul (v u)).sub (h.dz s)) fun s hs => by
          simpa using sub_nonneg.mpr (ha hs.1).le
      linarith
  obtain ⟨u, hu⟩ : ∃ u, v u ≠ 0 := by
    by_contra! hh
    exact (ha (show (0 : ℝ) < 1 from zero_lt_one)).ne ((hh 1).trans (hh 0).symm)
  have hline : z u + v u * (u - z u / v u - u) = 0 := by field_simp; ring
  exact (hz _).not_ge ((tangent (u - z u / v u) u).trans hline.le)

lemma state_zero_orbit (S : System) (d t : ℝ) : S.state d 0 t = 0 := by
  have h := motion_unique (S.motion_state d 0) (S.motion_const_zero d)
    (r := 0) (by simp) (by simp) t
  exact Prod.ext h.1 h.2

lemma exists_crossing_of_state (S : System) (d : ℝ) (x : ℝ × ℝ) :
    ∃ t, (S.state d x t).1 = 0 := by
  obtain ⟨t, ht⟩ := not_forall.mp (not_always_positive (S.motion_state d x))
  obtain ⟨u, hu⟩ := not_forall.mp (not_always_positive (S.motion_state d (-x)))
  rw [S.state_neg_state, Prod.fst_neg, not_lt, neg_nonpos] at hu
  obtain ⟨s, _, hs⟩ := isPreconnected_univ.intermediate_value
    (mem_univ t) (mem_univ u) (S.motion_state d x).continuous_z.continuousOn ⟨not_lt.mp ht, hu⟩
  exact ⟨s, hs⟩

/-- Two launch charts cover every nonzero state, even states on bounded
non-oscillatory orbits. -/
theorem exists_signed_launch (S : System) (d : ℝ) (hx : x ≠ 0) :
    ∃ p : Start, S.stateAt d p = x ∨ -S.stateAt d p = x := by
  obtain ⟨s, hs⟩ := exists_crossing_of_state S d x
  have hv : (S.state d x s).2 ≠ 0 := fun h =>
    hx (by
      have hzero : S.state d x s = 0 := Prod.ext hs h
      rw [← S.state_neg d x s, hzero, state_zero_orbit])
  have lift (y : ℝ × ℝ) (hz : (S.state d y s).1 = 0) (hv : 0 < (S.state d y s).2) :
      ∃ p, S.stateAt d p = y := by
    refine ⟨⟨(d+s, (S.state d y s).2), hv⟩, ?_⟩
    change S.state (d+s) (0, (S.state d y s).2) (d - (d+s)) = y
    rw [show ((0 : ℝ), (S.state d y s).2) = S.state d y s from Prod.ext hz.symm rfl,
      show d - (d+s) = -s by ring, S.state_neg]
  rcases hv.lt_or_gt with hneg | hpos
  · obtain ⟨p, hp⟩ := lift (-x) (by rw [S.state_neg_state]; simp [hs])
      (by rw [S.state_neg_state]; exact neg_pos.mpr hneg)
    exact ⟨p, Or.inr (by rw [hp, neg_neg])⟩
  · obtain ⟨p, hp⟩ := lift x hs hpos
    exact ⟨p, Or.inl hp⟩

theorem exists_trace_of_ne_zero (S : System) (d : ℝ) (hx : x ≠ 0) :
    ∃ p : Start, x ∈ S.trace d {p} := by
  obtain ⟨p, hp | hp⟩ := exists_signed_launch S d hx
  · exact ⟨p, Or.inl ⟨p, rfl, hp⟩⟩
  · exact ⟨p, Or.inr ⟨p, rfl, by rw [← hp, neg_neg]⟩⟩

lemma state_of_launch (S : System) (d : ℝ) (p : Start) (t : ℝ) :
    S.state d (S.stateAt d p) t = (S.Z p (d - p.1.1 + t), S.W p (d - p.1.1 + t)) := by
  rw [← S.state_start, S.state_add, add_sub_cancel]
  rfl

lemma stateAt_open (S : System) (d : ℝ) : IsOpenMap (S.stateAt d) :=
  fun _ h => isOpen_image_stateAt d h

lemma negative_open (S : System) (d : ℝ) : IsOpenMap (fun p => -S.stateAt d p) :=
  (Homeomorph.neg (ℝ × ℝ)).isOpenMap.comp (stateAt_open S d)

lemma preimage_oscillatory (S : System) (d : ℝ) :
    (S.stateAt d) ⁻¹' Oscillatory S.c d = S.oscillatory := by
  ext p
  exact mem_Oscillatory_of_trace (Or.inl ⟨p, rfl, rfl⟩)

lemma preimage_negative_oscillatory (S : System) (d : ℝ) :
    (fun p => -S.stateAt d p) ⁻¹' Oscillatory S.c d = S.oscillatory := by
  ext p
  exact mem_Oscillatory_of_trace (Or.inr ⟨p, rfl, (neg_neg _).symm⟩)

lemma signed_frontier_off_origin {B : Set (ℝ × ℝ)}
    (h₁ : frontier ((S.stateAt d) ⁻¹' B) = closure S.oscillatory)
    (h₂ : frontier ((fun p => -S.stateAt d p) ⁻¹' B) = closure S.oscillatory)
    (hx : x ≠ 0) : x ∈ frontier B ↔ x ∈ closure (Oscillatory S.c d) := by
  obtain ⟨p, rfl | rfl⟩ := exists_signed_launch S d hx
  · change p ∈ (S.stateAt d) ⁻¹' frontier B ↔ p ∈ (S.stateAt d) ⁻¹' closure (Oscillatory S.c d)
    rw [(stateAt_open S d).preimage_frontier_eq_frontier_preimage (S.continuous_stateAt d),
      h₁, (stateAt_open S d).preimage_closure_eq_closure_preimage (S.continuous_stateAt d),
      preimage_oscillatory]
  · change p ∈ (fun p => -S.stateAt d p) ⁻¹' frontier B ↔
      p ∈ (fun p => -S.stateAt d p) ⁻¹' closure (Oscillatory S.c d)
    rw [(negative_open S d).preimage_frontier_eq_frontier_preimage (S.continuous_stateAt d).neg,
      h₂, (negative_open S d).preimage_closure_eq_closure_preimage (S.continuous_stateAt d).neg,
      preimage_negative_oscillatory]

/-- An antipodally disjoint set cannot have the origin as an isolated
point of its frontier. -/
lemma frontier_at_origin {B : Set (ℝ × ℝ)} (h : ∀ x ∈ B, -x ∉ B)
    (h0 : (0 : ℝ × ℝ) ∈ frontier B) :
    (0 : ℝ × ℝ) ∈ closure {x | x ∈ frontier B ∧ x ≠ 0} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx, hx'⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure h0) ε hε
  have hn : x ≠ 0 := fun e => h x hx (by simpa [e] using hx)
  have hr : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_prod]
    norm_num
  let K := Metric.sphere (0 : ℝ × ℝ) ‖x‖
  have hk : IsPreconnected K := (isConnected_sphere hr 0 (norm_nonneg x)).isPreconnected
  have hxk : x ∈ K := Metric.mem_sphere.mpr (dist_zero_right x)
  have hnxk : -x ∈ K := Metric.mem_sphere.mpr (by rw [dist_zero_right, norm_neg])
  obtain ⟨y, hy, hf⟩ : (K ∩ frontier B).Nonempty := by
    by_contra hc
    have hint {y} (hyk : y ∈ K) (hyb : y ∈ closure B) : y ∈ interior B := by
      by_contra hi
      exact hc ⟨y, hyk, hyb, hi⟩
    have hs := hk.subset_of_closure_inter_subset isOpen_interior
      ⟨x, hxk, hint hxk (subset_closure hx)⟩
      (fun _ hy => hint hy.2 (closure_mono interior_subset hy.1))
    exact h x hx (interior_subset (hs hnxk))
  have he := Metric.mem_sphere.mp hy
  rw [dist_zero_right] at he
  refine ⟨y, ⟨hf, ?_⟩, ?_⟩
  · exact norm_pos_iff.mp (he.symm ▸ norm_pos_iff.mpr hn)
  · rwa [dist_comm, dist_zero_right, he, ← dist_zero_right, dist_comm]

lemma signed_frontier {B : Set (ℝ × ℝ)}
    (h₁ : frontier ((S.stateAt d) ⁻¹' B) = closure S.oscillatory)
    (h₂ : frontier ((fun p => -S.stateAt d p) ⁻¹' B) = closure S.oscillatory)
    (h : ∀ x ∈ B, -x ∉ B) : frontier B = closure (Oscillatory S.c d) := by
  refine subset_antisymm ?_ (closure_minimal ?_ isClosed_frontier)
  · intro x hx
    by_cases hn : x = 0
    · subst x
      exact closure_minimal (s := {x | x ∈ frontier B ∧ x ≠ 0})
        (fun _ hy => (signed_frontier_off_origin h₁ h₂ hy.2).mp hy.1)
        isClosed_closure (frontier_at_origin h hx)
    · exact (signed_frontier_off_origin h₁ h₂ hn).mp hx
  · intro x hx
    have hn : x ≠ 0 := by
      rintro rfl
      obtain ⟨t, _, ht⟩ := (mem_Oscillatory_iff.mp hx).1 0 0
      simp [state_zero_orbit] at ht
    exact (signed_frontier_off_origin h₁ h₂ hn).mpr (subset_closure hx)

lemma date_shift {α : Type*} (f : ℝ → α) (a : ℝ) (l : Filter α) :
    Tendsto (fun t => f (a + t)) atTop l ↔ Tendsto f atTop l := by
  constructor
  · intro h
    exact (h.comp (tendsto_atTop_add_const_left _ (-a) tendsto_id)).congr
      fun t => by simp
  · intro h
    exact h.comp (tendsto_atTop_add_const_left _ a tendsto_id)

lemma preimage_up (S : System) (d : ℝ) : S.stateAt d ⁻¹' planeUp S d = up S := by
  ext p
  simp only [Set.mem_preimage, planeUp, up, Set.mem_ofPred_eq, state_of_launch]
  exact date_shift _ _ _

lemma preimage_down (S : System) (d : ℝ) : S.stateAt d ⁻¹' planeDown S d = down S := by
  ext p
  simp only [Set.mem_preimage, planeDown, down, Set.mem_ofPred_eq, state_of_launch]
  exact date_shift _ _ _

lemma preimage_zeroSpeed (S : System) (d : ℝ) :
    S.stateAt d ⁻¹' planeZeroSpeed S d = zeroSpeed S := by
  ext p
  simp only [Set.mem_preimage, planeZeroSpeed, zeroSpeed, Set.mem_ofPred_eq, state_of_launch]
  exact date_shift _ _ _

lemma neg_up : -x ∈ planeUp S d ↔ x ∈ planeDown S d := by
  simp only [planeUp, planeDown, Set.mem_ofPred_eq, state_neg_state, Prod.fst_neg,
    tendsto_neg_atTop_iff]

lemma neg_down : -x ∈ planeDown S d ↔ x ∈ planeUp S d := by
  simpa only [neg_neg] using (neg_up (S := S) (d := d) (x := -x)).symm

lemma neg_zeroSpeed : -x ∈ planeZeroSpeed S d ↔ x ∈ planeZeroSpeed S d := by
  simp only [planeZeroSpeed, Set.mem_ofPred_eq, state_neg_state, Prod.snd_neg]
  constructor <;> intro h <;> simpa using h.neg

lemma preimage_neg_up (S : System) (d : ℝ) :
    (fun p => -S.stateAt d p) ⁻¹' planeUp S d = down S := by
  ext p
  rw [← preimage_down S d]
  exact neg_up

lemma preimage_neg_down (S : System) (d : ℝ) :
    (fun p => -S.stateAt d p) ⁻¹' planeDown S d = up S := by
  ext p
  rw [← preimage_up S d]
  exact neg_down

lemma preimage_neg_zeroSpeed (S : System) (d : ℝ) :
    (fun p => -S.stateAt d p) ⁻¹' planeZeroSpeed S d = zeroSpeed S := by
  ext p
  rw [← preimage_zeroSpeed S d]
  exact neg_zeroSpeed

theorem plane_disjoint (S : System) (d : ℝ) : Disjoint (planeUp S d) (planeDown S d) := by
  refine Set.disjoint_left.mpr fun x hp hm => ?_
  change Tendsto (fun t => (S.state d x t).1) atTop atTop at hp
  change Tendsto (fun t => (S.state d x t).1) atTop atBot at hm
  obtain ⟨_, h1, h2⟩ :=
    ((hp.eventually (eventually_gt_atTop 0)).and (hm.eventually (eventually_lt_atBot 0))).exists
  exact h1.not_gt h2

theorem plane_escaping_eq (S : System) (d : ℝ) :
    Escaping S.c d = planeUp S d ∪ planeDown S d := by
  ext x
  rw [mem_Escaping_iff]
  constructor
  · intro he
    obtain ⟨T, ht⟩ := eventually_atTop.mp (he.eventually (eventually_gt_atTop 0))
    let z := fun t => (S.state d x t).1
    have hc : Continuous z := (S.motion_state d x).continuous_z
    have hn (t : ℝ) (h : T ≤ t) : z t ≠ 0 := abs_pos.mp (ht t h)
    rcases (hn T le_rfl).lt_or_gt with h | h
    · right
      refine (tendsto_neg_atTop_atBot.comp he).congr' ?_
      filter_upwards [eventually_ge_atTop T] with t hT
      have hneg : z t < 0 := by
        by_contra! h'
        obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hT hc.continuousOn ⟨h.le, h'⟩
        exact hn s hs.1 hs'
      exact (congrArg Neg.neg (abs_of_neg hneg)).trans (neg_neg _)
    · left
      refine he.congr' ?_
      filter_upwards [eventually_ge_atTop T] with t hT
      have hpos : 0 < z t := by
        by_contra! h'
        obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hT hc.continuousOn ⟨h', h.le⟩
        exact hn s hs.1 hs'
      exact abs_of_pos hpos
  · rintro (hu | hd)
    · exact tendsto_abs_atTop_atTop.comp hu
    · have ht : Tendsto (fun t => -(S.state d x t).1) atTop atTop :=
        tendsto_neg_atBot_atTop.comp hd
      exact (tendsto_abs_atTop_atTop.comp ht).congr fun t => abs_neg _

variable (g : S.Gates) (H : S.Symmetric)

include g H in
/-- Fixed-date signed boundaries, with and without zero-speed escapes. -/
theorem plane_signed_frontiers (d : ℝ) :
    frontier (planeUp S d) = closure (Oscillatory S.c d) ∧
    frontier (planeDown S d) = closure (Oscillatory S.c d) ∧
    frontier (planeUp S d \ planeZeroSpeed S d) = closure (Oscillatory S.c d) ∧
    frontier (planeDown S d \ planeZeroSpeed S d) = closure (Oscillatory S.c d) := by
  obtain ⟨h₁, h₂, h₃, h₄, _, _⟩ := signed_frontiers g H
  have hd := Set.disjoint_left.mp (plane_disjoint S d)
  refine ⟨signed_frontier ?_ ?_ (fun _ hx hn => hd hx (neg_up.mp hn)),
    signed_frontier ?_ ?_ (fun _ hx hn => hd (neg_down.mp hn) hx),
    signed_frontier ?_ ?_ (fun _ hx hn => hd hx.1 (neg_up.mp hn.1)),
    signed_frontier ?_ ?_ (fun _ hx hn => hd (neg_down.mp hn.1) hx.1)⟩
  · rwa [preimage_up]
  · rwa [preimage_neg_up]
  · rwa [preimage_down]
  · rwa [preimage_neg_down]
  · rwa [preimage_sdiff, preimage_up, preimage_zeroSpeed]
  · rwa [preimage_sdiff, preimage_neg_up, preimage_neg_zeroSpeed]
  · rwa [preimage_sdiff, preimage_down, preimage_zeroSpeed]
  · rwa [preimage_sdiff, preimage_neg_down, preimage_neg_zeroSpeed]

include g H in
theorem plane_frontier (d : ℝ) :
    frontier (Escaping S.c d) = closure (Oscillatory S.c d) := by
  refine subset_antisymm ?_ (closure_minimal ?_ isClosed_frontier)
  · rw [plane_escaping_eq S d]
    obtain ⟨h₁, h₂, _, _⟩ := plane_signed_frontiers g H d
    refine (frontier_union_subset _ _).trans ?_
    rw [h₁, h₂]
    exact union_subset inter_subset_left inter_subset_right
  · intro x hx
    refine ⟨(g.constraint_plane H d).2.1 hx, ?_⟩
    intro hi
    have he := mem_Escaping_iff.mp (interior_subset hi)
    obtain ⟨T, ht⟩ := eventually_atTop.mp (he.eventually (eventually_gt_atTop 0))
    obtain ⟨t, h, h'⟩ := (mem_Oscillatory_iff.mp hx).2 T
    exact abs_pos.mp (ht t h) h'

end ThreeBody.Sitnikov.EscapeStrata

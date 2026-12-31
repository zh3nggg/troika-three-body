import ThreeBody.SitnikovBoundary.Boundary

/-!
# Signed exits and terminal speeds

The return map reflects each successive launch. Recover the sign in the actual
unreflected equation before identifying the two exit boundaries.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

/-- Upper and lower exits in the physical, unreflected coordinate. -/
def up (S : System) : Set Start := {p | Tendsto (S.Z p) atTop atTop}
def down (S : System) : Set Start := {p | Tendsto (S.Z p) atTop atBot}

/-- The terminal velocity vanishes. -/
def zeroSpeed (S : System) : Set Start := {p | Tendsto (S.W p) atTop (𝓝 0)}

lemma mem_up_of_even (hp : p ∈ escapeAt S n) (he : Even n) : p ∈ up S := by
  have ht : Tendsto (fun t => S.Z (S.land^[n] p) (t - ((S.land^[n] p).1.1 - p.1.1)))
      atTop atTop :=
    (tendsto_height_of_not_returns hp.2).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine ht.congr fun t => ?_
  have h := Z_after_iterate hp.1 (t - ((S.land^[n] p).1.1 - p.1.1))
  rwa [add_sub_cancel, he.neg_one_pow, one_mul, eq_comm] at h

lemma mem_down_of_odd (hp : p ∈ escapeAt S n) (he : Odd n) : p ∈ down S := by
  have ht : Tendsto (fun t => -S.Z (S.land^[n] p) (t - ((S.land^[n] p).1.1 - p.1.1)))
      atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      ((tendsto_height_of_not_returns hp.2).comp (tendsto_atTop_add_const_right _ _ tendsto_id))
  refine ht.congr fun t => ?_
  have h := Z_after_iterate hp.1 (t - ((S.land^[n] p).1.1 - p.1.1))
  rwa [add_sub_cancel, he.neg_one_pow, neg_one_mul, eq_comm] at h

lemma disjoint_up_down (S : System) : Disjoint (up S) (down S) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  change Tendsto (S.Z p) atTop atTop at hp
  change Tendsto (S.Z p) atTop atBot at hq
  obtain ⟨_, h1, h2⟩ :=
    ((hp.eventually (eventually_gt_atTop 0)).and (hq.eventually (eventually_lt_atBot 0))).exists
  exact h1.not_gt h2

theorem up_eq (S : System) : up S = selectCounts {n | Even n} (escapeAt S) := by
  refine subset_antisymm ?_ fun _ ⟨_, he, h⟩ => mem_up_of_even h he
  intro p hp
  have he : p ∈ S.escaping := mem_escaping_iff.mpr (tendsto_abs_atTop_atTop.comp hp)
  obtain ⟨k, hk⟩ := escaping_iff.mp he
  rcases Nat.even_or_odd k with h | h
  · exact ⟨k, h, hk⟩
  · exact (Set.disjoint_left.mp (disjoint_up_down S) hp (mem_down_of_odd hk h)).elim

theorem down_eq (S : System) : down S = selectCounts {n | Odd n} (escapeAt S) := by
  refine subset_antisymm ?_ fun _ ⟨_, he, h⟩ => mem_down_of_odd h he
  intro p hp
  have he : p ∈ S.escaping := by
    refine mem_escaping_iff.mpr ?_
    have ht : Tendsto (fun t => -S.Z p t) atTop atTop := tendsto_neg_atBot_atTop.comp hp
    exact (tendsto_abs_atTop_atTop.comp ht).congr fun t => abs_neg _
  obtain ⟨k, hk⟩ := escaping_iff.mp he
  rcases Nat.even_or_odd k with h | h
  · exact (Set.disjoint_left.mp (disjoint_up_down S) (mem_up_of_even hk h) hp).elim
  · exact ⟨k, h, hk⟩

lemma abs_W_after (hp : p ∈ through S n) (t : ℝ) :
    |S.W p t| = |S.W (S.land^[n] p) (t - ((S.land^[n] p).1.1 - p.1.1))| := by
  have h := congrArg Prod.snd
    (state_iterate hp (t - ((S.land^[n] p).1.1 - p.1.1)))
  simp only [state_start, add_sub_cancel] at h
  rw [h, abs_mul]
  simp

lemma zeroSpeed_of_parabolicAt (hp : p ∈ parabolicAt S n) : p ∈ zeroSpeed S := by
  obtain ⟨hn, hh⟩ := mem_parabolicAt_iff.mp hp
  have ht : Tendsto (fun t => S.W (S.land^[n] p) (t - ((S.land^[n] p).1.1 - p.1.1)))
      atTop (𝓝 0) :=
    (parabolic_of_mem hh).v_lim.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  change Tendsto (S.W p) atTop (𝓝 0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact (tendsto_zero_iff_norm_tendsto_zero.mp ht).congr fun t => (abs_W_after hn t).symm

lemma nonzeroSpeed_of_hyperbolicAt (hp : p ∈ hyperbolicAt S n) : p ∉ zeroSpeed S := by
  intro h
  change Tendsto (S.W p) atTop (𝓝 0) at h
  obtain ⟨ε, hε, hv⟩ := hp.2.2
  have ht : Tendsto (fun t => |S.W p t|) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp h
  obtain ⟨t, hlt, hge⟩ := ((ht.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop ((S.land^[n] p).1.1 - p.1.1))).exists
  change |S.W p t| < ε at hlt
  rw [abs_W_after hp.1] at hlt
  exact (hv _ (sub_nonneg.mpr hge)).not_gt ((le_abs_self _).trans_lt hlt)

theorem parabolicEscapes_phys (S : System) :
    parabolicEscapes S = S.escaping ∩ zeroSpeed S := by
  ext p
  rw [parabolicEscapes, mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨escaping_iff.mpr ⟨n, hn.1⟩, zeroSpeed_of_parabolicAt hn⟩
  · rintro ⟨h, hh⟩
    obtain ⟨n, hn⟩ := escaping_iff.mp h
    exact ⟨n, hn, fun h' => nonzeroSpeed_of_hyperbolicAt h' hh⟩

lemma selectCounts_nonzero (A : Set ℕ) :
    selectCounts A (escapeAt S) \ zeroSpeed S = selectCounts A (hyperbolicAt S) := by
  ext p
  constructor
  · rintro ⟨⟨n, hn, h⟩, hv⟩
    refine ⟨n, hn, ?_⟩
    by_contra hh
    exact hv (zeroSpeed_of_parabolicAt (show p ∈ parabolicAt S n from ⟨h, hh⟩))
  · rintro ⟨n, hn, hh⟩
    exact ⟨⟨n, hn, hyperbolicAt_subset hh⟩, nonzeroSpeed_of_hyperbolicAt hh⟩

lemma even_infinite : {n : ℕ | Even n}.Infinite :=
  Set.infinite_of_forall_exists_gt fun n => ⟨(n+1)+(n+1), Even.add_self _, by omega⟩

lemma odd_infinite : {n : ℕ | Odd n}.Infinite :=
  Set.infinite_of_forall_exists_gt fun n => ⟨2*n+1, ⟨n, rfl⟩, by omega⟩

variable (g : S.Gates) (H : S.Symmetric)

include g H in
/-- Both signed basins, with and without their parabolic escapes, have
precisely the closure of the oscillatory launches as common frontier. -/
theorem signed_frontiers :
    frontier (up S) = closure S.oscillatory ∧
    frontier (down S) = closure S.oscillatory ∧
    frontier (up S \ zeroSpeed S) = closure S.oscillatory ∧
    frontier (down S \ zeroSpeed S) = closure S.oscillatory ∧
    frontier S.escapingᶜ = closure S.oscillatory ∧
    closure (parabolicEscapes S) = closure S.oscillatory := by
  rw [up_eq, down_eq, selectCounts_nonzero, selectCounts_nonzero, frontier_compl]
  exact ⟨frontier_infinite g H even_infinite (selectCounts_mono _) (Subset.refl _),
    frontier_infinite g H odd_infinite (selectCounts_mono _) (Subset.refl _),
    frontier_infinite g H even_infinite (Subset.refl _) (selectCounts_mono _),
    frontier_infinite g H odd_infinite (Subset.refl _) (selectCounts_mono _),
    frontier_escaping g H, closure_parabolicEscapes g H⟩

include g H in
theorem signed_interiors :
    interior (up S) = up S \ zeroSpeed S ∧ interior (down S) = down S \ zeroSpeed S := by
  rw [up_eq, down_eq, selectCounts_nonzero, selectCounts_nonzero]
  exact ⟨interior_selectCounts g H (selectCounts_mono _) (Subset.refl _),
    interior_selectCounts g H (selectCounts_mono _) (Subset.refl _)⟩

end ThreeBody.Sitnikov.EscapeStrata

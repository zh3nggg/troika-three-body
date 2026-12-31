import ThreeBody.SitnikovBoundary.EscapePlane

/-!
# Both parabolic exits are dense on the common physical boundary
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

variable (g : S.Gates) (H : S.Symmetric) {d : ℝ} {x : ℝ × ℝ}

include g H in
lemma closure_parabolic_counts {A : Set ℕ} (hA : A.Infinite) :
    closure (selectCounts A (escapeAt S) ∩ zeroSpeed S) = closure S.oscillatory := by
  refine subset_antisymm (closure_minimal ?_ isClosed_closure) ?_
  · rintro p ⟨hp, hv⟩
    rw [← closure_parabolicEscapes g H, parabolicEscapes_phys]
    exact subset_closure ⟨selectCounts_escapeAt_subset A hp, hv⟩
  · intro p hp
    rw [mem_closure_iff_nhds]
    intro U hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp (all_late_counts g H hp hu)
    obtain ⟨n, hn, hl⟩ := hA.exists_gt N
    obtain ⟨q, hq, he⟩ := (hN n hl.le).1
    exact ⟨q, hq, ⟨n, hn, he.1⟩, zeroSpeed_of_parabolicAt he⟩

lemma chart_closure {B : Set (ℝ × ℝ)}
    (h₁ : closure ((S.stateAt d) ⁻¹' B) = closure S.oscillatory)
    (h₂ : closure ((fun p => -S.stateAt d p) ⁻¹' B) = closure S.oscillatory)
    (h : 0 ∉ B) : closure B = closure (Oscillatory S.c d) := by
  have hoff (x : ℝ × ℝ) (hx : x ≠ 0) : x ∈ closure B ↔ x ∈ closure (Oscillatory S.c d) := by
    obtain ⟨p, rfl | rfl⟩ := exists_signed_launch S d hx
    · change p ∈ (S.stateAt d) ⁻¹' closure B ↔ p ∈ (S.stateAt d) ⁻¹' closure (Oscillatory S.c d)
      rw [(stateAt_open S d).preimage_closure_eq_closure_preimage (S.continuous_stateAt d),
        (stateAt_open S d).preimage_closure_eq_closure_preimage (S.continuous_stateAt d),
        preimage_oscillatory, h₁]
    · change p ∈ (fun p => -S.stateAt d p) ⁻¹' closure B ↔
        p ∈ (fun p => -S.stateAt d p) ⁻¹' closure (Oscillatory S.c d)
      rw [(negative_open S d).preimage_closure_eq_closure_preimage (S.continuous_stateAt d).neg,
        (negative_open S d).preimage_closure_eq_closure_preimage (S.continuous_stateAt d).neg,
        preimage_negative_oscillatory, h₂]
  refine subset_antisymm (closure_minimal ?_ isClosed_closure)
    (closure_minimal ?_ isClosed_closure)
  · intro x hx
    exact (hoff x (fun e => h (e ▸ hx))).mp (subset_closure hx)
  · intro x hx
    have hn : x ≠ 0 := by
      rintro rfl
      obtain ⟨t, _, ht⟩ := (mem_Oscillatory_iff.mp hx).1 0 0
      simp [state_zero_orbit] at ht
    exact (hoff x hn).mpr (subset_closure hx)

lemma chart_interior {B : Set (ℝ × ℝ)}
    (h₁ : interior ((S.stateAt d) ⁻¹' B) = (S.stateAt d) ⁻¹' (B \ planeZeroSpeed S d))
    (h₂ : interior ((fun p => -S.stateAt d p) ⁻¹' B) =
      (fun p => -S.stateAt d p) ⁻¹' (B \ planeZeroSpeed S d))
    (h : 0 ∉ B) : interior B = B \ planeZeroSpeed S d := by
  ext x
  by_cases hn : x = 0
  · subst x
    exact iff_of_false (fun h' => h (interior_subset h')) (fun h' => h h'.1)
  obtain ⟨p, rfl | rfl⟩ := exists_signed_launch S d hn
  · change p ∈ (S.stateAt d) ⁻¹' interior B ↔ p ∈ (S.stateAt d) ⁻¹' (B \ planeZeroSpeed S d)
    rw [(stateAt_open S d).preimage_interior_eq_interior_preimage (S.continuous_stateAt d), h₁]
  · change p ∈ (fun p => -S.stateAt d p) ⁻¹' interior B ↔
      p ∈ (fun p => -S.stateAt d p) ⁻¹' (B \ planeZeroSpeed S d)
    rw [(negative_open S d).preimage_interior_eq_interior_preimage (S.continuous_stateAt d).neg, h₂]

lemma zero_not_escaping (S : System) (d : ℝ) : 0 ∉ Escaping S.c d := by
  intro h
  obtain ⟨t, ht⟩ := ((mem_Escaping_iff.mp h).eventually (eventually_gt_atTop 0)).exists
  simp [state_zero_orbit] at ht

include g H in
theorem plane_parabolic_frontiers (d : ℝ) :
    closure (planeUp S d ∩ planeZeroSpeed S d) = closure (Oscillatory S.c d) ∧
    closure (planeDown S d ∩ planeZeroSpeed S d) = closure (Oscillatory S.c d) := by
  have h₁ : closure (up S ∩ zeroSpeed S) = closure S.oscillatory := by
    rw [up_eq]
    exact closure_parabolic_counts g H even_infinite
  have h₂ : closure (down S ∩ zeroSpeed S) = closure S.oscillatory := by
    rw [down_eq]
    exact closure_parabolic_counts g H odd_infinite
  have h0 := zero_not_escaping S d
  rw [plane_escaping_eq S d] at h0
  refine ⟨chart_closure ?_ ?_ (fun h => h0 (Or.inl h.1)),
    chart_closure ?_ ?_ (fun h => h0 (Or.inr h.1))⟩
  · rwa [preimage_inter, preimage_up, preimage_zeroSpeed]
  · rwa [preimage_inter, preimage_neg_up, preimage_neg_zeroSpeed]
  · rwa [preimage_inter, preimage_down, preimage_zeroSpeed]
  · rwa [preimage_inter, preimage_neg_down, preimage_neg_zeroSpeed]

include g H in
theorem plane_interiors (d : ℝ) :
    interior (planeUp S d) = planeUp S d \ planeZeroSpeed S d ∧
    interior (planeDown S d) = planeDown S d \ planeZeroSpeed S d ∧
    interior (Escaping S.c d) = Escaping S.c d \ planeZeroSpeed S d := by
  obtain ⟨h₁, h₂⟩ := signed_interiors g H
  have h0 := zero_not_escaping S d
  rw [plane_escaping_eq S d] at h0
  have he : up S ∪ down S = S.escaping := by
    ext p
    rw [up_eq, down_eq, escaping_iff]
    constructor
    · rintro (⟨n, _, hn⟩ | ⟨n, _, hn⟩) <;> exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      rcases Nat.even_or_odd n with h | h
      · exact Or.inl ⟨n, h, hn⟩
      · exact Or.inr ⟨n, h, hn⟩
  have hi : interior S.escaping = S.escaping \ zeroSpeed S := by
    rw [interior_escaping g H, ← all_escapeAt, ← all_hyperbolicAt, selectCounts_nonzero]
  refine ⟨chart_interior ?_ ?_ (fun h => h0 (Or.inl h)),
    chart_interior ?_ ?_ (fun h => h0 (Or.inr h)), chart_interior ?_ ?_ (zero_not_escaping S d)⟩
  · rwa [preimage_sdiff, preimage_up, preimage_zeroSpeed]
  · rwa [preimage_sdiff, preimage_neg_up, preimage_neg_zeroSpeed]
  · rwa [preimage_sdiff, preimage_down, preimage_zeroSpeed]
  · rwa [preimage_sdiff, preimage_neg_down, preimage_neg_zeroSpeed]
  · rwa [plane_escaping_eq S d, preimage_sdiff, preimage_union, preimage_up,
      preimage_down, preimage_zeroSpeed, he]
  · rwa [plane_escaping_eq S d, preimage_sdiff, preimage_union, preimage_neg_up,
      preimage_neg_down, preimage_neg_zeroSpeed, union_comm, he]

end ThreeBody.Sitnikov.EscapeStrata

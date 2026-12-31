import ThreeBody.SitnikovSize.Section
import ThreeBody.SitnikovConstraintOpen

/-!
Preservation of Hausdorff dimension for every finite iterate of the totalized
first-landing map. The trace takes the two signs at a common date, so every
return preserves it. A non-returning launch is fixed by definition.
-/
noncomputable section
open Real Set MeasureTheory ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System
open scoped Pointwise ENNReal

namespace ThreeBody.SitnikovSize

variable {S : System} {p : Start}

theorem stateAt_land (d : ℝ) (hp : Returns S.Z p) :
    S.stateAt d p = -S.stateAt d (S.land p) := by
  have hh := Z_after hp (d-(S.land p).1.1)
  have he : returnTime S.Z p + (d-(S.land p).1.1) = d-p.1.1 := by rw [land_date hp]; ring
  rw [he] at hh
  exact Prod.ext hh.1 hh.2

theorem trace_land_singleton (S : System) (d : ℝ) (p : Start) :
    S.trace d {S.land p} = S.trace d {p} := by
  by_cases hp : Returns S.Z p
  · ext x
    simp only [trace, image_singleton, mem_union, mem_singleton_iff, mem_neg, neg_eq_iff_eq_neg]
    rw [stateAt_land d hp, neg_neg, or_comm]
  · rw [land_of_not_returns hp]

theorem trace_land (S : System) (d : ℝ) (E : Set Start) :
    S.trace d (S.land '' E) = S.trace d E := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,⟨p,hp,rfl⟩,hx'⟩ := exists_of_trace hx
    rw [trace_land_singleton] at hx'
    exact trace_mono (singleton_subset_iff.mpr hp) hx'
  · intro hx
    obtain ⟨p,hp,hx'⟩ := exists_of_trace hx
    rw [← trace_land_singleton] at hx'
    exact trace_mono (singleton_subset_iff.mpr (mem_image_of_mem S.land hp)) hx'

theorem dimH_land (S : System) (E : Set Start) : dimH (S.land '' E) = dimH E := by
  rw [← dimH_trace S 0 (S.land '' E),trace_land,dimH_trace]

theorem dimH_iterate_land (S : System) (E : Set Start) (n : ℕ) :
    dimH (S.land^[n] '' E) = dimH E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ',image_comp,dimH_land,ih]

/-- A local lower bound for all open sets of launches meeting the oscillatory set
transfers to every open set meeting its closure on a fixed physical date. -/
theorem plane_local (S : System) (d : ℝ) {a : ℝ≥0∞}
    (h : ∀ U : Set Start, IsOpen U → (U ∩ S.oscillatory).Nonempty →
      a < dimH (U ∩ S.oscillatory))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hne : (V ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    a < dimH (V ∩ ThreeBody.Sitnikov.Oscillatory S.c d) := by
  obtain ⟨x,hx,hxc⟩ := hne
  obtain ⟨y,hy,hyo⟩ := mem_closure_iff.mp hxc V hV hx
  obtain ⟨p,hp⟩ := exists_start_of_Oscillatory hyo
  have hpo := (mem_Oscillatory_of_trace hp).mp hyo
  have aux (f : ℝ × ℝ → ℝ × ℝ) (hf : Isometry f)
      (hs : ∀ q : Start, f (S.stateAt d q) ∈ S.trace d {q})
      (he : f (S.stateAt d p) = y) :
      a < dimH (V ∩ ThreeBody.Sitnikov.Oscillatory S.c d) := by
    let U := (f ∘ S.stateAt d) ⁻¹' V
    have hu : IsOpen U := hV.preimage (hf.continuous.comp (S.continuous_stateAt d))
    have hm : p ∈ U := by
      change f (S.stateAt d p) ∈ V
      rwa [he]
    have hh := h U hu ⟨p,hm,hpo⟩
    rw [← dimH_stateAt_eq S d, ← hf.dimH_image] at hh
    refine hh.trans_le (dimH_mono ?_)
    rintro _ ⟨_,⟨q,⟨hq,hqo⟩,rfl⟩,rfl⟩
    exact ⟨hq,(mem_Oscillatory_of_trace (hs q)).mpr hqo⟩
  rcases hp with h1|h1
  · rw [image_singleton,mem_singleton_iff] at h1
    exact aux id (fun _ _ => rfl) (fun q => Or.inl ⟨q,rfl,rfl⟩) h1.symm
  · have hh : -y = S.stateAt d p := by simpa only [mem_neg,image_singleton,mem_singleton_iff] using h1
    refine aux (fun z => -z) (isometry_iff_dist_eq.mpr dist_neg_neg) (fun q => Or.inr ?_) ?_
    · change - -S.stateAt d q ∈ S.stateAt d '' {q}
      rw [neg_neg]
      exact ⟨q,rfl,rfl⟩
    · rw [← hh,neg_neg]

end ThreeBody.SitnikovSize

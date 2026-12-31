import ThreeBody.SitnikovSize.NeighbourPlane

/-!
Physical locality of a fixed forward profile. Even numbers of returns
keep the physical orientation at the seed of the constructed family.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open scoped ENNReal

def oneProfile (S : System) (d θ : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧ statistics S d x 1 θ}

variable {S : System} {d θ : ℝ} {p : Start} {V : Set (ℝ × ℝ)}

lemma state_even (d : ℝ) (n : ℕ) (h : p ∈ through S (2*n)) :
    S.stateAt d p = S.stateAt d (S.land^[2*n] p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ : p ∈ through S (2*n) := through_mono (by omega) h
    have h₁ := h (2*n) (by omega)
    have h₂ := h (2*n+1) (by omega)
    have he : S.land (S.land^[2*n] p) = S.land^[2*n+1] p :=
      (Function.iterate_succ_apply' _ _ _).symm
    rw [show 2*(n+1) = 2*n+1+1 by omega,Function.iterate_succ_apply',
      ih h₀,stateAt_land d h₁,he,stateAt_land d h₂,neg_neg]

lemma positive_launch {y : ℝ × ℝ} (hy : y ∈ ThreeBody.Sitnikov.Oscillatory S.c d) :
    ∃ p ∈ S.oscillatory, S.stateAt d p = y := by
  obtain ⟨p,hp⟩ := exists_start_of_Oscillatory hy
  have ho := (mem_Oscillatory_of_trace hp).mp hy
  rcases hp with hp|hp
  · rw [image_singleton,mem_singleton_iff] at hp
    exact ⟨p,ho,hp.symm⟩
  have hh : -y = S.stateAt d p := by simpa only [Set.mem_neg,image_singleton,mem_singleton_iff] using hp
  have hr : Returns S.Z p := ho.1 0
  rw [stateAt_land d hr,neg_inj] at hh
  exact ⟨S.land p,(mem_Oscillatory_of_trace (Or.inl ⟨S.land p,rfl,hh.symm⟩)).mp hy,hh.symm⟩

lemma physical_seed (g : S.Gates) (h : S.Symmetric) (hV : IsOpen V)
    (hne : (V ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ∃ p ∈ parabolicAt S 0, S.stateAt d p ∈ V := by
  obtain ⟨x,hx,hxc⟩ := hne
  obtain ⟨y,hy,hyo⟩ := mem_closure_iff.mp hxc V hV hx
  obtain ⟨p,hp,he⟩ := positive_launch hyo
  have hu : S.stateAt d ⁻¹' V ∈ 𝓝 p :=
    (hV.preimage (S.continuous_stateAt d)).mem_nhds (show S.stateAt d p ∈ V by rwa [he])
  obtain ⟨N,hN⟩ := eventually_atTop.mp (all_late_counts g h (subset_closure hp) hu)
  obtain ⟨q,hq,hn⟩ := (hN (2*N) (by omega)).1
  obtain ⟨ht,h₀⟩ := mem_parabolicAt_iff.mp hn
  exact ⟨_,h₀,by rw [← state_even d N ht]; exact hq⟩

/-- Each profile occupies a set of dimension strictly above 8/5
in every open region meeting the closure of the oscillatory set. -/
theorem local_profile_dimension (g : S.Gates) (h : S.Symmetric) :
    ∃ r ∈ Ioo (8/5:ℝ) 2, ∀ θ ∈ Icc (0:ℝ) 1, ∀ d : ℝ,
      ∀ V : Set (ℝ × ℝ), IsOpen V →
      (V ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty →
      ENNReal.ofReal r ≤ dimH (V ∩ oneProfile S d θ) := by
  obtain ⟨s,hs,hh⟩ := profile_patches g h
  refine ⟨1+s,⟨by linarith only [hs.1],by linarith only [hs.2]⟩,fun θ hθ d V hv hne => ?_⟩
  obtain ⟨p,hp,hpv⟩ := physical_seed g h hv hne
  have hu : S.stateAt d ⁻¹' V ∈ 𝓝 p := (hv.preimage (S.continuous_stateAt d)).mem_nhds hpv
  obtain ⟨P⟩ := hh θ hθ p hp _ hu
  refine (P.area_bound (by linarith only [hs.1])).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
  rintro _ ⟨q,⟨⟨hq,hθq⟩,ho⟩,rfl⟩
  have hx : S.stateAt d q ∈ S.trace d {q} := Or.inl ⟨q,rfl,rfl⟩
  exact ⟨hq,(mem_Oscillatory_of_trace hx).mpr ho,forward_statistics hθq d⟩

theorem kepler_local_profile {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ∃ r ∈ Ioo (8/5:ℝ) 2, ∀ θ ∈ Icc (0:ℝ) 1, ∀ d : ℝ,
      ∀ V : Set (ℝ × ℝ), IsOpen V →
      (V ∩ closure (ThreeBody.Sitnikov.Oscillatory K.system.c d)).Nonempty →
      ENNReal.ofReal r ≤ dimH (V ∩ oneProfile K.system d θ) := by
  obtain ⟨g,_,_⟩ := K.exists_gates
  exact local_profile_dimension g K.symmetric

end ThreeBody.SitnikovSize.Neighbour

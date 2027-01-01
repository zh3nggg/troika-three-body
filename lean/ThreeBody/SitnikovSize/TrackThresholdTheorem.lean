import ThreeBody.SitnikovSize.TrackThresholdSlow

/-!
The power one in the cylinder estimate allows square-root discrepancy
for every target and arbitrarily slow divergence of the deficit for
one end. Each family has the whole unit interval of parameters.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackThreshold
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour Tracking

variable {S : System} {R W : ℝ} {p : Start} {F : Target}

lemma landing_sector (hr : ∀ j, Returns S.Z (S.land^[j] p)) (sign H V t : ℝ) :
    t ∈ sector S (S.land p) sign H V ↔ arrival S p 1+t ∈ sector S p (-sign) H V := by
  have hz : S.Z p (arrival S p 1+t) = (-1)^1*S.Z (S.land^[1] p) t := Z_iterate hr 1 t
  have hv := velocity_iterate hr 1 t
  simp [sector,hz,hv]

lemma at_landing (hr : ∀ j, Returns S.Z (S.land^[j] p))
    (hf : p ∈ controlled S F.flip) : S.land p ∈ controlled S F := by
  intro H hH V hV
  obtain ⟨hu,hl⟩ := hf H hH V hV
  rw [Target.flip_flip] at hl
  have he := landing_sector hr (-1) H V
  simp only [neg_neg] at he
  exact ⟨translated (landing_sector hr 1 H V) hl,translated he hu⟩

def Examples (S : System) (R W : ℝ) : Prop :=
  (∀ F : Target, ∃ k : UnitI → ℕ → ℕ, UnitCost k ∧ ∀ x : UnitI,
    ∃ p : Start, Tracks S R W p (k x) ∧ p ∈ controlled S F ∩ S.oscillatory) ∧
  (∀ g : ℝ → ℝ, Tendsto g atTop atTop → ∃ k : UnitI → ℕ → ℕ, UnitCost k ∧ ∀ x : UnitI,
    ∃ p : Start, Returns S.Z p ∧ Tracks S R W (S.land p) (k x) ∧ p ∈ S.oscillatory ∧
      ∀ H > 0, ∀ V > 0, ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
        T-occupation (sector S p 1 H V) T ≤ ε*g T)

theorem critical (w : Window S R W)
    (realise : ∀ i : ℕ → ℕ, ∃ p : Start, Tracks S R W p i) :
    Examples S R W := by
  constructor
  · intro F
    obtain ⟨B⟩ := family w.A_ge
    refine ⟨word B F.flip R,feedback w.A_ge B F.flip R,?_⟩
    intro x
    obtain ⟨p,hp⟩ := realise (prepend (word B F.flip R x))
    have hr := returns_all (hp 0).1 (tail_tracks hp)
    have hc := (controlled_launch w B (hp 0).1 (tail_tracks hp)).1
    refine ⟨S.land p,tail_tracks hp,at_landing hr hc,mem_oscillatory_iff.mpr ?_⟩
    exact tracks_oscillatory (tail_tracks hp) w.R_pos ((word_valid B F.flip R x).large w.R_pos)
  · intro g hg
    obtain ⟨C,k,hk,hs⟩ := sparse_plan hg
    refine ⟨k,hk,?_⟩
    intro x
    obtain ⟨p,hp⟩ := realise (prepend (k x))
    have ht := tail_tracks hp
    refine ⟨p,(hp 0).1,ht,oscillatory_of_tail (n := 1) ?_ ?_,?_⟩
    · intro j hj
      rw [show j = 0 by omega,Function.iterate_zero_apply]
      exact (hp 0).1
    · rw [Function.iterate_one]
      exact mem_oscillatory_iff.mpr (tracks_oscillatory ht w.R_pos (hs x).large)
    · intro H _ V hV ε hε
      exact (hs x).slow w (TrackProduct.after_entry (hp 0).1 ht) H hV hε

theorem critical_examples (g : S.Gates) (h : S.Symmetric) :
    ∃ K : ℕ, Nonempty (Window S (2*π*K) (g.β-g.α)) ∧ Examples S (2*π*K) (g.β-g.α) := by
  obtain ⟨u⟩ := setup g h
  refine ⟨u.K,⟨u.w⟩,critical u.w ?_⟩
  intro i
  obtain ⟨p,hp,_⟩ := u.realise i i
  exact ⟨p,hp⟩

end ThreeBody.SitnikovSize.TrackThreshold

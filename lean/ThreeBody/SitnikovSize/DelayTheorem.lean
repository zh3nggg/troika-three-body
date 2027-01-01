import ThreeBody.SitnikovSize.DelayCuts

/-!
The exponent is fixed once, before the delay. The family with a larger
delay is contained in the previous one, and their intersection consists of
exactly the directly doubly parabolic launches of the original family.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T L s t α β : ℝ} {p q : Start} {m n k : ℕ}
  {Y U V : Set Start}

lemma Carrier.trim_limit (c : Carrier S) :
    (⋂ T, trim S c.Y T) = {p ∈ trim S c.Y 0 |
      p ∈ parabolicAt S 0 ∧ rev p ∈ parabolicAt S 0} := by
  ext p
  rw [mem_iInter]
  constructor
  · intro h
    obtain ⟨hf,hb⟩ := all_trim h
    have hp := trim_subset c.compact (h 0)
    refine ⟨h 0,mem_parabolicAt_zero.mpr ⟨hf,fun he => ?_⟩,
      mem_parabolicAt_zero.mpr ⟨hb,fun he => ?_⟩⟩
    · obtain ⟨_,u,_,_,_,ha⟩ := c.patch _ hp _ (isOpen_hyperbolic.mem_nhds he)
      obtain ⟨q,hq,h₀⟩ := ha u (fun _ _ => rfl)
      exact hq.2.1 (h₀.1 0).1
    · obtain ⟨_,u,_,_,_,ha⟩ := c.patch _ hp _
        (continuous_rev.continuousAt.eventually (isOpen_hyperbolic.mem_nhds he))
      obtain ⟨q,hq,h₀⟩ := ha u (fun _ _ => rfl)
      exact hq.2.1 (h₀.2 0).1
  · rintro ⟨hp,hf,hb⟩
    exact trim_center (trim_subset c.compact hp) hf hb

def geometry (S : System) (I : Set ℝ) (s : ℝ) (Y : ℝ → Set Start) :=
    s ∈ Ioo (3/5:ℝ) 1 ∧ Antitone Y ∧
    (⋂ T, Y T) = {p ∈ Y 0 | p ∈ parabolicAt S 0 ∧ rev p ∈ parabolicAt S 0} ∧
    (∃ p ∈ (⋂ T, Y T), p.1.2 = S.speed p.1.1 ∧ p.1.2 = S.speed (-p.1.1)) ∧
    (∀ T, IsCompact (Y T) ∧
      (∀ p ∈ Y T, p.1.1 ∈ I ∧ delay S p T ∧ delay S (rev p) T) ∧
      spectrum S (Y T) s 0 ∧ localSpectrum S (Y T) s ∧ calendars S (Y T) ∧
      ∀ d : ℝ, InjOn (S.stateAt d) (Y T) ∧ IsCompact (S.stateAt d '' Y T) ∧
        ∀ V : Set (ℝ × ℝ), IsOpen V → (V ∩ S.stateAt d '' Y T).Nonempty →
          planeSpectrum S d (V ∩ S.stateAt d '' Y T) s)

lemma Carrier.geometry_of_bounds (c : Carrier S) (hs : S.Symmetric) {a b s t : ℝ}
    (hi : ∀ p ∈ c.Y, p.1.1 ∈ Icc a b ∧ c.W = b-a) (hu : t ∈ Ioo (3/5:ℝ) 1) (ht : t ≤ s)
    (hb : ∀ T, spectrum S (trim S c.Y T) s 0 ∧ localSpectrum S (trim S c.Y T) s) :
    geometry S (Icc a b) t (trim S c.Y) := by
  obtain ⟨p,hp,h₁,h₂⟩ := c.global.stops 0 le_rfl 0 le_rfl
  have hm : p ∈ ⋂ T, trim S c.Y T := mem_iInter.mpr (trim_center hp h₁ h₂)
  refine ⟨hu,trim_nested _ _,c.trim_limit,⟨p,hm,terminal_speed h₁,terminal_speed h₂⟩,fun T => ?_⟩
  have hc := compact_trim S T c.compact
  have hsub : trim S c.Y T ⊆ c.Y := trim_subset c.compact
  obtain ⟨hg,hl⟩ := hb T
  have hl' : localSpectrum S (trim S c.Y T) t := by
    intro p hp U hu
    obtain ⟨k,hk⟩ := hl p hp U hu
    exact ⟨k,hk.mono (Subset.refl _) ht⟩
  refine ⟨hc,fun q hq => ⟨(hi _ (hsub hq)).1,delay_trim hq⟩,
    hg.mono (Subset.refl _) ht,hl',
    spectrum_calendars hs hc (by linarith only [hu.1]) hl',fun d =>
      ⟨(c.inj hi d).mono hsub,hc.image (S.continuous_stateAt d),?_⟩⟩
  rintro V ho ⟨_,hv,q,hq,rfl⟩
  obtain ⟨k,hk⟩ := hl' _ hq _ ((ho.preimage (S.continuous_stateAt d)).mem_nhds hv)
  exact hk.physical hs (fun _ hx => ⟨hx.2,mem_image_of_mem _ hx.1⟩)

def nestedFamilies (S : System) (I : Set ℝ) :=
  ∃ (s : ℝ) (Y : ℝ → Set Start), geometry S I s Y

theorem nested_gates (g : S.Gates) (hs : S.Symmetric) :
    nestedFamilies S (Icc g.α g.β) := by
  obtain ⟨c,_,hi⟩ := carrier g hs 0
  obtain ⟨s,h₀,hb⟩ := c.delay_bounds
  exact ⟨s,trim S c.Y,c.geometry_of_bounds hs hi h₀ le_rfl hb⟩

theorem kepler_nested {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    nestedFamilies K.system (Icc (-(π/2)) (π/2)) := by
  obtain ⟨g,ha,hb⟩ := K.exists_gates
  rw [← ha,← hb]
  exact nested_gates g K.symmetric

end ThreeBody.SitnikovSize.Twin

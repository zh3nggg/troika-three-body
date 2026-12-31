import ThreeBody.SitnikovSize.TwinHistory

/-!
The schedules are prescribed after the compact family. Any countable list
of them admits one common dense G-delta of launches. Each target and schedule
may select its own subsequence.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {d H V T α β θ dir σ ε : ℝ} {x : ℝ × ℝ} {Y : Set Start}
  {p : Start} {r : ℕ → ℝ}

/-- Schedules indexed by the natural numbers. The more general countable
type formulation is `history_schedules`. -/
def calendars (S : System) (Y : Set Start) :=
  ∀ a b : ℕ → ℕ → ℝ, (∀ i, Tendsto (a i) atTop atTop) →
    (∀ i n, a i n ≤ b i n) →
    ∃ D : Set Y, IsGδ D ∧ Dense D ∧ ∀ p ∈ D, ∀ i, fullHistory S p.1 (a i) (b i)

theorem spectrum_calendars {s : ℝ} (hs : S.Symmetric) (hc : IsCompact Y) (hs₀ : 0 < s)
    (h : ∀ p ∈ Y, ∀ U ∈ 𝓝 p, ∃ k, spectrum S (Y ∩ U) s k) : calendars S Y := by
  have hp : localProfiles S Y s := by
    intro p hp U hu
    obtain ⟨_,hk⟩ := h p hp U hu
    exact hk.2.2.2
  exact fun a b ha _ => history_schedules hs hc (dense_pairs hs₀ hp) a b ha

/-- All conclusions of `families` and the relative category statement
for that same compact set. -/
def historicFamilies (S : System) (I : Set ℝ) (T : ℝ) :=
  ∃ (Y : Set Start) (s : ℝ), s ∈ Ioo (3/5:ℝ) 1 ∧ IsCompact Y ∧
    (∀ p ∈ Y, p.1.1 ∈ I ∧ delay S p T ∧ delay S (rev p) T) ∧
    (∃ p ∈ Y, p.1.2 = S.speed p.1.1 ∧ p.1.2 = S.speed (-p.1.1) ∧
      p ∈ parabolicAt S 0 ∧ rev p ∈ parabolicAt S 0) ∧
    spectrum S Y s 0 ∧
    (∀ p ∈ Y, ∀ U ∈ 𝓝 p, ∃ k, spectrum S (Y ∩ U) s k) ∧
    calendars S Y ∧
    ∀ d : ℝ, InjOn (S.stateAt d) Y ∧ IsCompact (S.stateAt d '' Y) ∧
      ∀ V : Set (ℝ × ℝ), IsOpen V → (V ∩ S.stateAt d '' Y).Nonempty →
        planeSpectrum S d (V ∩ S.stateAt d '' Y) s

theorem families.historic {I : Set ℝ} (h : families S I T) (hs : S.Symmetric) :
    historicFamilies S I T := by
  obtain ⟨Y,s,hs',hc,hd,hp,hg,hl,hx⟩ := h
  exact ⟨Y,s,hs',hc,hd,hp,hg,hl,spectrum_calendars hs hc (by linarith only [hs'.1]) hl,hx⟩

theorem twin_history (g : S.Gates) (hs : S.Symmetric) (T : ℝ) :
    historicFamilies S (Icc g.α g.β) T :=
  (twin_families g hs T).historic hs

theorem kepler_history {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) (T : ℝ) :
    historicFamilies K.system (Icc (-(π/2)) (π/2)) T :=
  (kepler_twin K T).historic K.symmetric

end ThreeBody.SitnikovSize.Twin

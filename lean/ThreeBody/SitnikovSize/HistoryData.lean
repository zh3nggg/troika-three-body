import ThreeBody.SitnikovSize.HistoryThreshold
import ThreeBody.SitnikovSize.HistoryTheorem

/-!
The observation times in the two directions need not coincide. The same
local compact families realize all the requested fractions in each set
of data, even when the observation times are uncountable or overlap.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {f : ℝ → ℝ}

variable {D E : Data} {F : ℝ → ℝ × ℝ} {I : Set ℝ}

variable {η ξ : ℝ}

def observedAt (S : System) (Y : Set Start) (D E : Data) (η ξ : ℝ) :=
  ∀ d : ℝ, ∀ H > 0, ∀ V > 0, ∀ ε > 0, ∀ᶠ T in atTop, ∀ p ∈ Y,
    (∀ c, (T,c) ∈ D → reports S d (S.stateAt d p) 1 H V T c (η+ε)) ∧
    (∀ c, (T,c) ∈ E → reports S d (S.stateAt d p) (-1) H V T c (ξ+ε))

def observed (S : System) (Y : Set Start) (D E : Data) :=
  ∀ d : ℝ, ∀ H > 0, ∀ V > 0, ∀ ε > 0, ∀ᶠ T in atTop, ∀ p ∈ Y,
    (∀ c, (T,c) ∈ D → reports S d (S.stateAt d p) 1 H V T c ε) ∧
    (∀ c, (T,c) ∈ E → reports S d (S.stateAt d p) (-1) H V T c ε)

lemma reports_retarget {x : ℝ × ℝ} {d dir : ℝ}
    (h : reports S d x dir H V T α (ε/2)) (hc : |α-β| < η+ε/2) :
    reports S d x dir H V T β (η+ε) := by
  refine ⟨?_,?_⟩
  · exact (abs_sub_le _ α _).trans_lt (by linarith only [h.1,hc])
  · have hb : |1-α-(1-β)| < η+ε/2 := by rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact hc
    exact (abs_sub_le _ (1-α) _).trans_lt (by linarith only [h.2,hb])

lemma coherent.observedAt (h : coherent S Y F)
    (hu : fitsData D η (fun t => (F t).1)) (hv : fitsData E ξ (fun t => (F t).2)) :
    observedAt S Y D E η ξ := by
  intro d H hH V hV ε he
  filter_upwards [h d _ hH _ hV _ (half_pos he),hu _ (half_pos he),
    hv _ (half_pos he)] with T ht hu' hv'
  intro p hp
  exact ⟨fun _ hc => reports_retarget (ht p hp).1 (hu' _ hc),
    fun _ hc => reports_retarget (ht p hp).2 (hv' _ hc)⟩

lemma observedAt.lower (h : observedAt S Y D E η ξ) (hp : p ∈ Y)
    (hd : valid D) (he : valid E) (hη : 0 ≤ η) (hξ : 0 ≤ ξ) :
    dataCost D ≤ η ∧ dataCost E ≤ ξ := by
  constructor
  · refine occupied_cost hd hη (region S 0 (S.stateAt 0 p) 1 1 1 1) ?_
    intro ε hε
    filter_upwards [h 0 _ zero_lt_one _ zero_lt_one _ hε] with T ht
    exact fun _ hc => ((ht p hp).1 _ hc).1
  · refine occupied_cost he hξ (region S 0 (S.stateAt 0 p) (-1) 1 1 1) ?_
    intro ε hε
    filter_upwards [h 0 _ zero_lt_one _ zero_lt_one _ hε] with T ht
    exact fun _ hc => ((ht p hp).2 _ hc).1

def optimalLaw (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ D E : Data, valid D → valid E → ∀ η ≥ 0, ∀ ξ ≥ 0,
    (dataCost D ≤ η ∧ dataCost E ≤ ξ ↔
     ∃ C, abundant S Y s C ∧ ∀ j, observedAt S (C j) D E η ξ)

def optimalData (S : System) (I : Set ℝ) :=
  ∃ (s : ℝ) (Y : ℝ → Set Start), geometry S I s Y ∧ optimalLaw S s Y

theorem fullLaw.optimal {Y : ℝ → Set Start} (hu : fullLaw S s Y)
    (hy : geometry S I s Y) : optimalLaw S s Y := by
  intro D E hd he η hη ξ hξ
  constructor
  · rintro ⟨hh,hg⟩
    let F (t : ℝ) := (fitted D η t,fitted E ξ t)
    have hF : ∀ t, F t ∈ square := fun t => ⟨fitted_fractions _ _ t,fitted_fractions _ _ t⟩
    obtain ⟨C,hC,h⟩ := (hu F hF).mp ⟨fitted_admissible D η,fitted_admissible E ξ⟩
    exact ⟨C,hC,fun j => (h j).observedAt (((hd.permits_iff hη).mpr hh).envelope_fits hd hη)
      (((he.permits_iff hξ).mpr hg).envelope_fits he hξ)⟩
  · rintro ⟨C,hC,h⟩
    have hn : (C 0).Nonempty := by
      have hh := (hC.1 0).2.2.1
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he,dimH_empty] at hh
      exact (ENNReal.ofReal_pos.mpr (by linarith only [hy.1.1] : 0 < 2*s)).not_ge hh
    obtain ⟨p,hp⟩ := hn
    exact (h 0).lower hp hd he hη hξ

theorem prescribedFamilies.optimalData (h : prescribedFamilies S I) :
    optimalData S I := by
  obtain ⟨s,Y,hy,hu⟩ := h
  exact ⟨s,Y,hy,hu.optimal hy⟩

def exactLaw (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ D E : Data, valid D → valid E →
    (compatible D ∧ compatible E ↔ ∃ C, abundant S Y s C ∧ ∀ j, observed S (C j) D E)

def partialHistories (S : System) (I : Set ℝ) :=
  ∃ (s : ℝ) (Y : ℝ → Set Start), geometry S I s Y ∧ exactLaw S s Y

theorem optimalLaw.exactData {Y : ℝ → Set Start} (hu : optimalLaw S s Y) :
    exactLaw S s Y := by
  intro D E hd he
  rw [compatible_iff_permits_zero,compatible_iff_permits_zero,
    hd.permits_iff le_rfl,he.permits_iff le_rfl,hu D E hd he _ le_rfl _ le_rfl]
  simp only [observedAt,observed,zero_add]

theorem optimalData.partialHistories (h : optimalData S I) : partialHistories S I := by
  obtain ⟨s,Y,hy,hu⟩ := h
  exact ⟨s,Y,hy,hu.exactData⟩

theorem kepler_optimal_data {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    optimalData K.system (Icc (-(π/2)) (π/2)) :=
  (kepler_prescribed K).optimalData

theorem kepler_partial {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    partialHistories K.system (Icc (-(π/2)) (π/2)) :=
  (kepler_optimal_data K).partialHistories

end ThreeBody.SitnikovSize.Twin.Flex

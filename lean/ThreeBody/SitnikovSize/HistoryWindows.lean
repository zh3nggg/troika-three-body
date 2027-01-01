import ThreeBody.SitnikovSize.HistoryData
import ThreeBody.SitnikovSize.HistoryColumns

/-!
Sharp window criteria. The intervals themselves are prescribed, including
the indices of the windows at which each target has to be met. No
subsequence is taken.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {f : ℝ → ℝ}

variable {a b x y : ℕ → ℝ} {C : ℕ → Set Start} {I : Set ℝ}

def eachWindow (S : System) (Y : Set Start) (a b x y : ℕ → ℝ) :=
  ∀ d : ℝ, ∀ H > 0, ∀ V > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ Y,
    ∀ T ∈ Icc (a n) (b n), reports S d (S.stateAt d p) 1 H V T (x n) ε ∧
      reports S d (S.stateAt d p) (-1) H V T (y n) ε

lemma observed_iff_eachWindow (h : Windows a b) :
    observed S Y (requests a b x) (requests a b y) ↔ eachWindow S Y a b x y := by
  constructor
  · intro hu d H hH V hV ε he
    obtain ⟨U,hU⟩ := eventually_atTop.mp (hu d _ hH _ hV _ he)
    filter_upwards [h.diverge.eventually (eventually_ge_atTop U)] with n hn
    intro p hp T hT
    have hh := hU _ (hn.trans hT.1) p hp
    exact ⟨hh.1 _ ⟨n,hT,rfl⟩,hh.2 _ ⟨n,hT,rfl⟩⟩
  · intro hu d H hH V hV ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu d _ hH _ hV _ he)
    filter_upwards [eventually_ge_atTop (a N)] with T ht
    intro p hp
    constructor
    · rintro c ⟨n,hn,heq⟩
      change c = x n at heq
      subst c
      exact (hN n (h.late ht hn) p hp T hn).1
    · rintro c ⟨n,hn,heq⟩
      change c = y n at heq
      subst c
      exact (hN n (h.late ht hn) p hp T hn).2

def windowed (S : System) (Y : ℝ → Set Start) (s : ℝ) (a b x y : ℕ → ℝ) :=
  ∃ C, abundant S Y s C ∧ ∀ j, eachWindow S (C j) a b x y

def windowLaw (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ a b, Windows a b →
    (∀ x y, legal x → legal y →
      (consistent a b x ∧ consistent a b y ↔ windowed S Y s a b x y)) ∧
    (sparse a b ↔ ∀ x y, legal x → legal y → windowed S Y s a b x y) ∧
    (sparse a b ↔ windowed S Y s a b alternating alternating)

def windowCriteria (S : System) (I : Set ℝ) :=
  ∃ (s : ℝ) (Y : ℝ → Set Start), geometry S I s Y ∧ windowLaw S s Y

theorem exactLaw.windows {Y : ℝ → Set Start} (hu : exactLaw S s Y) :
    windowLaw S s Y := by
  intro a b h
  have main (x y) (hx : legal x) (hy' : legal y) :
      consistent a b x ∧ consistent a b y ↔ windowed S Y s a b x y := by
    rw [← h.compatible_iff hx,← h.compatible_iff hy',
      hu _ _ (h.valid hx) (h.valid hy')]
    simp only [windowed,observed_iff_eachWindow h]
  have alt : sparse a b ↔ windowed S Y s a b alternating alternating := by
    rw [← main _ _ alternating_legal alternating_legal,and_self,alternating_iff_sparse h]
  exact ⟨main,⟨fun hs x y hx hy => (main _ _ hx hy).mp
    ⟨hs.consistent h hx,hs.consistent h hy⟩,
    fun ha => alt.mpr (ha _ _ alternating_legal alternating_legal)⟩,alt⟩

theorem partialHistories.windowCriteria (hh : partialHistories S I) : windowCriteria S I := by
  obtain ⟨s,Y,hy,hu⟩ := hh
  exact ⟨s,Y,hy,hu.windows⟩

theorem kepler_windows {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    windowCriteria K.system (Icc (-(π/2)) (π/2)) :=
  (kepler_partial K).windowCriteria

end ThreeBody.SitnikovSize.Twin.Flex

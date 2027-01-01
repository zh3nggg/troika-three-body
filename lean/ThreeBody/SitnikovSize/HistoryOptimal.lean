import ThreeBody.SitnikovSize.HistoryWindows
import ThreeBody.SitnikovSize.HistoryPenalty

/-!
Sharp minimax error on a fixed sequence of prescribed windows.
The upper bound is attained uniformly on each local compact family.
A single forward trajectory cannot improve it for alternating targets.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {I : Set ℝ} {Y : Set Start} {a b x y : ℕ → ℝ} {q : ℝ}

def windowError (S : System) (Y : Set Start) (a b x y : ℕ → ℝ) (q : ℝ) :=
  ∀ d : ℝ, ∀ H > 0, ∀ V > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ Y,
    ∀ T ∈ Icc (a n) (b n), reports S d (S.stateAt d p) 1 H V T (x n) (q+ε) ∧
      reports S d (S.stateAt d p) (-1) H V T (y n) (q+ε)

lemma damped_error (hq : q ∈ Icc (0:ℝ) (1/2)) (hx : legal x) (hy : legal y)
    (h : eachWindow S Y a b (damp q x) (damp q y)) :
    windowError S Y a b x y q := by
  intro d H hH V hV ε he
  filter_upwards [h d _ hH _ hV _ he] with n hn
  intro p hp T hT
  have move {dir u v : ℝ}
      (ht : reports S d (S.stateAt d p) dir H V T u ε) (hu : |u-v| ≤ q) :
      reports S d (S.stateAt d p) dir H V T v (q+ε) := by
    have hh : |1-u-(1-v)| ≤ q := by rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact hu
    exact ⟨(abs_sub_le _ u _).trans_lt (by linarith only [ht.1,hu]),
      (abs_sub_le _ (1-u) _).trans_lt (by linarith only [ht.2,hh])⟩
  exact ⟨move (hn p hp T hT).1 (damped_bounds hq hx n).2,
    move (hn p hp T hT).2 (damped_bounds hq hy n).2⟩

def minimaxLaw (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ a b, Windows a b →
    (∀ x y, legal x → legal y → ∃ C, abundant S Y s C ∧
      ∀ j, windowError S (C j) a b x y (cost a b)) ∧
    ∀ (z : ℝ × ℝ) (d H V q : ℝ),
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ Icc (a n) (b n),
        reports S d z 1 H V T (alternating n) (q+ε)) → cost a b ≤ q

def sharpWindows (S : System) (I : Set ℝ) :=
  ∃ (s : ℝ) (Y : ℝ → Set Start), geometry S I s Y ∧ minimaxLaw S s Y

theorem windowLaw.minimax {s : ℝ} {Y : ℝ → Set Start} (h : windowLaw S s Y) :
    minimaxLaw S s Y := by
  refine fun a b hw => ⟨?_,fun _ _ _ _ _ hh => alternating_cost hw hh⟩
  intro x y hx hy
  obtain ⟨C,hC,hc⟩ := ((h a b hw).1 _ _ (damped_legal hw.cost_range hx)
    (damped_legal hw.cost_range hy)).mp ⟨damped_consistent hw hx,damped_consistent hw hy⟩
  exact ⟨C,hC,fun j => damped_error hw.cost_range hx hy (hc j)⟩

theorem windowCriteria.sharp (hu : windowCriteria S I) : sharpWindows S I := by
  obtain ⟨s,Y,hY,h⟩ := hu
  exact ⟨s,Y,hY,h.minimax⟩

theorem kepler_sharp_windows {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    sharpWindows K.system (Icc (-(π/2)) (π/2)) :=
  (kepler_windows K).sharp

end ThreeBody.SitnikovSize.Twin.Flex

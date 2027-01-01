import ThreeBody.SitnikovSize.TrackLossLog

/-!
Physical and launch-section notation for sparse return times.
The index of the n-th zero equals n when the initial crossing is omitted.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking

def gauge (t : ℝ) := LogTrack.ell (LogTrack.ell t)

def Sparse (S : System) (l : ℝ) (p : Start) : Prop :=
  ∀ u : ℝ, l < u → ∃ᶠ n : ℕ in atTop, (n:ℝ) ≤ u * gauge (arrival S p n)

def sparsePlane (S : System) (d l : ℝ) : Set (ℝ × ℝ) :=
  S.stateAt d '' {p | p ∈ S.oscillatory ∧ Sparse S l p}

def preferred (S : System) (d : ℝ) (x : ℝ × ℝ) : Prop :=
  ∀ H > 0, ∀ V > 0, ∃ C > 0, ∀ᶠ T : ℝ in atTop,
    T-occupation (region S d x 1 1 H V) T ≤ C*gauge T

def rarePlane (S : System) (d H V : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ ThreeBody.Sitnikov.Oscillatory S.c d ∧
    ∀ ε > 0, ∃ᶠ T : ℝ in atTop,
      occupation (region S d x 1 1 H V ∪ region S d x 1 (-1) H V)ᶜ T ≤ ε*gauge T}

end ThreeBody.SitnikovSize.RareFlight

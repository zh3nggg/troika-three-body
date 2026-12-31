import ThreeBody.SitnikovSize.NeighbourJoint
import ThreeBody.SitnikovSize.NeighbourTranslate

/-!
Directed statistics on the true fixed-date phase plane.
The two observation directions follow a single initial state.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System
open scoped ENNReal

/-- Elapsed observation times in a signed sector. Use dir = 1 for the future,
dir = -1 for the past. The sign of velocity is immaterial in this definition. -/
def region (S : System) (d : ℝ) (x : ℝ × ℝ) (dir sign H V : ℝ) : Set ℝ :=
  {s | H < sign*(S.state d x (dir*s)).1 ∧ |(S.state d x (dir*s)).2| < V}

def statistics (S : System) (d : ℝ) (x : ℝ × ℝ) (dir θ : ℝ) :=
  ∀ H > 0, ∀ V > 0,
    density (region S d x dir 1 H V) θ ∧ density (region S d x dir (-1) H V) (1-θ)

def twoProfiles (S : System) (d α β : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ bothPlane S.c d ∧ statistics S d x 1 α ∧ statistics S d x (-1) β}

variable {S : System} {d θ α β : ℝ} {p : Start}

lemma shifted_state (S : System) (d : ℝ) (p : Start) (s : ℝ) :
    S.state d (S.stateAt d p) s = (S.Z p (d-p.1.1+s),S.W p (d-p.1.1+s)) := by
  have hh := section_state S d (s+d) p
  rw [add_sub_cancel_right,show s+d-p.1.1 = d-p.1.1+s by ring] at hh
  exact hh

lemma forward_region (S : System) (d : ℝ) (p : Start) (sign H V s : ℝ) :
    s ∈ region S d (S.stateAt d p) 1 sign H V ↔
      d-p.1.1+s ∈ sector S p sign H V := by
  simp only [region,sector,mem_ofPred_eq,one_mul,shifted_state]

lemma backward_region (h : S.Symmetric) (d : ℝ) (p : Start) (sign H V s : ℝ) :
    s ∈ region S d (S.stateAt d p) (-1) sign H V ↔
      p.1.1-d+s ∈ sector S (rev p) (-sign) H V := by
  simp only [region,sector,mem_ofPred_eq,one_mul,shifted_state,
    show d-p.1.1 + -s = -(p.1.1-d+s) by ring,(h.Z_rev p (p.1.1-d+s)).1,
    (h.Z_rev p (p.1.1-d+s)).2,mul_neg,neg_mul]

lemma forward_statistics (hp : p ∈ directed S θ) (d : ℝ) :
    statistics S d (S.stateAt d p) 1 θ := by
  intro H hH V hV
  obtain ⟨hu,hl⟩ := hp H hH V hV
  exact ⟨density_translate (forward_region S d p 1 H V) hu,
    density_translate (forward_region S d p (-1) H V) hl⟩

lemma backward_statistics (h : S.Symmetric) (hp : rev p ∈ directed S (1-θ)) (d : ℝ) :
    statistics S d (S.stateAt d p) (-1) θ := by
  intro H hH V hV
  obtain ⟨hu,hl⟩ := hp H hH V hV
  rw [sub_sub_cancel] at hl
  refine ⟨density_translate (backward_region h d p 1 H V) hl,?_⟩
  have he := backward_region h d p (-1) H V
  simp only [neg_neg] at he
  exact density_translate he hu

lemma paired_in_plane (h : S.Symmetric) (d α β : ℝ) :
    S.stateAt d '' paired S α β ⊆ twoProfiles S d α β := by
  rintro _ ⟨p,⟨⟨ha,hf⟩,⟨hb,hr⟩⟩,rfl⟩
  refine ⟨?_,forward_statistics ha d,backward_statistics h hb d⟩
  have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
  exact (mem_bothPlane_of_trace hx).mpr ⟨mem_oscillatory_iff.mp hf,
    past_rev h (mem_oscillatory_iff.mp hr)⟩

/-- Independent time proportions towards the positive end in both directions
on oscillatory motions. One lower bound works for every date and every pair. -/
theorem two_profiles_dimension (g : S.Gates) (h : S.Symmetric) :
    ∃ r ∈ Ioo (6/5:ℝ) 2, ∀ d : ℝ, ∀ α ∈ Icc (0:ℝ) 1, ∀ β ∈ Icc (0:ℝ) 1,
      ENNReal.ofReal r ≤ dimH (twoProfiles S d α β) := by
  obtain ⟨s,hs,hp⟩ := paired_dimension g h
  refine ⟨s+s,⟨by linarith only [hs.1],by linarith only [hs.2]⟩,fun d α ha β hb => ?_⟩
  exact (hp α ha β hb).trans ((dimH_stateAt S d _).trans (dimH_mono (paired_in_plane h d α β)))

theorem kepler_two_profiles {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ∃ r ∈ Ioo (6/5:ℝ) 2, ∀ d : ℝ, ∀ α ∈ Icc (0:ℝ) 1, ∀ β ∈ Icc (0:ℝ) 1,
      ENNReal.ofReal r ≤ dimH (twoProfiles K.system d α β) := by
  obtain ⟨g,_,_⟩ := K.exists_gates
  exact two_profiles_dimension g K.symmetric

end ThreeBody.SitnikovSize.Neighbour

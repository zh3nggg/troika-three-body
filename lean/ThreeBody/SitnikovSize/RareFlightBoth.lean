import ThreeBody.SitnikovSize.RareDigitBoth
import ThreeBody.SitnikovSize.RareFlightThreshold

/-!
Two-sided sharp orders. Reflection below keeps height and reverses
velocity, so there is no change of the requested physical end. This
differs from reversing a positive launch on the section.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking
open scoped ENNReal

def reflect (x : ℝ × ℝ) : ℝ × ℝ := (x.1,-x.2)

variable {S : System} {d a b : ℝ} {x : ℝ × ℝ}

lemma reflect_twice (x : ℝ × ℝ) : reflect (reflect x) = x := by simp [reflect]

lemma reflect_state (h : S.Symmetric) (d : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    S.state (-d) (reflect x) t = reflect (S.state d x (-t)) := by
  have hh : Motion S.c (-d) (fun s => (S.state d x (-s)).1)
      (fun s => -(S.state d x (-s)).2) := by
    simpa only [add_zero,zero_sub] using reversed h (S.motion_state d x) 0
  have he := motion_unique (S.motion_state (-d) (reflect x)) hh (r := 0)
    (by simp [reflect]) (by simp [reflect]) t
  exact Prod.ext he.1 he.2

lemma reflect_region (h : S.Symmetric) (d : ℝ) (x : ℝ × ℝ) (a H V : ℝ) :
    region S (-d) (reflect x) 1 a H V = region S d x (-1) a H V := by
  ext t
  simp only [region,mem_ofPred_eq,one_mul,neg_mul,reflect_state h]
  simp [reflect]

lemma reflect_osc (h : S.Symmetric) (hx : x ∈ bothPlane S.c d) :
    reflect x ∈ ThreeBody.Sitnikov.Oscillatory S.c (-d) := by
  rw [mem_Oscillatory_iff]
  simp only [reflect_state h]
  exact ((mem_bothPlane_iff (S := S)).mp hx).2

theorem precise_both (g : S.Gates) (h : S.Symmetric) (d : ℝ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ENNReal.ofReal (6/5) ≤ dimH {x | x ∈ bothPlane S.c d ∧
      exactEnd S d x a ∧ exactEnd S (-d) (reflect x) b} := by
  have hi : Isometry reflect := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simp [reflect,Prod.dist_eq,dist_neg_neg]
  let B := sparsePlane S d (1/8) ∪ reflect '' sparsePlane S (-d) (1/8)
  have he : dimH B < ENNReal.ofReal (6/5) := by
    unfold B
    rw [dimH_union,hi.dimH_image]
    exact max_lt (cap_small h _) (cap_small h _)
  refine retain (RareDigit.Block.both_threshold g h d ha hb) he ?_
  rintro x ⟨hx,hf⟩ hB
  have h₁ : x ∉ sparsePlane S d (1/8) := fun hx => hB (Or.inl hx)
  have h₂ : reflect x ∉ sparsePlane S (-d) (1/8) :=
    fun hx => hB (Or.inr ⟨reflect x,hx,reflect_twice x⟩)
  refine ⟨hx,precise_end ha ((mem_bothPlane_iff (S := S)).mp hx).1 h₁
    (fun H hH V hV => (hf H hH V hV).1),precise_end hb (reflect_osc h hx) h₂ ?_⟩
  intro H hH V hV
  rw [reflect_region h]
  exact (hf H hH V hV).2

end ThreeBody.SitnikovSize.RareFlight

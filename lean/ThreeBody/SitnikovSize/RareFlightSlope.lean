import ThreeBody.SitnikovSize.NeighbourPassage
import ThreeBody.SitnikovSize.SectionLand

/-!
Two solutions that remain high above the axial plane have a simple
comparison property. If their positions and velocities are ordered
at an observation instant, their positive velocity gap cannot shrink.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour

variable {S : System} {d T ε : ℝ} {z v w u : ℝ → ℝ}

lemma ordered_velocity (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    (ht : 0 ≤ T) (hh : ∀ t ∈ Icc 0 T, S.M+1 ≤ z t)
    (hz₀ : z 0 ≤ w 0) (hv₀ : v 0 < u 0) :
    u 0 - v 0 ≤ u T - v T := by
  let D (t : ℝ) := 1-(u t-v t)
  have he : D 0 < 1 := by unfold D; linarith only [hv₀]
  have hc : Continuous D := continuous_const.sub (hw.continuous_v.sub hz.continuous_v)
  suffices D T ≤ D 0 by unfold D at this; linarith only [this]
  apply stay_close ht he hc
  intro t ht' h
  have hpos (r : ℝ) (hr : r ∈ Ioo 0 t) : z r ≤ w r := by
    have hu := mono_of_deriv (f := fun s => w s-z s) (f' := fun s => u s-v s) hr.1.le
      (hw.continuous_z.sub hz.continuous_z).continuousOn
      (fun s _ => (hw.dz s).sub (hz.dz s)) (fun s hs => by
        have h₁ := h s ⟨hs.1,hs.2.trans hr.2⟩
        unfold D at h₁
        linarith only [h₁])
    linarith only [hu,hz₀]
  have hu := mono_of_deriv (f := fun s => u s-v s)
    (f' := fun s => -pull (S.c (d+s)) (w s) - -pull (S.c (d+s)) (z s)) ht'.1
    (hw.continuous_v.sub hz.continuous_v).continuousOn
    (fun s _ => (hw.dv' s).sub (hz.dv' s)) (fun s hs => by
      have h₁ := hh s ⟨hs.1.le,hs.2.le.trans ht'.2⟩
      have hp : 0 < z s := by linarith only [S.M_pos,h₁]
      have h₂ : S.c (d+s) ≤ z s ^ 2 := by
        nlinarith only [S.upper (d+s),h₁,hp,S.M_pos,sq_nonneg (z s-1)]
      exact sub_nonneg.mpr (neg_le_neg (pull_anti (S.pos _) hp h₂ (hpos s hs))))
  unfold D
  linarith only [hu]

lemma ordered_gap (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    (ht : 0 ≤ T) (hh : ∀ t ∈ Icc 0 T, S.M+1 ≤ z t)
    (hz₀ : z 0 ≤ w 0) (hv : |v T| ≤ ε) (hu : |u T| ≤ ε) :
    u 0-v 0 ≤ 2*ε := by
  rcases le_or_gt (u 0) (v 0) with h|h
  · linarith only [h,(abs_nonneg _).trans hv]
  have hr := ordered_velocity hz hw ht hh hz₀ h
  linarith only [hr,(abs_le.mp hv).1,(abs_le.mp hu).2]

def coord (p : ℝ × ℝ) := p.1-p.2

lemma coord_gap {p q : ℝ × ℝ} (hp : p.1 ≤ q.1 → q.2-p.2 ≤ 2*ε) (hq : q.1 ≤ p.1 → p.2-q.2 ≤ 2*ε)
    (hd : |coord p-coord q| ≤ ε) :
    dist p q ≤ 3*ε := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  unfold coord at hd
  rw [abs_le] at hd
  rcases le_total p.1 q.1 with h|h
  · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h,hp h,hd.1,hd.2]
  · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h,hq h,hd.1,hd.2]

/-- At the common observation date we work in positive flight coordinates. -/
def High (S : System) (d T ε : ℝ) (p : ℝ × ℝ) :=
  (∀ t ∈ Icc 0 T, S.M+1 ≤ (S.state d p t).1) ∧ |(S.state d p T).2| ≤ ε

lemma High.close {p q : ℝ × ℝ} (hp : High S d T ε p) (hq : High S d T ε q)
    (ht : 0 ≤ T) (hd : |coord p-coord q| ≤ ε) : dist p q ≤ 3*ε := by
  apply coord_gap _ _ hd
  · intro hu
    have hh := ordered_gap (S.motion_state d p) (S.motion_state d q) ht hp.1
      (by simpa using hu) hp.2 hq.2
    simpa using hh
  · intro hu
    have hh := ordered_gap (S.motion_state d q) (S.motion_state d p) ht hq.1
      (by simpa using hu) hq.2 hp.2
    simpa using hh

end ThreeBody.SitnikovSize.RareFlight

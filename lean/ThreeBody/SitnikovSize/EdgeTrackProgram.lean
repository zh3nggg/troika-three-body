import ThreeBody.SitnikovSize.EdgeTrackGoal

/-!
Select the pressure exponent once. The general and single-end plans then
use the same return windows and the same exponent.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.EdgeTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour Tracking

variable {S : System} {R W s : ℝ} {p : Start} {Q : Goal} {x : UnitI}

def controlled (S : System) (Q : Goal) : Set Start :=
  {p | ∀ H > 0, ∀ V > 0, Record Q (sector S p 1 H V) (sector S p (-1) H V)}

structure Program (w : Window S R W) (s : ℝ) (Q : Goal) where
  F : Schedule (fun j => factor w.A j ^ s)
  valid : ∀ (p : Start) (x : UnitI), Returns S.Z p →
    Tracks S R W (S.land p) (F.code x) → p ∈ controlled S Q

theorem programs (w : Window S R W) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ Q : Goal, Nonempty (Program w s Q) := by
  obtain ⟨s,hs,N,hN⟩ := finite_pressure w.A_ge
  have hp : 0 ≤ s := by linarith only [hs.1]
  have h₀ (j : ℕ) := one_le_rpow (factor_ge w.A_ge j) hp
  have hm : Monotone (fun j => factor w.A j ^ s) :=
    fun i j hij => rpow_le_rpow (zero_le_one.trans (factor_ge w.A_ge i))
      (factor_mono w.A_ge hij) hp
  refine ⟨s,hs,?_⟩
  intro Q
  cases Q with
  | general T =>
    obtain ⟨h,hb⟩ := LogTrack.cap w.A_ge hs.2.le w.R_pos
    obtain ⟨P⟩ := LogTrack.plan_of_pressure h₀ hm hb hN w.R_pos T
    refine ⟨⟨P.F,?_⟩⟩
    intro p x hr tr H hH V hV
    obtain ⟨hu,hl⟩ := LogTrack.guided_follows w hr tr hH hV
    exact ⟨hu,hl,TrackLoss.guided_loss w hr tr hH hV⟩
  | endpoint b =>
    obtain ⟨h,hb⟩ := cap w.A_ge hs.2.le
    obtain ⟨P⟩ := plan_of_pressure h₀ hm hb hN b
    refine ⟨⟨P.F,?_⟩⟩
    intro p x hr tr H hH V hV
    obtain ⟨hu,hl⟩ := endpoint w hr tr hH hV
    have hd := sectors_disjoint S p hH V
    cases b
    · have he : Central (sector S p (-1) H V) (sector S p 1 H V) := by
        unfold Central
        rw [union_comm]
        exact hl
      exact (endpoint_record hu he hd.symm (sector_measurable _ _ _ _ _)).flip
    · exact endpoint_record hu hl hd (sector_measurable _ _ _ _ _)

lemma launch {w : Window S R W} {P : Program w s Q} (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (P.F.code x)) :
    p ∈ controlled S Q ∩ S.oscillatory := by
  refine ⟨P.valid p x hp tr,oscillatory_of_tail (n := 1) ?_ ?_⟩
  · intro j hj
    rw [show j = 0 by omega,Function.iterate_zero_apply]
    exact hp
  · rw [Function.iterate_one]
    exact mem_oscillatory_iff.mpr (tracks_oscillatory tr w.R_pos (P.F.unbounded _))

end ThreeBody.SitnikovSize.EdgeTrack

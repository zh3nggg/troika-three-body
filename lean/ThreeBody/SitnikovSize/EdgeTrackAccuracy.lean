import ThreeBody.SitnikovSize.EdgeTrackFlights

noncomputable section
namespace ThreeBody.SitnikovSize.EdgeTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking

def Preferred (E : Set ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ t : ℝ in atTop, miss E t ≤ C*LogTrack.ell t

def Central (E G : Set ℝ) : Prop :=
  ∃ c > 0, ∀ᶠ t : ℝ in atTop, c*LogTrack.ell t ≤ occupation (E ∪ G)ᶜ t

variable {S : System} {R W : ℝ} {p : Start} {P : ℕ → ℝ} {T : Bool}
    {F : Plan P T} {x : UnitI}

theorem endpoint (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x))
    {H V : ℝ} (hH : 0 < H) (hV : 0 < V) :
    Preferred (sector S p (side T) H V) ∧ Central (sector S p 1 H V) (sector S p (-1) H V) := by
  let t := checkpoint S p F.h
  let E := sector S p (side T) H V
  let D := workCost R W (discard S H V) F.h F.N
  have hr := returns_all hp tr
  have hD : 0 < D := work_pos w (discard_pos S H V) _ _
  have h0 : 0 ≤ t 0 := arrival_nonneg hr _
  have hm : Monotone t := (crossing_mono hr).comp (offset_mono F.h).monotone
  have ht1 := h0.trans (hm (Nat.zero_le 1))
  have hb := block_info w hp tr H hV
  have hlo (k : ℕ) : (peak k:ℝ) ≤ t (k+1) := (hb k).1
  let C := t 0 + D
  have hC : 0 < C := add_pos_of_nonneg_of_pos h0 hD
  have hs : ∀ k, miss E (t k) ≤ C*tick k :=
    miss_bound h0 hD (fun k => (hb k).2.2)
  have ht : ∀ k, t k ≤ C*peak k := time_bound h0 hD (fun k => (hb k).2.1)
  constructor
  · refine ⟨8*C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (t 1)] with u hu
    obtain ⟨k,hk,hk',hu'⟩ := bracket hlo hu
    have hh := hlo (k-1)
    rw [Nat.sub_add_cancel hk] at hh
    have h₁ := tick_upper hk (hh.trans hk')
    have h₂ := hs (k+1)
    rw [tick_succ] at h₂
    exact (miss_mono (sector_measurable _ _ _ _ _) hu'.le).trans (by
      linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hC.le])
  · let δ := separation S H V
    have hδ : 0 < δ := separation_pos S hH hV
    refine ⟨δ/(C+3),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (t 1)] with u hu
    obtain ⟨k,hk,hk',hu'⟩ := bracket hlo hu
    have hh := log_upper (ht1.trans hu) hC (hu'.le.trans (ht (k+1)))
    have he : (tick k:ℝ) ≤ offset F.h k := by exact_mod_cast tick_count _ _ hk
    have hl := TrackLoss.crossing_out (H := H) w hp tr hV (offset F.h k)
    apply le_trans _ (hl.trans (occ_mono _ hk'))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh hδ.le,
      mul_le_mul_of_nonneg_left he (mul_pos hδ (show 0 < C+3 by positivity)).le]

end ThreeBody.SitnikovSize.EdgeTrack

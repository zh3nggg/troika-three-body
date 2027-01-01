import ThreeBody.SitnikovSize.CountTrackTime
import ThreeBody.SitnikovSize.CountTrackPrecision

/-!
Between two consecutive crossings the count is constant. The extreme
errors occur at the two one-sided endpoints. We retain the exact
integer intercept when passing from the launch to a fixed observation date.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight RareDigit

def intercept (u : Bool) (K : ℕ) : ℤ := (if u then 2 else 1)-K

lemma intercept_cast (u : Bool) (K : ℕ) :
    (intercept u K:ℝ) = stride u-(K:ℝ) := by cases u <;> simp [intercept,stride]

lemma stride_half (u : Bool) : stride u = 2*half u := by cases u <;> norm_num [stride,half]

def Phase (S : System) (p : Start) (F : Request) (c : ℤ) (a : ℝ) :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    (n:ℝ)-c-a-ε ≤ F (clock (arrival S p n)) ∧
    F (clock (arrival S p n)) ≤ (n:ℝ)-1-c+a+ε

variable {F : Request} {u : Bool} {s a R W d : ℝ} {S : System} {p : Start}
    {x : UnitI} {z c : ℤ}

lemma phase (w : Window S R W) {G : Grid F u w.A s} (P : Plan G)
    (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) (P.schedule.code x)) :
    Phase S p F (intercept u G.K) (half u) := by
  obtain ⟨C,hC,hh⟩ := pulse_interval G P w hp tr
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.1 (G.large.eventually (F.phase hC hε))
  filter_upwards [group_large u K] with n hn
  obtain ⟨k,hk,hl,hu⟩ := hn
  have he := hh hl hu
  have ht := abs_le.mp (hK (k+1) (by omega) _ he.1 he.2)
  rw [G.hit,Nat.cast_succ] at ht
  have hg := group_width hl hu
  rw [intercept_cast]
  constructor
  · linarith only [ht.1,hg.2]
  · linarith only [ht.2,hg.1,stride_half u]

lemma Phase.translated (hh : Phase S p F c a) (hr : All S p) (hz : Offset S d p z) :
    Upper F (count S d (S.stateAt d p)) (↑(c+z:ℤ)) a := by
  intro b hb
  let ε := (b-a)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hb)
  let r := p.1.1-d
  have ht : Tendsto (fun T : ℝ => T-r) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop (x+r)] with T h
    linarith only [h]
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hh ε hε).and
    (hr.arrival_large.eventually (eventually_gt_atTop 1)))
  filter_upwards [ht.eventually (hr.bracket N),ht.eventually (F.shift r hε),
    eventually_ge_atTop (0:ℝ)] with T hbr he hT
  obtain ⟨n,hn,hl,hu⟩ := hbr
  rw [add_sub_cancel] at he
  have hc := hz T n hT (by change r+_ ≤ _; linarith only [hl])
    (by change _ < r+_; linarith only [hu])
  have hs := (hN n hn).2
  have h₁ := (hN n hn).1.1
  have h₂ := (hN (n+1) (by omega)).1.2
  rw [Nat.cast_succ] at h₂
  have h₃ := F.strict.monotone (clock_mono hs hl)
  have h₄ := F.strict.monotone (clock_mono (hs.trans_le hl) hu.le)
  unfold error
  rw [hc,Int.cast_add,abs_le]
  have h₀ : 2*ε = b-a := by unfold ε; ring
  constructor
  · linarith only [h₀,h₂,h₄,(abs_le.mp he).2]
  · linarith only [h₀,h₁,h₃,(abs_le.mp he).1]

lemma Phase.at_date (hh : Phase S p F c a) (hp : p ∈ S.oscillatory) (d : ℝ) :
    ∃ c' : ℤ, Upper F (count S d (S.stateAt d p)) c' a := by
  obtain ⟨z,hz⟩ := offset hp d
  exact ⟨c+z,hh.translated hp.1 hz⟩

end ThreeBody.SitnikovSize.CountTrack

import ThreeBody.SitnikovSize.CountTrackOffset

/-!
When an end has positive lower occupation, each late flight on the
other side ends before a fixed multiple of its starting time. The
two crossings straddling this flight merge in the double logarithm.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight

variable {S : System} {d : ℝ} {x : ℝ × ℝ} {p : Start}

lemma paired (hr : All S p) (hb : Biased S p) :
    ∃ η > 0, ∀ᶠ n in atTop, ¬Even n →
      η * arrival S p (n+1) ≤ arrival S p n := by
  obtain ⟨H,hH,V,_,η,hη,h⟩ := hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro hodd
  have hh : occupation (sector S p 1 H V) (arrival S p (n+1)) ≤
      occupation (sector S p 1 H V) (arrival S p n) := by
    by_contra! hcon
    obtain ⟨t,ht,ht'⟩ := Tracking.find_event hcon
    obtain ⟨z,hz,he⟩ := TrackCost.sign_on_flight hr ht'
    rw [show (-1:ℝ)^n = -1 from (Nat.not_even_iff_odd.mp hodd).neg_one_pow] at he
    linarith only [ht.1,hH,hz,he]
  exact (hN (n+1) (by omega)).trans (hh.trans (Tracking.occupation_le _ (arrival_nonneg hr n)))

theorem paired_obstruction (F : Request) (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d)
    (hv : visits S d x) (c : ℝ) : Lower F (count S d x) c 1 := by
  obtain ⟨p,hp,rfl⟩ := positive_launch hx
  have hr : All S p := hp.1
  obtain ⟨z,hz⟩ := offset hp d
  obtain ⟨η,hη,h⟩ := paired hr (visits_bias hr hv)
  let a := p.1.1-d
  let σ := spacing S
  have hσ : 0 < σ := spacing_pos S
  let C := 1+2/η
  have hC : 0 < C := by unfold C; positivity
  intro ε hε
  by_contra hf
  have hf' : ∀ᶠ T in atTop, error F (count S d (S.stateAt d p)) c T ≤ ε :=
    (not_frequently.mp hf).mono fun _ ht => not_lt.mp ht
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hf'.and (F.small_scale hC (sub_pos.mpr hε)))
  let B' := max (max B 0) (max a (σ/2-a))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and
    (hr.arrival_large.eventually (eventually_ge_atTop (B'+σ/2-a))))
  let n := 2*N
  have htoo := hN (n+1) (by unfold n; omega)
  have hn := htoo.1 (by simp [n])
  let s := a + arrival S p (n+1)-σ/2
  let t := a + arrival S p (n+1+1)
  have hsb : B' ≤ s := by unfold s; linarith only [htoo.2]
  have hs₀ := (le_max_right B 0).trans ((le_max_left _ _).trans hsb)
  have hst : s ≤ t :=
    (sub_le_self _ (half_pos hσ).le).trans (add_le_add_right
      (arrival_mono hr (Nat.le_succ (n+1))) a)
  have ht : t ≤ C*s := by
    have ha := (le_max_left a _).trans ((le_max_right _ _).trans hsb)
    have h₀ := (le_max_right _ (σ/2-a)).trans ((le_max_right _ _).trans hsb)
    have he : arrival S p (n+1) ≤ 2*s := by
      unfold s at h₀ ⊢
      linarith only [h₀]
    have hu : arrival S p (n+1+1) ≤ 2/η*s := by
      rw [div_mul_eq_mul_div,le_div_iff₀' hη]
      exact hn.trans he
    unfold t C
    rw [add_mul,one_mul]
    exact add_le_add ha hu
  have hs : B ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hsb)
  have h₁ := (hB s hs).2 t hst ht
  have h₂ := (abs_le.mp (hB s hs).1).1
  have h₃ := (abs_le.mp (hB t (hs.trans hst)).1).2
  have h₄ : a+arrival S p n ≤ s := by
    unfold s
    rw [arrival_step hr]
    linarith only [show σ ≤ returnTime S.Z (S.land^[n] p) from spacing_le (hr n),hσ]
  have h₅ := hz s n hs₀ h₄ (sub_lt_self _ (half_pos hσ))
  have h₆ := hz t (n+1+1) (hs₀.trans hst) le_rfl
    (add_lt_add_right (hr.arrival_strict (Nat.lt_succ_self _)) _)
  rw [h₅] at h₂
  rw [h₆,Nat.cast_succ,Nat.cast_succ] at h₃
  linarith only [h₁,h₂,h₃,hε]

end ThreeBody.SitnikovSize.CountTrack

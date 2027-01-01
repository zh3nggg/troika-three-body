import ThreeBody.SitnikovSize.RareFlightGauge
import ThreeBody.SitnikovSize.RareFlightDimension
import ThreeBody.SitnikovSize.TrackingTarget

/-!
A quantitative upper bound for the lower asymptotic number of crossings
per double logarithm of elapsed physical time. The biased version uses
positive occupation of one specified end along all late crossing dates.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking

variable {S : System} {p : Start} {D : ℕ} {l L : ℝ}

lemma pair_contradiction {f : ℕ → ℝ} (hl : 0 ≤ l) (hL : 0 < L) (hh : l*L < 2)
    (hu : ∀ u : ℝ, l < u → ∃ᶠ n : ℕ in atTop, (n:ℝ) ≤ u*f n)
    (hs : ∀ᶠ n in atTop, f (n+2) ≤ f n+L) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  let A := max (2*f N) (2*f (N+1))
  have hb (j : ℕ) :
      2*f (N+j) ≤ A+(j:ℝ)*L ∧ 2*f (N+(j+1)) ≤ A+((j:ℝ)+1)*L := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,add_zero,zero_mul,add_zero,zero_add,zero_add,one_mul]
      exact ⟨le_max_left _ _,(le_max_right _ _).trans (le_add_of_nonneg_right hL.le)⟩
    | succ j ih =>
      rw [Nat.cast_succ,← Nat.add_assoc N j 2]
      exact ⟨ih.2,by linarith only [ih.1,hN (N+j) (Nat.le_add_right _ _)]⟩
  have hh' : l < 2/L := (lt_div_iff₀ hL).mpr hh
  obtain ⟨u,hlu,hu'⟩ := exists_between hh'
  have hu₀ := hl.trans_lt hlu
  have ha := sub_pos.mpr ((lt_div_iff₀ hL).mp hu')
  have ht : Tendsto (fun n : ℕ => (2-u*L)*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hn',hn''⟩ := ((hu u hlu).and_eventually
    ((eventually_ge_atTop N).and (ht.eventually (eventually_gt_atTop (u*A))))).exists
  have h₁ := (hb (n-N)).1
  rw [Nat.add_sub_of_le hn',Nat.cast_sub hn'] at h₁
  have h₂ : 2*f n ≤ A+n*L := by
    linarith only [h₁,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hL.le]
  linarith only [hn,hn'',mul_le_mul_of_nonneg_left h₂ hu₀.le]

lemma All.frequency (hp : All S p) (hs : Sparse S l p) (hl : 0 ≤ l)
    (u : ℝ) (hu : l < u) : ∃ᶠ n : ℕ in atTop, (n:ℝ) ≤ u*gauge (growth S p n) := by
  refine (hs u hu).mono fun n hn => hn.trans (mul_le_mul_of_nonneg_left ?_ (hl.trans hu.le))
  exact gauge_mono (arrival_nonneg hp _) (by
    linarith only [hp.growth_ge n,Nat.cast_nonneg (α := ℝ) n])

lemma All.fast_of_sparse (hp : All S p) (hs : Sparse S l p) (hl : 0 ≤ l)
    (hD : l*exponent D < 1) : p ∈ fast S D := by
  by_contra hf
  apply pair_contradiction (f := fun n => gauge (growth S p n)) hl
    (add_pos (exponent_pos D) (exponent_pos D)) (by linarith only [hD]) (hp.frequency hs hl)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hp.no_leap hf)
  filter_upwards [eventually_ge_atTop N] with n hn
  linarith only [hN n hn,hN (n+1) (by omega)]

def Biased (S : System) (p : Start) :=
  ∃ H > 0, ∃ V > 0, ∃ η > 0, ∀ᶠ n in atTop,
    η*arrival S p n ≤ occupation (sector S p 1 H V) (arrival S p n)

lemma All.odd_step (hp : All S p) (hb : Biased S p) :
    ∀ᶠ n in atTop, ¬Even n →
      gauge (growth S p (n+1)) ≤ gauge (growth S p n)+Real.log 4 := by
  obtain ⟨H,hH,V,_,η,hη,h⟩ := hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N,hp.step (C := 1+1/η) 1] with n hn hs
  intro hodd
  have hh : occupation (sector S p 1 H V) (arrival S p (n+1)) ≤
      occupation (sector S p 1 H V) (arrival S p n) := by
    by_contra! hcon
    obtain ⟨t,ht,ht'⟩ := find_event hcon
    obtain ⟨z,hz,he⟩ := TrackCost.sign_on_flight hp ht'
    rw [show (-1:ℝ)^n = -1 from (Nat.not_even_iff_odd.mp hodd).neg_one_pow] at he
    linarith only [ht.1,hH,hz,he]
  have h₀ := arrival_nonneg hp n
  have h₁ := (hN (n+1) (by omega)).trans (hh.trans (occupation_le _ h₀))
  rw [arrival_step hp] at h₁
  have h₂ : flight S p n ≤ growth S p n/η := by
    rw [le_div_iff₀ hη]
    unfold flight
    linarith only [h₁,hp.growth_ge n,Nat.cast_nonneg (α := ℝ) n,mul_nonneg hη.le h₀]
  have h₃ : 1+flight S p n ≤ (1+1/η)*growth S p n^1 := by
    rw [pow_one,add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [h₂,hp.growth_one n]
  simpa only [Nat.cast_one,show (2:ℝ)*1+2=4 by norm_num] using hs h₃

lemma All.fast_of_bias (hp : All S p) (hs : Sparse S l p) (hl : 0 ≤ l) (hb : Biased S p)
    (hD : l*(exponent D+Real.log 4) < 2) : p ∈ fast S D := by
  by_contra hf
  apply pair_contradiction (f := fun n => gauge (growth S p n)) hl
    (add_pos (exponent_pos D) (Real.log_pos (by norm_num))) hD (hp.frequency hs hl)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hp.no_leap hf).and (hp.odd_step hb))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h₁ := hN n hn
  have h₂ := hN (n+1) (by omega)
  by_cases h : Even n
  · have hh : ¬ Even (n+1) := by rwa [Nat.even_add_one,not_not]
    linarith only [h₁.1,h₂.2 hh]
  · linarith only [h₁.2 h,h₂.1]

end ThreeBody.SitnikovSize.RareFlight

import ThreeBody.SitnikovSize.RareFlightSpacing
import ThreeBody.SitnikovSize.RareFlightCounting

/-!
Occupation at an arbitrary observation date. A fixed translation of
the origin changes each occupation by a bounded amount. The stronger
dimension estimate for positive occupation uses only one pair of cutoffs.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking
open scoped ENNReal

def visits (S : System) (d : ℝ) (x : ℝ × ℝ) :=
  ∃ H > 0, ∃ V > 0, ∃ η > 0, ∀ᶠ T in atTop,
    η*T ≤ occupation (region S d x 1 1 H V) T

def thin (S : System) (d : ℝ) :=
  {x | ∃ H > 0, ∃ V > 0, x ∈ rarePlane S d H V}

variable {S : System} {d H V l C : ℝ} {D : ℕ} {p : Start} {x : ℝ × ℝ}

lemma gauge_small (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, C*gauge t ≤ t/4 := by
  filter_upwards [eventually_ge_atTop ((12*C+1)^2)] with t ht
  have ht0 := (sq_nonneg _).trans ht
  let y := √(t+1)
  have hy : 12*C+1 ≤ y := Real.le_sqrt_of_sq_le (by linarith only [ht])
  have hy' : 1 ≤ y := by linarith only [hy,hC]
  have hsq : y^2 = t+1 := Real.sq_sqrt (by positivity)
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hy')
  have h₁ : LogTrack.ell t ≤ 2*y := by
    unfold LogTrack.ell
    rw [← hsq,Real.log_pow,Nat.cast_ofNat]
    linarith only [hlog]
  have h₂ : gauge t ≤ 3*y := by
    have hu := LogTrack.ell_le (zero_le_one.trans (LogTrack.ell_ge ht0))
    unfold gauge
    linarith only [hu,h₁,hy']
  linarith only [mul_le_mul_of_nonneg_left h₂ hC.le,hsq,hy',
    mul_le_mul_of_nonneg_right hy (zero_le_one.trans hy')]

lemma preferred_visits (hp : preferred S d x) : visits S d x := by
  obtain ⟨A,hA,h⟩ := hp 1 one_pos 1 one_pos
  refine ⟨1,one_pos,1,one_pos,1/2,by norm_num,?_⟩
  filter_upwards [h,gauge_small hA,eventually_ge_atTop (0:ℝ)] with T ht hu hT
  linarith only [ht,hu,hT]

lemma visits_bias (hp : All S p) (h : visits S d (S.stateAt d p)) : Biased S p := by
  obtain ⟨H,hH,V,hV,η,hη,hh⟩ := h
  refine ⟨H,hH,V,hV,η/2,by positivity,?_⟩
  refine hp.arrival_large.eventually (p := fun T => η/2*T ≤ occupation (sector S p 1 H V) T) ?_
  filter_upwards [hh,eventually_ge_atTop (4*|d-p.1.1|/η)] with T ht hT
  have he := occ_translated_le (forward_region S d p 1 H V) T
  linarith only [ht,he,(div_le_iff₀ hη).mp hT]

lemma rare_sparse (hp : All S p) (hH : 0 < H) (hV : 0 < V)
    (h : S.stateAt d p ∈ rarePlane S d H V) :
    Sparse S 0 p := by
  let δ := charge S H V
  have hδ : 0 < δ := charge_pos S hH hV
  let E := sector S p 1 H V ∪ sector S p (-1) H V
  let A := region S d (S.stateAt d p) 1 1 H V ∪ region S d (S.stateAt d p) 1 (-1) H V
  have he (t : ℝ) : t ∈ Aᶜ ↔ d-p.1.1+t ∈ Eᶜ := by
    simp only [A,E,mem_compl_iff,mem_union,forward_region]
  intro u hu
  let ε := u*δ/4
  have hε : 0 < ε := by unfold ε; positivity
  apply frequently_atTop.2
  intro N
  obtain ⟨T,ht,⟨n,hn,hl,hr⟩,ht'⟩ := ((h.2 ε hε).and_eventually
    ((hp.bracket (N+1)).and (gauge_growth.eventually
      (eventually_ge_atTop (2*|d-p.1.1|/ε))))).exists
  have h₀ := (arrival_nonneg hp n).trans hl
  have h₁ : (n:ℝ)*δ ≤ occupation Eᶜ T := (hp.loss hV n).trans (occ_mono _ hl)
  have h₂ := (abs_le.mp (occ_translated he T)).1
  have h₃ : occupation Aᶜ T ≤ ε*gauge T := ht
  have h₄ : (n:ℝ)*δ ≤ 2*ε*gauge T := by
    linarith only [h₁,h₂,h₃,(div_le_iff₀ hε).mp ht']
  have h₅ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from by omega)
  refine ⟨n+1,by omega,?_⟩
  rw [Nat.cast_succ]
  apply le_of_mul_le_mul_right _ hδ
  unfold ε at h₄
  linarith only [h₄,mul_le_mul_of_nonneg_right h₅ hδ.le,
    mul_le_mul_of_nonneg_left (gauge_mono h₀ hr.le) (mul_pos hu hδ).le]

lemma thin_sub (S : System) (d : ℝ) : thin S d ⊆ sparsePlane S d 0 := by
  rintro x ⟨H,hH,V,hV,hx⟩
  obtain ⟨p,hp,rfl⟩ := positive_launch hx.1
  exact ⟨p,⟨hp,rare_sparse hp.1 hH hV hx⟩,rfl⟩

theorem sparse_bound (h : S.Symmetric) (hl : 0 ≤ l) (hD : 1 < (D:ℝ))
    (hr : l*exponent D < 1) (d : ℝ) :
    dimH (sparsePlane S d l) ≤ ENNReal.ofReal (1+4/((D:ℝ)-1)) := by
  rw [sparsePlane,dimH_stateAt_eq]
  refine (dimH_mono ?_).trans (fast_bound h hD)
  rintro p ⟨hp,hs⟩
  exact All.fast_of_sparse hp.1 hs hl hr

theorem biased_bound (h : S.Symmetric) (hl : 0 ≤ l) (hD : 1 < (D:ℝ))
    (hr : l*(exponent D+Real.log 4) < 2) (d : ℝ) :
    dimH {x | x ∈ sparsePlane S d l ∧ visits S d x} ≤
      ENNReal.ofReal (1+4/((D:ℝ)-1)) := by
  apply le_trans _ (fast_bound h hD)
  rw [← dimH_stateAt_eq S d]
  apply dimH_mono
  rintro x ⟨⟨p,⟨hp,hs⟩,rfl⟩,hv⟩
  exact ⟨p,All.fast_of_bias hp.1 hs hl (visits_bias hp.1 hv) hr,rfl⟩

theorem zero_bound (h : S.Symmetric) (d : ℝ) : dimH (sparsePlane S d 0) ≤ 1 := by
  rw [sparsePlane,dimH_stateAt_eq]
  apply all_bound h
  rintro D p ⟨hp,hs⟩
  exact All.fast_of_sparse hp.1 hs le_rfl (by simp)

theorem thin_bound (h : S.Symmetric) (d : ℝ) : dimH (thin S d) ≤ 1 :=
  (dimH_mono (thin_sub S d)).trans (zero_bound h d)

end ThreeBody.SitnikovSize.RareFlight

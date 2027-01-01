import ThreeBody.SitnikovSize.RareFlightPhysical

/-!
Comparison of actual missed time and physical crossings. Both constants
are uniform over all oscillatory trajectories. The onset time may
depend on the observed trajectory. No symmetry or coding is required.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking
open scoped ENNReal

def missing (S : System) (d : ℝ) (x : ℝ × ℝ) (H V T : ℝ) :=
  occupation (region S d x 1 1 H V ∪ region S d x 1 (-1) H V)ᶜ T

variable {S : System} {d H V : ℝ} {x : ℝ × ℝ} {p : Start}

lemma All.loss_le (hp : All S p) (hH : 0 < H) (hV : 0 < V) (n : ℕ) :
    occupation (sector S p 1 H V ∪ sector S p (-1) H V)ᶜ (arrival S p n) ≤
      2*discard S H V*n := by
  induction n with
  | zero => simp [arrival_zero,occupation]
  | succ n ih =>
    have he (j : ℕ) := total_time (sectors_disjoint S p hH V)
      (sector_measurable _ _ _ _ _) (sector_measurable _ _ _ _ _) (arrival_nonneg hp j)
    have hh := (he (n+1)).trans (arrival_step hp n)
    have hu := arrival_mono hp (Nat.le_succ n)
    rw [Nat.cast_succ]
    rcases Nat.even_or_odd n with hn|hn
    · have h := occupied_flight hV hp n hn.neg_one_pow H
      linarith only [ih,he n,hh,h,occ_mono (sector S p (-1) H V) hu]
    · have h := occupied_flight hV hp n hn.neg_one_pow H
      linarith only [ih,he n,hh,h,occ_mono (sector S p 1 H V) hu]

lemma shifted_missing (S : System) (d : ℝ) (p : Start) (H V T : ℝ) :
    |missing S d (S.stateAt d p) H V T -
      occupation (sector S p 1 H V ∪ sector S p (-1) H V)ᶜ (T-(p.1.1-d))| ≤ 3*|p.1.1-d| := by
  let E := sector S p 1 H V ∪ sector S p (-1) H V
  let A := region S d (S.stateAt d p) 1 1 H V ∪ region S d (S.stateAt d p) 1 (-1) H V
  have he (t : ℝ) : t ∈ Aᶜ ↔ d-p.1.1+t ∈ Eᶜ := by
    simp only [A,E,mem_compl_iff,mem_union,forward_region]
  have hm : MeasurableSet Eᶜ := ((sector_measurable _ _ _ _ _).union
    (sector_measurable _ _ _ _ _)).compl
  have hh : |occupation Eᶜ T - occupation Eᶜ (T-(p.1.1-d))| ≤ |p.1.1-d| :=
    ((Target.ofSet Eᶜ hm).lip T (T-(p.1.1-d))).trans_eq (by rw [sub_sub_cancel])
  have ht := occ_translated he T
  rw [abs_sub_comm d] at ht
  exact (abs_sub_le (occupation Aᶜ T) (occupation Eᶜ T) _).trans (by
    linarith only [hh,ht])

theorem count_growth (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d) :
    Tendsto (fun T => (count S d x T:ℝ)) atTop atTop := by
  obtain ⟨p,hp,rfl⟩ := positive_launch hx
  have hr : All S p := hp.1
  let x := S.stateAt d p
  let a := p.1.1-d
  let C := (crossings S d x a 0).ncard
  have ht : Tendsto (fun t : ℝ => t-a) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+a)] with t h
    linarith only [h]
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,hN⟩ := exists_nat_ge (b+C)
  filter_upwards [ht.eventually (hr.bracket N)] with T h
  obtain ⟨n,hn,hl,hu⟩ := h
  have he : (crossings S d x a T).ncard = n := hr.count_from_launch d
    (by change a+_ ≤ _; linarith only [hl]) (by change _ < a+_; linarith only [hu])
  have hc : N ≤ count S d x T+C := hn.trans (by
    rw [← he]
    exact crossings_compare (osc_state hp d) a 0 T)
  have hc' : (N:ℝ) ≤ (count S d x T:ℝ)+(C:ℝ) := by exact_mod_cast hc
  change b ≤ (count S d x T:ℝ)
  linarith only [hc',hN]

theorem missing_count (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d)
    (hH : 0 < H) (hV : 0 < V) :
    ∀ᶠ T : ℝ in atTop,
      charge S H V/2 * count S d x T ≤ missing S d x H V T ∧
      missing S d x H V T ≤ 3*discard S H V * count S d x T := by
  have hg := count_growth hx
  obtain ⟨p,hp,rfl⟩ := positive_launch hx
  have hr : All S p := hp.1
  let x := S.stateAt d p
  let a := p.1.1-d
  let C := (crossings S d x a 0).ncard
  let B := (crossings S d x 0 a).ncard
  let δ := charge S H V
  let D := discard S H V
  have hδ : 0 < δ := charge_pos S hH hV
  have hD : 0 < D := discard_pos S H V
  have ht : Tendsto (fun t : ℝ => t-a) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+a)] with t h
    linarith only [h]
  filter_upwards [ht.eventually (hr.bracket 0),
    hg.eventually (eventually_ge_atTop ((6*|a|+2*δ*B)/δ)),
    hg.eventually (eventually_ge_atTop ((3*|a|+2*D*(C+1))/D))] with T hh h₁ h₂
  obtain ⟨n,_,hl,hu⟩ := hh
  have he : (crossings S d x a T).ncard = n := hr.count_from_launch d
    (by change a+_ ≤ _; linarith only [hl]) (by change _ < a+_; linarith only [hu])
  have hc : n ≤ count S d x T+C := by rw [← he]; exact crossings_compare hx a 0 T
  have hb : count S d x T ≤ n+B := by rw [← he]; exact crossings_compare hx 0 a T
  have hc' : (n:ℝ) ≤ (count S d x T:ℝ)+(C:ℝ) := by exact_mod_cast hc
  have hb' : (count S d x T:ℝ) ≤ (n:ℝ)+(B:ℝ) := by exact_mod_cast hb
  have ha := abs_le.mp (shifted_missing S d p H V T)
  have h₃ := (hr.loss (H := H) hV n).trans (occ_mono _ hl)
  have h₄ := (occ_mono _ hu.le).trans (hr.loss_le hH hV (n+1))
  rw [Nat.cast_succ] at h₄
  change δ/2 * count S d x T ≤ missing S d x H V T ∧
    missing S d x H V T ≤ 3*D * count S d x T
  constructor
  · linarith only [ha.1,h₃,(div_le_iff₀ hδ).mp h₁,mul_le_mul_of_nonneg_left hb' hδ.le]
  · linarith only [ha.2,h₄,(div_le_iff₀ hD).mp h₂,mul_le_mul_of_nonneg_left hc' hD.le]

end ThreeBody.SitnikovSize.RareFlight

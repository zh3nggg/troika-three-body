import ThreeBody.SitnikovSize.RareFlightOccupation
import Mathlib.Order.Interval.Set.Nat

/-!
Physical zero counts on half-open intervals. All zeros of an
oscillatory motion are transverse. We count each time, independently
of direction, and omit any zero at the observation date.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking

def crossings (S : System) (d : ℝ) (x : ℝ × ℝ) (a b : ℝ) :=
  Ioc a b ∩ {t | (S.state d x t).1 = 0}

def count (S : System) (d : ℝ) (x : ℝ × ℝ) (T : ℝ) : ℕ :=
  (crossings S d x 0 T).ncard

variable {S : System} {d a b T : ℝ} {x : ℝ × ℝ} {p : Start} {n m : ℕ}

lemma crossings_finite (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d) (a b : ℝ) :
    (crossings S d x a b).Finite := by
  let z := fun t => (S.state d x t).1
  let A := Icc a b ∩ {t | z t = 0}
  have hz : Continuous z := (S.motion_state d x).continuous_z
  have ha : IsCompact A := isCompact_Icc.inter_right (isClosed_eq hz continuous_const)
  refine (ha.finite ?_).subset (inter_subset_inter Ioc_subset_Icc_self (Subset.refl _))
  apply isDiscrete_iff_nhdsNE.mpr
  intro t ht
  have hv : (S.state d x t).2 ≠ 0 := by
    intro he
    obtain ⟨s,_,hs⟩ := (mem_Oscillatory_iff.mp hx).1 0 0
    have hh := (motion_unique (S.motion_state d x) (S.motion_const_zero d) (r := t) ht.2 he s).1
    rw [hh,abs_zero] at hs
    exact lt_irrefl _ hs
  rw [inf_principal_eq_bot]
  have hd : HasDerivAt z (S.state d x t).2 t := (S.motion_state d x).dz t
  filter_upwards [hd.tendsto_slope.eventually (eventually_ne_nhds hv)] with u hu
  intro hu'
  have hu₀ : z u = 0 := hu'.2
  have ht₀ : z t = 0 := ht.2
  exact hu (by simp [slope_def_field,hu₀,ht₀])

lemma crossings_compare (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d) (a b T : ℝ) :
    (crossings S d x a T).ncard ≤
    (crossings S d x b T).ncard + (crossings S d x a b).ncard := by
  apply le_trans _ (Set.ncard_union_le _ _)
  apply Set.ncard_le_ncard _ ((crossings_finite hx b T).union (crossings_finite hx a b))
  intro t ht
  rcases le_or_gt t b with h|h
  · exact Or.inr ⟨⟨ht.1.1,h⟩,ht.2⟩
  · exact Or.inl ⟨⟨h,ht.1.2⟩,ht.2⟩

lemma All.arrival_strict (hp : All S p) : StrictMono (arrival S p) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [arrival_step hp]
  exact lt_add_of_pos_right _ (S.launch.spec (hp k)).1

lemma All.launch_zero (hp : All S p) (j : ℕ) : S.Z p (arrival S p j) = 0 := by
  have hh := Z_iterate hp j 0
  simpa only [arrival,add_zero,Z_zero,mul_zero] using hh

lemma All.zero_mem (hp : All S p) {s : ℝ} (hs : 0 ≤ s)
    (hu : s < arrival S p (n+1)) (hz : S.Z p s = 0) : ∃ j ≤ n, s = arrival S p j := by
  have hex : ∃ j : ℕ, s < arrival S p (j+1) := ⟨n,hu⟩
  let j := Nat.find hex
  have hj : s < arrival S p (j+1) := Nat.find_spec hex
  have hl : arrival S p j ≤ s := by
    by_cases hj' : 0 < j
    · have h' : ¬ s < arrival S p (j-1+1) := Nat.find_min hex (show j-1 < j by omega)
      rwa [Nat.sub_add_cancel hj',not_lt] at h'
    · simpa only [show j = 0 by omega,arrival_zero] using hs
  refine ⟨j,Nat.find_min' hex hu,?_⟩
  by_contra he
  rw [arrival_step hp] at hj
  have h₀ : 0 < S.Z (S.land^[j] p) (s-arrival S p j) :=
    (S.launch.spec (hp j)).2.2.1 _ ⟨sub_pos.mpr (hl.lt_of_ne (Ne.symm he)),by linarith only [hj]⟩
  have hh : S.Z p (arrival S p j+(s-arrival S p j)) =
      (-1)^j*S.Z (S.land^[j] p) (s-arrival S p j) := Z_iterate hp j _
  rw [add_sub_cancel,hz] at hh
  exact (mul_ne_zero (by simp) h₀.ne') hh.symm

lemma All.count_from_launch (hp : All S p) (d : ℝ)
    (hl : p.1.1-d+arrival S p n ≤ T) (hu : T < p.1.1-d+arrival S p (n+1)) :
    (crossings S d (S.stateAt d p) (p.1.1-d) T).ncard = n := by
  let a := p.1.1-d
  let t (j : ℕ) := a+arrival S p j
  have hv : StrictMono t := fun i j h => add_lt_add_right (hp.arrival_strict h) a
  have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
  have he (r : ℝ) : (S.state d (S.stateAt d p) r).1 = 0 ↔ S.Z p (r-a) = 0 := by
    have hh := abs_state_of_trace hx r
    rw [show d-p.1.1+r = r-a by unfold a; ring] at hh
    exact abs_eq_zero.symm.trans ((iff_of_eq (congrArg (· = 0) hh.symm)).trans abs_eq_zero)
  have hc : crossings S d (S.stateAt d p) a T = t '' Ioc 0 n := by
    ext r
    constructor
    · rintro ⟨⟨hr,ht⟩,hz⟩
      obtain ⟨j,hj,hj'⟩ := hp.zero_mem (n := n) (sub_nonneg.mpr hr.le)
        (by unfold a; linarith only [ht,hu]) ((he r).mp hz)
      have hj₀ : 0 < j := by
        by_contra! h
        rw [show j = 0 by omega,arrival_zero] at hj'
        linarith only [hr,hj']
      exact ⟨j,⟨hj₀,hj⟩,by unfold t; linarith only [hj']⟩
    · rintro ⟨j,hj,rfl⟩
      have hh := hv hj.1
      have h₀ : t 0 = a := by simp [t,arrival_zero]
      rw [h₀] at hh
      refine ⟨⟨hh,(hv.monotone hj.2).trans hl⟩,(he _).mpr ?_⟩
      simpa only [t,add_sub_cancel_left] using hp.launch_zero j
  rw [hc,Set.ncard_image_of_injective _ hv.injective]
  simp

end ThreeBody.SitnikovSize.RareFlight

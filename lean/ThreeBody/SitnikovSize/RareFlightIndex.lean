import ThreeBody.SitnikovSize.RareFlightGrowth

/-!
The cover uses three integer labels, recording the return index, a
unit interval of absolute dates and the scaled difference z-v.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour

def mesh (D k : ℕ) := ((k:ℝ)+1)^D

lemma mesh_one (D k : ℕ) : 1 ≤ mesh D k := one_le_pow₀ (by simp)

lemma mesh_pos (D k : ℕ) : 0 < mesh D k := zero_lt_one.trans_le (mesh_one D k)

abbrev Label (J K D k : ℕ) :=
  Fin (k+1) × Fin (J*(k+1)) × Fin (K*(k+1)^D)

lemma label_card (J K D k : ℕ) :
    Fintype.card (Label J K D k) = J*K*(k+1)^(D+2) := by
  simp only [Label,Fintype.card_prod,Fintype.card_fin,pow_add]
  ring

def date (S : System) (B : ℝ) (j : ℕ) := j-B+delay S+1

def Tile (S : System) (B : ℝ) (D k n j l : ℕ) (p : Start) : Prop :=
  let q := S.land^[n] p
  let d := date S B j
  let X := mesh D k
  All S p ∧ |p.1.1| ≤ B ∧ growth S p n ≤ 2*((k:ℝ)+1) ∧ Aligned S d q ∧
    High S d (probe S X) (1/X) (S.stateAt d q) ∧
    (coord (S.stateAt d q)+spread S)*X ∈ Ico (l:ℝ) (l+1)

def cover (S : System) (B : ℝ) (J K D k : ℕ) (u : Label J K D k) : Set (ℝ × ℝ) :=
  S.stateAt 0 '' {p | Tile S B D k u.1 u.2.1 u.2.2 p}

def leap (S : System) (D : ℕ) (p : Start) (n : ℕ) : Prop :=
  threshold S * (2*growth S p n)^(3*D) ≤ flight S p n

def fast (S : System) (D : ℕ) : Set Start :=
  {p | All S p ∧ ∃ᶠ n in atTop, leap S D p n}

variable {S : System} {B : ℝ} {D J K k n j l : ℕ} {p q : Start}

lemma coord_same {x y X M : ℝ} (hX : 0 < X)
    (hx : (x+M)*X ∈ Ico (l:ℝ) (l+1)) (hy : (y+M)*X ∈ Ico (l:ℝ) (l+1)) :
    |x-y| ≤ 1/X := by
  rw [le_div_iff₀ hX,← abs_of_pos hX,← abs_mul,abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

lemma Tile.close (h : S.Symmetric) (hp : Tile S B D k n j l p)
    (hq : Tile S B D k n j l q) :
    distance S 0 p q ≤ distortion S B * (((k:ℝ)+1)/mesh D k) := by
  obtain ⟨hr,ha,hg,hd,hh,hu⟩ := hp
  obtain ⟨hr',_,_,_,hh',hu'⟩ := hq
  exact group_bound h (mesh_one D k) hr hr' ha hg hd (hh.close hh'
    (probe_pos _ _).le (coord_same (mesh_pos D k) hu hu'))

lemma integer_tag {x : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : x < N) :
    ∃ i : Fin N, x ∈ Ico (i.val:ℝ) (i.val+1) :=
  ⟨⟨⌊x⌋₊,(Nat.floor_lt hx).mpr hN⟩,Nat.floor_le hx,Nat.lt_floor_add_one x⟩

lemma date_tag (hp : All S p) (ha : |p.1.1| ≤ B) (hJ : 2*B+2 ≤ J)
    (hg : growth S p n < (k:ℝ)+1) :
    ∃ j : Fin (J*(k+1)), Aligned S (date S B j) (S.land^[n] p) := by
  let T := (S.land^[n] p).1.1
  have he : T = p.1.1 + arrival S p n := by unfold T arrival; ring
  have h₀ : 0 ≤ T+B := by linarith only [he,(abs_le.mp ha).1,arrival_nonneg hp n]
  have hB := (abs_nonneg _).trans ha
  have hu : T+B < ↑(J*(k+1):ℕ) := by
    push_cast
    linarith only [he,(abs_le.mp ha).2,hg,hp.growth_ge n,
      mul_le_mul_of_nonneg_right hJ (show 0 ≤ (k:ℝ)+1 by positivity),
      Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) k,
      mul_nonneg hB (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨j,hj,hj'⟩ := integer_tag h₀ hu
  refine ⟨j,?_⟩
  change delay S ≤ (j.val:ℝ)-B+delay S+1-T ∧ (j.val:ℝ)-B+delay S+1-T ≤ delay S+1
  constructor <;> linarith only [hj,hj']

lemma coord_tag (hp : Returns S.Z q) (ha : Aligned S (date S B j) q) (hK : 2*spread S < K) :
    ∃ l : Fin (K*(k+1)^D), (coord (S.stateAt (date S B j) q)+spread S)*mesh D k ∈
      Ico (l.val:ℝ) (l.val+1) := by
  have hh := abs_le.mp (aligned_bound hp ha)
  have hX := mesh_pos D k
  apply integer_tag
  · exact mul_nonneg (by linarith only [hh.1]) hX.le
  · push_cast
    change _ < (K:ℝ)*mesh D k
    exact mul_lt_mul_of_pos_right (by linarith only [hh.2,hK]) hX

lemma leap_tile (hp : All S p) (ha : |p.1.1| ≤ B) (hJ : 2*B+2 ≤ J)
    (hK : 2*spread S < K) (hn : leap S D p n) :
    ∃ k ≥ n, ∃ u : Label J K D k, S.stateAt 0 p ∈ cover S B J K D k u := by
  let k := ⌊growth S p n⌋₊
  have hg : growth S p n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hge : 2 ≤ growth S p n := hp.growth_two n
  have hk : n ≤ k := Nat.le_floor (by linarith only [hp.growth_ge n,arrival_nonneg hp n])
  have hg' : (k:ℝ)+1 ≤ 2*growth S p n := by
    have hu : (k:ℝ) ≤ growth S p n := Nat.floor_le (by linarith only [hge])
    linarith only [hu,hge]
  have ht : threshold S * (mesh D k)^3 ≤ returnTime S.Z (S.land^[n] p) := by
    unfold mesh
    rw [← pow_mul,mul_comm D]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg' _)
      (threshold_pos S).le).trans hn
  obtain ⟨j,hj⟩ := date_tag hp ha hJ hg
  obtain ⟨l,hl⟩ := coord_tag (D := D) (k := k) (hp n) hj hK
  refine ⟨k,hk,(⟨n,Nat.lt_succ_of_le hk⟩,j,l),p,?_,rfl⟩
  exact ⟨hp,ha,by linarith only [hg,hge],hj,aligned_high (hp n) hj (mesh_one D k) ht,hl⟩

end ThreeBody.SitnikovSize.RareFlight

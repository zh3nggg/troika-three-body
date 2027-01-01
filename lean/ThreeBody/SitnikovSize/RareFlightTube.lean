import ThreeBody.SitnikovSize.RareFlightSlope

/-!
Physical states on long flights can be covered at scale 1/X with
O(X) intervals of a single scalar coordinate. All flights in a unit
interval of absolute launch dates use the same observation date.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour

def delay (S : System) := discard S (S.M+1) 1+1
def probe (S : System) (X : ℝ) := discard S (S.M+1) (1/X)
def cap (S : System) := (6*(S.M+3)+13)^2+(S.M+3)
def slope (S : System) := π*√(cap S * √(cap S))
def threshold (S : System) := 2*delay S+1+2*slope S

lemma delay_pos (S : System) : 0 < delay S := add_pos (discard_pos _ _ _) one_pos

lemma probe_pos (S : System) (X : ℝ) : 0 < probe S X := discard_pos _ _ _

lemma slope_pos (S : System) : 0 < slope S := by
  have := S.M_pos
  unfold slope cap
  positivity

lemma threshold_pos (S : System) : 0 < threshold S := by
  have := delay_pos S
  have := slope_pos S
  unfold threshold
  positivity

lemma root_bound {x y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) (h : x ≤ y*t^2) :
    √x ≤ √y*t := by
  apply le_trans (Real.sqrt_le_sqrt h)
  rw [Real.sqrt_mul hy,Real.sqrt_sq ht]

lemma probe_bound (S : System) {X : ℝ} (hx : 1 ≤ X) :
    probe S X ≤ slope S * X^3 := by
  let A := enlarged S (S.M+1) (1/X)
  have hM := S.M_pos
  have hA := A.M_pos
  have hX := zero_lt_one.trans_le hx
  have h₂ : 1 ≤ X^2 := one_le_pow₀ hx
  have h₁ : A.M ≤ (S.M+3)*X^2 := by
    change max S.M (max (S.M+1) (2/(1/X)^2)) ≤ _
    have hh : 2/(1/X)^2 = 2*X^2 := by field_simp
    rw [hh]
    have hm := le_mul_of_one_le_right (show 0 ≤ S.M+3 by positivity) h₂
    exact max_le (by linarith only [hm]) (max_le (by linarith only [hm])
      (by linarith only [mul_nonneg hM.le (sq_nonneg X),h₂]))
  have h₃ : ceiling A ≤ (6*(S.M+3)+13)*X^2 := by
    unfold ceiling cut
    linarith only [h₁,h₂]
  let Z := ceiling A ^ 2 + A.M
  have h₄ : Z ≤ cap S * (X^2)^2 := by
    have hh : 0 ≤ ceiling A := by unfold ceiling cut; positivity
    have h₅ := pow_le_pow_left₀ hh h₃ 2
    have h₆ := mul_le_mul_of_nonneg_left (le_self_pow₀ h₂ (by decide : (2:ℕ) ≠ 0))
      (show 0 ≤ S.M+3 by positivity)
    unfold Z cap
    linarith only [h₁,h₅,h₆]
  have hc : 0 < cap S := by unfold cap; positivity
  have h₇ := root_bound hc.le (sq_nonneg _) h₄
  have h₈ : Z*√Z ≤ cap S*√(cap S)*(X^3)^2 := by
    apply le_trans (mul_le_mul h₄ h₇ (Real.sqrt_nonneg _) (by positivity))
    exact le_of_eq (by ring)
  change π*√(Z*√Z) ≤ π*√(cap S*√(cap S))*X^3
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (root_bound (by positivity) (by positivity) h₈) Real.pi_pos.le

variable {S : System} {p q : Start} {d X : ℝ}

def Aligned (S : System) (d : ℝ) (p : Start) :=
  delay S ≤ d-p.1.1 ∧ d-p.1.1 ≤ delay S+1

lemma aligned_high (hp : Returns S.Z p) (hd : Aligned S d p) (hx : 1 ≤ X)
    (ht : threshold S * X^3 ≤ returnTime S.Z p) :
    High S d (probe S X) (1/X) (S.stateAt d p) := by
  have hX := zero_lt_one.trans_le hx
  have h₁ : 2*delay S+1+2*probe S X ≤ returnTime S.Z p := by
    have h₂ := le_mul_of_one_le_right (show 0 ≤ 2*delay S+1 from by
      have := delay_pos S; positivity) (one_le_pow₀ hx (n := 3))
    unfold threshold at ht
    linarith only [h₂,ht,probe_bound S hx]
  have hh (t : ℝ) : S.state d (S.stateAt d p) t =
      (S.Z p (d-p.1.1+t),S.W p (d-p.1.1+t)) := by
    simpa only [add_sub_cancel_left,show d+t-p.1.1=d-p.1.1+t by ring] using
      section_state S d (d+t) p
  constructor
  · intro t h
    rw [hh]
    have hl := hd.1
    have hu := hd.2
    unfold delay at hl hu h₁
    exact (inside_flight (H := S.M+1) (V := 1) (by norm_num) hp
      (r := d-p.1.1+t) (by linarith only [hl,h.1])
      (by linarith only [h₁,hu,h.2,probe_pos S X])).1.le
  · rw [hh]
    exact (inside_flight (H := S.M+1) (V := 1/X) (by positivity) hp
      (r := d-p.1.1+probe S X) (by
        change probe S X < _
        linarith only [hd.1,delay_pos S]) (by
        change _ ≤ returnTime S.Z p-probe S X
        linarith only [h₁,hd.2,delay_pos S])).2.le

def spread (S : System) := (1/√S.m+1+1/S.m*(delay S+1))*(delay S+1)+
  (1/√S.m+1+1/S.m*(delay S+1))

lemma spread_pos (S : System) : 0 < spread S := by
  have := S.m_pos
  have := delay_pos S
  unfold spread
  positivity

lemma aligned_bound (hp : Returns S.Z p) (hd : Aligned S d p) :
    |coord (S.stateAt d p)| ≤ spread S := by
  let t := d-p.1.1
  have h₀ : 0 ≤ t := (delay_pos S).le.trans hd.1
  have h₁ : |t| ≤ delay S+1 := by rw [abs_of_nonneg h₀]; exact hd.2
  have h₂ := (S.motion p).abs_height_sub_le t
  rw [Z_zero,sub_zero,W_zero,abs_of_pos p.2] at h₂
  have hm := S.m_pos
  have h₃ : |S.Z p t| ≤ (1/√S.m+1+1/S.m*(delay S+1))*(delay S+1) :=
    h₂.trans (mul_le_mul (add_le_add (speed_le_of_returns hp)
      (mul_le_mul_of_nonneg_left h₁ (by positivity))) h₁ (abs_nonneg _) (by have := delay_pos S; positivity))
  have h₄ := (S.motion p).abs_speed_sub_le t
  rw [W_zero] at h₄
  have h₅ : |S.W p t| ≤ 1/√S.m+1+1/S.m*(delay S+1) := by
    have hh := abs_sub_le (S.W p t) p.1.2 0
    rw [sub_zero,sub_zero,abs_of_pos p.2] at hh
    linarith only [hh,speed_le_of_returns hp,h₄.trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1/S.m))]
  change |S.Z p t-S.W p t| ≤ _
  exact (abs_sub _ _).trans (add_le_add h₃ h₅)

end ThreeBody.SitnikovSize.RareFlight

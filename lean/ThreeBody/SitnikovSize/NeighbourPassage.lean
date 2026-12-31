import ThreeBody.SitnikovSize.NeighbourDensity
import ThreeBody.SitnikovSize.Decode

/-!
Occupation in a signed sector of the physical phase plane.
The same discarded endpoint length works on every returning flight,
independent of the launch date, the speed and the coding.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real Set ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System

def sector (S : System) (p : Start) (sign H V : ℝ) :=
  {s | H < sign*S.Z p s ∧ |S.W p s| < V}

def arrival (S : System) (p : Start) (i : ℕ) := (S.land^[i] p).1.1 - p.1.1

variable {S : System} {p : Start} {H V : ℝ}

lemma sector_measurable (S : System) (p : Start) (sign H V : ℝ) :
    MeasurableSet (sector S p sign H V) :=
  ((isOpen_lt continuous_const (continuous_const.mul (S.motion p).continuous_z)).inter
    (isOpen_lt (S.motion p).continuous_v.abs continuous_const)).measurableSet

lemma sectors_disjoint (S : System) (p : Start) (hH : 0 < H) (V : ℝ) :
    Disjoint (sector S p 1 H V) (sector S p (-1) H V) := by
  refine disjoint_left.mpr fun r hr hs => ?_
  linarith only [hr.1,hs.1,hH]

lemma arrival_zero (S : System) (p : Start) : arrival S p 0 = 0 := by simp [arrival]

lemma arrival_step (hr : ∀ i, Returns S.Z (S.land^[i] p)) (i : ℕ) :
    arrival S p (i+1) = arrival S p i + returnTime S.Z (S.land^[i] p) := by
  unfold arrival
  rw [Function.iterate_succ_apply',land_date (hr i)]
  ring

lemma arrival_mono (hr : ∀ i, Returns S.Z (S.land^[i] p)) : Monotone (arrival S p) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [arrival_step hr]
  exact le_add_of_nonneg_right (S.launch.spec (hr i)).1.le

lemma arrival_nonneg (hr : ∀ i, Returns S.Z (S.land^[i] p)) (i : ℕ) :
    0 ≤ arrival S p i := (arrival_zero S p).symm.le.trans (arrival_mono hr (Nat.zero_le i))

lemma velocity_iterate (hr : ∀ i, Returns S.Z (S.land^[i] p)) (i : ℕ) (s : ℝ) :
    S.W p (arrival S p i+s) = (-1)^i * S.W (S.land^[i] p) s := by
  have ha := ((S.motion p).dz (arrival S p i+s)).comp_const_add (arrival S p i) s
  have hb := ((S.motion (S.land^[i] p)).dz s).const_mul ((-1:ℝ)^i)
  have he : (fun r => S.Z p (arrival S p i+r)) =
      (fun r => (-1)^i * S.Z (S.land^[i] p) r) := funext (Z_iterate hr i)
  rw [he] at ha
  exact ha.unique hb

/-- Enlarge the comparison slab. The primary separation function is unchanged. -/
def enlarged (S : System) (H V : ℝ) : System :=
  { S with
    M := max S.M (max H (2/V^2))
    upper := fun t => (S.upper t).trans (le_max_left _ _)}

def discard (S : System) (H V : ℝ) := slabTime (enlarged S H V)

lemma discard_pos (S : System) (H V : ℝ) : 0 < discard S H V := slabTime_pos _

lemma inside_flight (hV : 0 < V) (hr : Returns S.Z p)
    {r : ℝ} (ha : discard S H V < r) (hb : r ≤ returnTime S.Z p - discard S H V) :
    H < S.Z p r ∧ |S.W p r| < V := by
  let A := enlarged S H V
  have hL : 0 < slabTime A := slabTime_pos _
  change slabTime A < r at ha
  change r ≤ returnTime S.Z p - slabTime A at hb
  obtain ⟨_,he,hp,hw⟩ := S.launch.spec hr
  obtain ⟨P⟩ := split_flight (S := A) (S.motion p) (Z_zero S p) (S.launch.pos p)
    (by linarith only [hL,ha,hb]) he hp hw
  have hi : r ∈ Icc P.enter P.leave :=
    ⟨P.early.trans ha.le,by linarith only [P.late,hb]⟩
  have hm : max H (2/V^2) ≤ A.M := le_max_right _ _
  have hx : max H (2/V^2) < S.Z p r - 1 := by
    have hc := (P.inside _ hi).1
    unfold cut at hc
    linarith only [hc,hm,A.M_pos]
  refine ⟨by linarith only [(le_max_left _ _).trans_lt hx],?_⟩
  have hu := (le_max_right _ _).trans_lt hx
  rw [div_lt_iff₀ (pow_pos hV 2)] at hu
  have hz : 0 < S.Z p r-1 := lt_trans (by positivity) ((le_max_right _ _).trans_lt hx)
  have ht : 1 < b (S.Z p r-1) * V := by
    have hsq : 1 < (b (S.Z p r-1) * V)^2 := by rw [mul_pow,b_sq hz]; linarith only [hu]
    nlinarith only [hsq,mul_pos (b_pos hz) hV]
  have hv := P.speed r hi
  rw [abs_mul,abs_of_pos (b_pos hz)] at hv
  exact lt_of_mul_lt_mul_left (hv.trans_lt ht) (b_pos hz).le

lemma occupied_flight (hV : 0 < V) (hr : ∀ i, Returns S.Z (S.land^[i] p))
    (i : ℕ) {sign : ℝ} (hs : (-1:ℝ)^i = sign) (H : ℝ) :
    occupation (sector S p sign H V) (arrival S p i)
      + (returnTime S.Z (S.land^[i] p) - 2*discard S H V) ≤
      occupation (sector S p sign H V) (arrival S p (i+1)) := by
  have hL := discard_pos S H V
  rw [show returnTime S.Z (S.land^[i] p) - 2*discard S H V =
      (arrival S p (i+1) - discard S H V) - (arrival S p i + discard S H V) by
        rw [arrival_step hr]; ring]
  apply occ_step (arrival_nonneg hr i) (arrival_mono hr (Nat.le_succ i))
    (le_add_of_nonneg_right hL.le) (sub_le_self _ hL.le)
  intro r h
  let s := r - arrival S p i
  have he : arrival S p i+s = r := by unfold s; ring
  have h0 := h.2
  rw [arrival_step hr] at h0
  obtain ⟨hz,hw⟩ := inside_flight (H := H) hV (hr i) (r := s)
    (by unfold s; linarith only [h.1]) (by unfold s; linarith only [h0])
  have hj : S.Z p (arrival S p i+s) = (-1)^i * S.Z (S.land^[i] p) s := Z_iterate hr i s
  change H < sign*S.Z p r ∧ |S.W p r| < V
  rw [← he,hj,velocity_iterate hr,← hs,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,
    one_pow,one_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact ⟨hz,hw⟩

end ThreeBody.SitnikovSize.Neighbour

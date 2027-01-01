import ThreeBody.SitnikovSize.TrackingLower

/-!
For balanced tracking the missing time pays for every crossing, and the
error at successive crossings bounds the entire intervening flight.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackCost
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking

variable {S : System} {R W H V a t E : ℝ} {p : Start} {i : ℕ → ℕ}

def err (S : System) (p : Start) (H V t : ℝ) :=
  halfError (sector S p 1 H V) (sector S p (-1) H V) t

lemma no_sector (hV : 0 < V) (hz : S.Z p a = 0)
    (ht : t ∈ Ioc a (a+separation S H V)) :
    t ∈ (sector S p 1 H V ∪ sector S p (-1) H V)ᶜ := by
  have hm := S.m_pos
  have hh : |a-t| ≤ separation S H V := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le)]
    linarith only [ht.2]
  have h₁ := hh.trans (min_le_left _ _)
  have h₂ := hh.trans (min_le_right _ _)
  rw [le_div_iff₀' (by positivity)] at h₂
  have hu := (S.motion_shift (S.motion p) t).abs_height_sub_le (a-t)
  simp only [show t+(a-t) = a by ring,add_zero,hz,zero_sub,abs_neg] at hu
  have hi (hv : |S.W p t| < V) : |S.Z p t| ≤ H := by
    have hc : |S.W p t|+1/S.m*|a-t| ≤ V+1/S.m := by
      linarith only [hv,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1/S.m by positivity)]
    exact hu.trans ((mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans h₂)
  rintro (he|he)
  · linarith only [he.1,(abs_le.mp (hi he.2)).2]
  · linarith only [he.1,(abs_le.mp (hi he.2)).1]

lemma duration (w : Window S R W) (tr : Tracks S R W p i) (j : ℕ) :
    (i j:ℝ)+1 ≤ arrival S p (j+1)-arrival S p j ∧
    arrival S p (j+1)-arrival S p j ≤ (R+W)*((i j:ℝ)+1) := by
  have hw := abs_le.mp (tr j).2
  have hR : 1 ≤ R := by linarith only [w.separated,w.W_nonneg]
  rw [arrival_step (fun n => (tr n).1)]
  constructor
  · linarith only [hw.1,w.separated,w.W_nonneg,
      mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) (i j))]
  · linarith only [hw.2,mul_nonneg w.W_nonneg (Nat.cast_nonneg (α := ℝ) (i j))]

lemma crossing_loss (w : Window S R W) (tr : Tracks S R W p i)
    (hH : 0 < H) (hV : 0 < V) (n : ℕ) :
    (n:ℝ)*separation S H V ≤ 2*err S p H V (arrival S p n) := by
  let A := sector S p 1 H V
  let B := sector S p (-1) H V
  have hr := fun k => (tr k).1
  have hl : (n:ℝ)*separation S H V ≤ occupation (A ∪ B)ᶜ (arrival S p n) := by
    induction n with
    | zero => rw [Nat.cast_zero,zero_mul]; exact occ_nonneg _ _
    | succ n ih =>
      have hz : S.Z p (arrival S p n) = 0 := by
        have h : S.Z p (arrival S p n+0) = (-1)^n*S.Z (S.land^[n] p) 0 :=
          Z_iterate hr n 0
        simpa [Z_zero] using h
      have ht : arrival S p n + separation S H V ≤ arrival S p (n+1) := by
        have hd := min_le_left (1:ℝ) (H/(V+1/S.m))
        unfold separation
        linarith only [hd,(duration w tr n).1,Nat.cast_nonneg (α := ℝ) (i n)]
      have hh := occ_step (arrival_nonneg hr n) (arrival_mono hr (Nat.le_succ n))
        le_rfl ht (fun _ hx => no_sector hV hz hx)
      rw [Nat.cast_succ]
      linarith only [ih,hh]
  have ht := total_time (sectors_disjoint S p hH V) (sector_measurable _ _ _ _ _)
    (sector_measurable _ _ _ _ _) (arrival_nonneg hr n)
  have ha := (abs_le.mp (le_max_left |occupation A (arrival S p n)-arrival S p n/2|
    |occupation B (arrival S p n)-arrival S p n/2|)).1
  have hb := (abs_le.mp (le_max_right |occupation A (arrival S p n)-arrival S p n/2|
    |occupation B (arrival S p n)-arrival S p n/2|)).1
  unfold err halfError
  linarith only [ha,hb,hl,ht]

lemma sign_on_flight (hr : ∀ j, Returns S.Z (S.land^[j] p)) {n : ℕ}
    (ht : t ∈ Ioc (arrival S p n) (arrival S p (n+1))) :
    ∃ z ≥ 0, S.Z p t = (-1)^n*z := by
  let r := t-arrival S p n
  have hr0 : 0 < r := sub_pos.mpr ht.1
  have hr1 : r ≤ returnTime S.Z (S.land^[n] p) := by
    have hh := ht.2
    rw [arrival_step hr] at hh
    unfold r
    linarith only [hh]
  refine ⟨S.Z (S.land^[n] p) r,?_,?_⟩
  · rcases hr1.eq_or_lt with he|he
    · rw [he,(S.launch.spec (hr n)).2.1]
    · exact ((S.launch.spec (hr n)).2.2.1 r ⟨hr0,he⟩).le
  · have hh : S.Z p (arrival S p n+r) = (-1)^n * S.Z (S.land^[n] p) r :=
      Z_iterate hr n r
    rwa [show arrival S p n+r = t by unfold r; ring] at hh

lemma flight_length (hr : ∀ j, Returns S.Z (S.land^[j] p))
    (hH : 0 < H) (n : ℕ) :
    arrival S p (n+1)-arrival S p n ≤
      2*(err S p H V (arrival S p n)+err S p H V (arrival S p (n+1))) := by
  let A := sector S p 1 H V
  let B := sector S p (-1) H V
  let a := arrival S p n
  let b := arrival S p (n+1)
  have hh : occupation A b ≤ occupation A a ∨ occupation B b ≤ occupation B a := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := find_event h.1
    obtain ⟨y,hy,hy'⟩ := find_event h.2
    obtain ⟨u,hu,he⟩ := sign_on_flight hr hx'
    obtain ⟨v,hv,hf⟩ := sign_on_flight hr hy'
    rcases le_total 0 ((-1:ℝ)^n) with hn|hn
    · linarith only [hH,hy.1,hf,mul_nonneg hn hv]
    · linarith only [hH,hx.1,he,mul_nonpos_of_nonpos_of_nonneg hn hu]
  change b-a ≤ 2*(halfError A B a + halfError A B b)
  rcases hh with h|h
  · have ha : |occupation A a-a/2| ≤ halfError A B a := le_max_left _ _
    have hb : |occupation A b-b/2| ≤ halfError A B b := le_max_left _ _
    linarith only [h,(abs_le.mp ha).2,(abs_le.mp hb).1]
  · have ha : |occupation B a-a/2| ≤ halfError A B a := le_max_right _ _
    have hb : |occupation B b-b/2| ≤ halfError A B b := le_max_right _ _
    linarith only [h,(abs_le.mp ha).2,(abs_le.mp hb).1]

end ThreeBody.SitnikovSize.TrackCost

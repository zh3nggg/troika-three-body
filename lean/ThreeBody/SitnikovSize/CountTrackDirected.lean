import ThreeBody.SitnikovSize.CountTrackPad

/-!
Sign choices and the two directions of physical time on a common state.
The zero at the observation date is excluded in both directions.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight

def countIn (S : System) (d : ℝ) (x : ℝ × ℝ) (δ T : ℝ) : ℕ :=
  (Ioc 0 T ∩ {t | (S.state d x (δ*t)).1 = 0}).ncard

def meetsTarget (S : System) (d : ℝ) (x : ℝ × ℝ) (δ a : ℝ) (F : Request) (u : Bool) :=
  Exact F (countIn S d x δ) 0 (half u) ∧
  (u = true → ∀ H > 0, ∀ V > 0, RareDigit.Block.loss (region S d x δ a H V))

def pairedPlane (S : System) (d : ℝ) (a b : ℝ) (F G : Request) (u v : Bool) :=
  {x | x ∈ bothPlane S.c d ∧ meetsTarget S d x 1 a F u ∧ meetsTarget S d x (-1) b G v}

def signOf (b : Bool) : ℝ := if b then -1 else 1

variable {S : System} {d e a b δ : ℝ} {F G : Request} {u v j : Bool}
    {x y : ℝ × ℝ} {p : Start}

lemma matched (hh : absolute S F u e y) (ha : a ≠ 0)
    (hz : ∀ t, (S.state e y t).1 = a*(S.state d x (δ*t)).1)
    (hv : ∀ t, |(S.state e y t).2| = |(S.state d x (δ*t)).2|) :
    meetsTarget S d x δ a F u := by
  have he : count S e y = countIn S d x δ := by
    funext T
    simp [count,crossings,countIn,hz,ha]
  refine ⟨he ▸ hh.1,fun hu H hH V hV => ?_⟩
  have hr : region S e y 1 1 H V = region S d x δ a H V := by
    ext t
    simp only [region,mem_ofPred_eq,one_mul,hz,hv]
  rw [←hr]
  exact hh.2 hu H hH V hV

lemma forward_match (hh : absolute S F u d (oriented j x)) :
    meetsTarget S d x 1 (signOf j) F u := by
  apply matched hh
  · cases j <;> norm_num [signOf]
  · intro t
    cases j <;> simp [signOf,oriented,S.state_neg_state]
  · intro t
    cases j <;> simp [oriented,S.state_neg_state]

lemma reverse_match (h : S.Symmetric)
    (hh : absolute S F u (-d) (oriented j (S.stateAt (-d) (rev p)))) :
    meetsTarget S d (S.stateAt d p) (-1) (-signOf j) F u := by
  apply matched hh
  · cases j <;> norm_num [signOf]
  · intro t
    have he : d-p.1.1 + -t = -(p.1.1-d+t) := by ring
    have ha : -d-(rev p).1.1+t = p.1.1-d+t := by change -d- -p.1.1+t = _; ring
    have hz := (h.Z_rev p (p.1.1-d+t)).1
    rw [←he] at hz
    cases j <;> simp [oriented,signOf,S.state_neg_state,shifted_state,ha,hz]
  · intro t
    have he : d-p.1.1 + -t = -(p.1.1-d+t) := by ring
    have ha : -d-(rev p).1.1+t = p.1.1-d+t := by change -d- -p.1.1+t = _; ring
    have hv := (h.Z_rev p (p.1.1-d+t)).2
    rw [←he] at hv
    cases j <;> simp [oriented,S.state_neg_state,shifted_state,ha,hv]

lemma state_period (h : S.Symmetric) (d : ℝ) (k : ℤ) (x : ℝ × ℝ) :
    S.state (d+2*π*k) x = S.state d x := by
  have hm := S.motion_state d x
  have hm' : Motion S.c (d+2*π*k) (fun t => (S.state d x t).1) (fun t => (S.state d x t).2) := by
    refine ⟨hm.dz,fun t => (hm.dv t).congr_deriv ?_⟩
    rw [show d+2*π*k+t = d+t+2*π*k by ring,h.periodic_int]
  funext t
  simpa using state_eq_of_motion hm' t

lemma paired_period (h : S.Symmetric) (d : ℝ) (k : ℤ) :
    pairedPlane S (d+2*π*k) a b F G u v = pairedPlane S d a b F G u v := by
  ext x
  have hc (δ : ℝ) : countIn S (d+2*π*k) x δ = countIn S d x δ := by
    funext T
    simp only [countIn,state_period h]
  simp only [pairedPlane,mem_ofPred_eq,mem_bothPlane_iff,mem_Oscillatory_iff,
    meetsTarget,hc,region,state_period h]

lemma zero_offset (hp : p ∈ S.oscillatory) (hd : p.1.1 ≤ d)
    (ht : d < p.1.1+returnTime S.Z p) : Offset S d p 0 := by
  have hr : All S p := hp.1
  have he := hr.count_from_launch (n := 0) (T := 0) d
    (by rw [arrival_zero,add_zero]; linarith only [hd])
    (by rw [arrival_step hr,arrival_zero,Function.iterate_zero_apply]; linarith only [ht])
  intro T n hT hl hu
  have hh := split_count (osc_state hp d) (sub_nonpos.mpr hd) hT
  rw [hr.count_from_launch d hl hu,he,zero_add] at hh
  rw [Int.cast_zero,add_zero]
  exact_mod_cast hh.symm

end ThreeBody.SitnikovSize.CountTrack

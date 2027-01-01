import ThreeBody.SitnikovSize.RareFlightGrowth
import ThreeBody.SitnikovSize.RareFlightDefinitions

/-!
Each return costs a fixed positive time outside the two sectors,
including uncoded short flights with arbitrarily small launch speed.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking

def spacing (S : System) := min 1 (S.m*√S.m)

def charge (S : System) (H V : ℝ) := min (spacing S) (separation S H V)

lemma spacing_pos (S : System) : 0 < spacing S := by
  have := S.m_pos
  unfold spacing
  positivity

variable {S : System} {p : Start} {H V : ℝ}

lemma launch_rise (hp : Returns S.Z p) {t : ℝ} (ht : t ∈ Ioo 0 (returnTime S.Z p)) :
    S.Z p t ≤ t*p.1.2 := by
  have h := S.motion p
  have hv := (S.launch.spec hp).2.2.1
  have hh (s : ℝ) (hs : s ∈ Ioo 0 t) : S.W p s ≤ p.1.2 := by
    have hu := h.slowing hs.1.le (fun i hi =>
      (hv i ⟨hi.1,hi.2.trans (hs.2.trans ht.2)⟩).le)
    simpa only [W_zero] using hu
  have hm := mono_of_deriv (f := fun s => s*p.1.2-S.Z p s)
    (f' := fun s => 1*p.1.2-S.W p s) ht.1.le
    ((continuous_id.mul continuous_const).sub h.continuous_z).continuousOn
    (fun s _ => ((hasDerivAt_id' s).mul_const p.1.2).sub (h.dz s))
    (fun s hs => by simpa only [one_mul] using sub_nonneg.mpr (hh s hs))
  rw [zero_mul,Z_zero,sub_zero] at hm
  exact sub_nonneg.mp hm

lemma spacing_le (hp : Returns S.Z p) : spacing S ≤ returnTime S.Z p := by
  by_contra! hcon
  have hu := hcon.trans_le (min_le_left _ _)
  have he := hcon.trans_le (min_le_right _ _)
  obtain ⟨ht,_,_,hv⟩ := S.launch.spec hp
  let c := S.m*√S.m
  let b := p.1.2/c
  have hm := S.m_pos
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := div_pos p.2 hc
  have h := S.motion p
  have hh (t : ℝ) (h₁ : t ∈ Ioo 0 (returnTime S.Z p)) :
      pull (S.c (p.1.1+t)) (S.Z p t) ≤ b := by
    have h₂ : S.Z p t ≤ p.1.2 := (launch_rise hp h₁).trans
      (mul_le_of_le_one_left p.2.le (h₁.2.trans hu).le)
    have h₃ : S.m ≤ S.Z p t ^ 2 + S.c (p.1.1+t) :=
      (S.lower _).trans (le_add_of_nonneg_left (sq_nonneg _))
    exact div_le_div₀ p.2.le h₂ hc
      (mul_le_mul h₃ (Real.sqrt_le_sqrt h₃) (Real.sqrt_nonneg _) (hm.le.trans h₃))
  have h₀ := mono_of_deriv (f := fun s => S.W p s+s*b)
    (f' := fun s => -pull (S.c (p.1.1+s)) (S.Z p s)+1*b) ht.le
    (h.continuous_v.add (continuous_id.mul continuous_const)).continuousOn
    (fun s _ => (h.dv' s).add ((hasDerivAt_id' s).mul_const b))
    (fun s hs => by linarith only [hh s hs])
  rw [W_zero,zero_mul,add_zero] at h₀
  have hb' : c*b = p.1.2 := mul_div_cancel₀ _ hc.ne'
  linarith only [h₀,hv,hb',mul_lt_mul_of_pos_right (show returnTime S.Z p < c from he) hb]

lemma All.arrival_ge (h : All S p) (n : ℕ) :
    (n:ℝ)*spacing S ≤ arrival S p n := by
  induction n with
  | zero => simp [arrival_zero]
  | succ n ih =>
    rw [arrival_step h,Nat.cast_succ]
    linarith only [ih,spacing_le (h n)]

lemma All.arrival_large (h : All S p) : Tendsto (arrival S p) atTop atTop :=
  tendsto_atTop_mono h.arrival_ge (Tendsto.atTop_mul_const (spacing_pos S)
    tendsto_natCast_atTop_atTop)

lemma All.bracket (h : All S p) (N : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ n ≥ N, arrival S p n ≤ T ∧ T < arrival S p (n+1) := by
  filter_upwards [eventually_ge_atTop (arrival S p N)] with T ht
  have hex : ∃ n : ℕ, T < arrival S p (n+1) := by
    obtain ⟨j,hj⟩ := (h.arrival_large.eventually (eventually_gt_atTop T)).exists
    exact ⟨j,hj.trans_le (arrival_mono h (Nat.le_succ j))⟩
  let n := Nat.find hex
  have hu : T < arrival S p (n+1) := Nat.find_spec hex
  have hn : N ≤ n := by
    by_contra! h'
    exact hu.not_ge ((arrival_mono h h').trans ht)
  refine ⟨n,hn,?_,hu⟩
  by_cases hn' : 0 < n
  · have hh : ¬T < arrival S p (n-1+1) := Nat.find_min hex (show n-1 < n from by omega)
    rwa [Nat.sub_add_cancel hn',not_lt] at hh
  · exact (arrival_mono h (show n ≤ N from by omega)).trans ht

lemma charge_pos (S : System) (hH : 0 < H) (hV : 0 < V) :
    0 < charge S H V := lt_min (spacing_pos S) (separation_pos S hH hV)

lemma All.loss (h : All S p) (hV : 0 < V) (n : ℕ) :
    (n:ℝ)*charge S H V ≤
      occupation (sector S p 1 H V ∪ sector S p (-1) H V)ᶜ (arrival S p n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact occ_nonneg _ _
  | succ n ih =>
    have hz : S.Z p (arrival S p n) = 0 := by
      have hh := Z_iterate h n 0
      simpa only [arrival,add_zero,Z_zero,mul_zero] using hh
    have hu : arrival S p n+charge S H V ≤ arrival S p (n+1) := by
      rw [arrival_step h]
      exact add_le_add_right ((min_le_left _ _).trans (spacing_le (h n))) _
    have hh := occ_step (arrival_nonneg h n) (arrival_mono h (Nat.le_succ n)) le_rfl hu
      (fun _ hx => TrackCost.no_sector hV hz ⟨hx.1,hx.2.trans
        (add_le_add_right (min_le_right _ _) _)⟩)
    rw [Nat.cast_succ]
    linarith only [ih,hh]

end ThreeBody.SitnikovSize.RareFlight

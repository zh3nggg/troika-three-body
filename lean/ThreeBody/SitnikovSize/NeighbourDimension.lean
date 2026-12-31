import ThreeBody.SitnikovSize.NeighbourTime
import ThreeBody.SitnikovSize.Local

/-!
Prescribed directed escape statistics on each exact launch date.
The exponent is fixed before the choice of the time proportions.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open scoped ENNReal

/-- At every height and speed cutoff, the relative time in the two far,
slow sectors tends to the given pair of probabilities. -/
def directed (S : System) (θ : ℝ) : Set Start :=
  {p | ∀ H > 0, ∀ V > 0,
    density (sector S p 1 H V) θ ∧ density (sector S p (-1) H V) (1-θ)}

def profileSpeeds (S : System) (t θ : ℝ) : Set ℝ :=
  {v | ∃ hv : 0 < v, S.Oscillatory (start t v hv) ∧ start t v hv ∈ directed S θ}

variable {S : System} {U : Set Start} {p : Start} {R W θ s : ℝ}

lemma guided_orbit (w : Window S R W) {P : ℕ → ℝ} {F : Plan P θ} {x : UnitI}
    (hθ : θ ∈ Icc (0:ℝ) 1) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) :
    p ∈ directed S θ ∩ S.oscillatory := by
  refine ⟨fun _ hH _ hV => guided_density w hp tr hθ hH hV,
    oscillatory_of_tail (n := 1) ?_ ?_⟩
  · intro j hj
    rw [show j = 0 by omega,Function.iterate_zero_apply]
    exact hp
  · rw [Function.iterate_one]
    exact mem_oscillatory_iff.mpr (tracks_oscillatory tr w.R_pos (F.F.unbounded _))

lemma profile_patch (g : S.Gates) (H : S.Symmetric) {K : ℕ}
    (hK : g.threshold+(g.β-g.α) < 2*π*K)
    (w : Window S (2*π*K) (g.β-g.α)) (hs : 0 < s)
    (hθ : θ ∈ Icc (0:ℝ) 1) (F : Plan (fun i => factor w.A i ^ s) θ)
    (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) :
    Nonempty (Patch S (U ∩ directed S θ) p.1.1 s) := by
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus H
  obtain ⟨δ,hδ,M,hM,h⟩ := patch_entry g H hK hp hU T
  choose f hf hdate hr hl hu ht using fun i : UnitI × UnitI => h i.1 (F.F.code i.2)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  have hc := zero_lt_one.trans_le F.F.constant_ge
  refine ⟨⟨δ,hδ,F.F.constant*(L*cost M)^s,by positivity,f,hdate,?_,?_⟩⟩
  · intro i
    have hh := guided_orbit w hθ (hr i) (ht i)
    exact ⟨⟨hf i,hh.1⟩,hh.2⟩
  · intro i j
    have hi := w.inverse_holder hs F.F (ht i) (ht j)
    have hm := hmod _ _ (hr i) (hr j) (hl i) (hl j) M (hu i) (hu j)
    have hm' : truncated (S.land (f i)) (S.land (f j)) ≤
        dist (f i) (f j) * (L*cost M) :=
      hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)
    have hb := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) hm' hs.le) hc.le
    rw [Real.mul_rpow dist_nonneg hB.le] at hb
    exact hi.trans (hb.trans_eq (by ring))

theorem profile_patches (g : S.Gates) (H : S.Symmetric) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ θ ∈ Icc (0:ℝ) 1, ∀ p : Start, p ∈ parabolicAt S 0 →
      ∀ U ∈ 𝓝 p, Nonempty (Patch S (U ∩ directed S θ) p.1.1 s) := by
  obtain ⟨R,hR⟩ := window_exists H (sub_nonneg.mpr g.lt.le)
  obtain ⟨K,hK⟩ := exists_nat_gt (max R (g.threshold+(g.β-g.α)) / (2*π))
  rw [div_lt_iff₀ two_pi_pos] at hK
  obtain ⟨w⟩ := hR (2*π*K) (by linarith [le_max_left R (g.threshold+(g.β-g.α))])
  obtain ⟨s,hs,h⟩ := plans w.A_ge
  refine ⟨s,hs,fun θ hθ p hp _ hu => ?_⟩
  obtain ⟨F⟩ := h θ hθ
  exact profile_patch g H (by linarith only [hK,le_max_right R (g.threshold+(g.β-g.α))])
    w (by linarith only [hs.1] : 0 < s) hθ F hp hu

/-- Every mixture, on every date and arbitrarily close to the critical speed
from below. The endpoints permit one-sided statistical escape on oscillatory orbits. -/
theorem profile_dimension (g : S.Gates) (H : S.Symmetric) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ θ ∈ Icc (0:ℝ) 1, ∀ t ε : ℝ, 0 < ε →
      ENNReal.ofReal s ≤ dimH (profileSpeeds S t θ ∩ Ioo (S.speed t-ε) (S.speed t)) := by
  obtain ⟨s,hs,h⟩ := profile_patches g H
  refine ⟨s,hs,fun θ hθ t ε hε => ?_⟩
  let U := {q : Start | S.speed t-ε < q.1.2}
  have hu : U ∈ 𝓝 (S.orbit t) :=
    (by fun_prop : Continuous fun q : Start => q.1.2).continuousAt
      (lt_mem_nhds (show S.speed t-ε < S.speed t by linarith))
  obtain ⟨P⟩ := h θ hθ _ (orbit_at S t) U hu
  rw [orbit_date] at P
  apply P.slice_bound (by linarith only [hs.1])
  intro q hq he ho
  have hr : Returns S.Z q := ho.1 0
  have hv : q.1.2 < S.speed t := by
    by_contra! h
    have he' : (S.orbit t).1.1 = q.1.1 := by rw [he,orbit_date]
    exact (mem_parabolicAt_zero.mp (orbit_at S t)).1 (returns_of_slower he' h hr).1
  refine ⟨⟨q.2,?_⟩,hq.1,hv⟩
  rw [show start t q.1.2 q.2 = q from Subtype.ext (Prod.ext he.symm rfl)]
  exact ⟨mem_oscillatory_iff.mp ho,hq.2⟩

theorem kepler_profile {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ θ ∈ Icc (0:ℝ) 1, ∀ t ε : ℝ, 0 < ε →
      ENNReal.ofReal s ≤ dimH (profileSpeeds K.system t θ ∩
        Ioo (K.system.speed t-ε) (K.system.speed t)) := by
  obtain ⟨g,_,_⟩ := K.exists_gates
  exact profile_dimension g K.symmetric

end ThreeBody.SitnikovSize.Neighbour

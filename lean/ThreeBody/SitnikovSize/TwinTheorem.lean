import ThreeBody.SitnikovSize.TwinPlane

/-!
A compact family, synchronized at every physical date, with independently
prescribed futures and pasts in each nonempty relatively open part.
The unique marked crossing belongs to one fixed gate interval.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W : ℝ} {p q : Start} {m n : ℕ} {U : Set Start}

def delay (S : System) (p : Start) (T : ℝ) :=
  Returns S.Z p → T ≤ returnTime S.Z p

lemma Carrier.delay (c : Carrier S) (hp : p ∈ c.Y) :
    delay S p (c.R-c.W) ∧ delay S (rev p) (c.R-c.W) := by
  have bound {q : Start} {j : ℕ} (h : Fits S c.R c.W q j) :
      c.R-c.W ≤ returnTime S.Z q := by
    linarith only [(abs_le.mp h.2).1,mul_nonneg c.win.R_pos.le (Nat.cast_nonneg (α := ℝ) j)]
  constructor
  · intro hr
    by_contra! h
    obtain ⟨_,u,_,_,_,ha⟩ := c.patch _ hp _ (S.launch.eventually_returnTime_lt hr h)
    obtain ⟨q,hq,h₀⟩ := ha u (fun _ _ => rfl)
    exact hq.2.2.not_ge (bound (h₀.1 0))
  · intro hr
    by_contra! h
    obtain ⟨_,u,_,_,_,ha⟩ := c.patch _ hp _
      (continuous_rev.continuousAt.eventually (S.launch.eventually_returnTime_lt hr h))
    obtain ⟨q,hq,h₀⟩ := ha u (fun _ _ => rfl)
    exact hq.2.2.not_ge (bound (h₀.2 0))

lemma marked_unique {d a b : ℝ} (hp : p.1.1 ∈ Icc a b) (hq : q.1.1 ∈ Icc a b)
    (ht : Returns S.Z p → b-a < returnTime S.Z p)
    (hle : p.1.1 ≤ q.1.1) (he : S.stateAt d p = S.stateAt d q) : p = q := by
  have hs := section_state S d q.1.1 p
  rw [he,section_state,sub_self,Z_zero,W_zero] at hs
  have hz : S.Z p (q.1.1-p.1.1) = 0 := congrArg Prod.fst hs.symm
  have ht' : p.1.1 = q.1.1 := by
    refine le_antisymm hle (le_of_not_gt fun h => ?_)
    have hl := sub_pos.mpr h
    exact (ht ⟨_,hl,hz.le⟩).not_ge ((returnTime_le hl hz.le).trans (sub_le_sub hq.2 hp.1))
  have hv := congrArg Prod.snd hs.symm
  change S.W p (q.1.1-p.1.1) = q.1.2 at hv
  rw [← ht',sub_self,W_zero] at hv
  exact Subtype.ext (Prod.ext ht' hv)

lemma Carrier.inj (c : Carrier S) {a b : ℝ}
    (hi : ∀ p ∈ c.Y, p.1.1 ∈ Icc a b ∧ c.W = b-a) (d : ℝ) :
    InjOn (S.stateAt d) c.Y := by
  have large (p) (hp : p ∈ c.Y) (h : Returns S.Z p) : b-a < returnTime S.Z p := by
    rw [← (hi p hp).2]
    exact lt_of_lt_of_le (by linarith only [c.win.separated]) ((c.delay hp).1 h)
  intro p hp q hq he
  rcases le_total p.1.1 q.1.1 with h|h
  · exact marked_unique (hi p hp).1 (hi q hq).1 (large p hp) h he
  · exact (marked_unique (hi q hq).1 (hi p hp).1 (large q hq) h he.symm).symm

lemma terminal_speed (hp : p ∈ parabolicAt S 0) : p.1.2 = S.speed p.1.1 := by
  obtain ⟨h₁,h₂⟩ := mem_parabolicAt_zero.mp hp
  exact le_antisymm (le_of_not_gt fun h => h₂ (hyperbolic_of_speed_lt h))
    (le_of_not_gt fun h => h₁ (returns_of_lt_speed h))

/-- The order of quantifiers is significant. The launch set, the marked
double-critical motion and the exponent are chosen before the observation
date, the local patch and the two independent end conditions. -/
def families (S : System) (I : Set ℝ) (T : ℝ) :=
  ∃ (Y : Set Start) (s : ℝ), s ∈ Ioo (3/5:ℝ) 1 ∧ IsCompact Y ∧
    (∀ p ∈ Y, p.1.1 ∈ I ∧ delay S p T ∧ delay S (rev p) T) ∧
    (∃ p ∈ Y, p.1.2 = S.speed p.1.1 ∧ p.1.2 = S.speed (-p.1.1) ∧
      p ∈ parabolicAt S 0 ∧ rev p ∈ parabolicAt S 0) ∧
    spectrum S Y s 0 ∧
    (∀ p ∈ Y, ∀ U ∈ 𝓝 p, ∃ k, spectrum S (Y ∩ U) s k) ∧
    ∀ d : ℝ, InjOn (S.stateAt d) Y ∧ IsCompact (S.stateAt d '' Y) ∧
      ∀ V : Set (ℝ × ℝ), IsOpen V → (V ∩ S.stateAt d '' Y).Nonempty →
        planeSpectrum S d (V ∩ S.stateAt d '' Y) s

theorem twin_families (g : S.Gates) (H : S.Symmetric) (T : ℝ) :
    families S (Icc g.α g.β) T := by
  obtain ⟨c,ht,hi⟩ := carrier g H T
  obtain ⟨s,hs,hglobal,hlocal⟩ := c.bounds
  obtain ⟨p,hp,h₁,h₂⟩ := hglobal.1 0 le_rfl 0 le_rfl
  refine ⟨c.Y,s,hs,c.compact,fun q hq => ?_,
    ⟨p,hp,terminal_speed h₁,terminal_speed h₂,h₁,h₂⟩,hglobal,hlocal,
    fun d => ⟨c.inj hi d,c.compact.image (S.continuous_stateAt d),?_⟩⟩
  · exact ⟨(hi q hq).1,fun h => ht.le.trans ((c.delay hq).1 h),
      fun h => ht.le.trans ((c.delay hq).2 h)⟩
  · rintro V ho ⟨_,hv,q,hq,rfl⟩
    obtain ⟨k,hk⟩ := hlocal _ hq _ ((ho.preimage (S.continuous_stateAt d)).mem_nhds hv)
    exact hk.physical H (fun _ hx => ⟨hx.2,mem_image_of_mem _ hx.1⟩)

theorem kepler_twin {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) (T : ℝ) :
    families K.system (Icc (-(π/2)) (π/2)) T := by
  obtain ⟨g,ha,hb⟩ := K.exists_gates
  rw [← ha,← hb]
  exact twin_families g K.symmetric T

end ThreeBody.SitnikovSize.Twin

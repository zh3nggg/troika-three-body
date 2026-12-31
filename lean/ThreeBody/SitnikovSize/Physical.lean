import ThreeBody.SitnikovSize.Local

/-!
Semantic check of the launch-section theorem. In elapsed time s the date in
the primary distance is x.1+s. Both tails refer to the same functions on ℝ.
The checked form exposes only the Kepler equation, derivatives, inequalities
and the ordinary Hausdorff dimension of a subset of ℝ × ℝ.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Physical
open Real Set MeasureTheory ThreeBody.Sitnikov
open scoped ENNReal

def launches (e : ℝ) (E : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc (-(π / 2)) (π / 2) ∧ 0 < x.2 ∧ ∃ z v : ℝ → ℝ,
    z 0 = 0 ∧ v 0 = x.2 ∧
    (∀ s : ℝ, HasDerivAt z (v s) s) ∧
    (∀ s : ℝ, HasDerivAt v
      (-(z s) / ((z s ^ 2 + ((1 - e * cos (E (x.1 + s))) / 2)^2) *
        √(z s ^ 2 + ((1 - e * cos (E (x.1 + s))) / 2)^2))) s) ∧
    (∀ R T : ℝ, ∃ t ≥ T, R < |z t|) ∧ (∀ T : ℝ, ∃ t ≥ T, z t = 0) ∧
    (∀ R T : ℝ, ∃ t ≤ T, R < |z t|) ∧ (∀ T : ℝ, ∃ t ≤ T, z t = 0)}

theorem exact_set {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ThreeBody.SitnikovSize.bothSet K.system (Icc (-(π / 2)) (π / 2)) = launches e E := by
  ext x
  constructor
  · rintro ⟨hx, hv, hf, hb⟩
    let p : Start := ⟨x, hv⟩
    have hm := K.system.motion p
    refine ⟨hx, hv, K.system.Z p, K.system.W p, K.system.Z_zero p, K.system.W_zero p,
      hm.dz, hm.dv, hf.1, hf.2, ?_, ?_⟩
    · intro R T
      obtain ⟨t, ht, hu⟩ := hb.1 R (-T)
      exact ⟨-t, by linarith, hu⟩
    · intro T
      obtain ⟨t, ht, hu⟩ := hb.2 (-T)
      exact ⟨-t, by linarith, hu⟩
  · rintro ⟨hx, hv, z, v, hz, hw, hdz, hdv, hf, hf₀, hb, hb₀⟩
    let p : Start := ⟨x, hv⟩
    have hm : Motion K.system.c x.1 z v := ⟨hdz, hdv⟩
    have he : z = K.system.Z p := funext fun s =>
      (System.eq_Z (S := K.system) hm hz (p := p) rfl hw.symm s).1
    rw [he] at hf hf₀ hb hb₀
    refine ⟨hx, hv, ⟨hf, hf₀⟩, ?_, ?_⟩
    · intro R T
      obtain ⟨t, ht, hu⟩ := hb R (-T)
      exact ⟨-t, by linarith, by rw [neg_neg]; exact hu⟩
    · intro T
      obtain ⟨t, ht, hu⟩ := hb₀ (-T)
      exact ⟨-t, by linarith, by rw [neg_neg]; exact hu⟩

theorem dimension_for_eccentricity {e : ℝ} (he : 0 < e) (he₁ : e < 1) :
    ∃! E : ℝ → ℝ, (∀ t, E t - e * sin (E t) = t) ∧
      ENNReal.ofReal (6 / 5) < dimH (launches e E) := by
  obtain ⟨E, K⟩ := exists_kepler he he₁
  refine ⟨E, ⟨K.eq, ?_⟩, ?_⟩
  · rw [← exact_set K]
    exact ThreeBody.SitnikovSize.kepler_both K
  · intro F hF
    exact funext fun t => (K.apply_eq (hF.1 t)).symm

/-- Positive speeds producing at least one subsequent true crossing. -/
def returningSpeeds (c : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {w | 0 < w ∧ ∃ z v : ℝ → ℝ, Motion c t z v ∧ z 0 = 0 ∧ v 0 = w ∧
    ∃ s > 0, z s = 0}

theorem exact_returning (S : System) (t : ℝ) :
    returningSpeeds S.c t = Ioo 0 (S.speed t) := by
  ext w
  constructor
  · rintro ⟨hw, z, v, hm, hz, hv, s, hs, hzero⟩
    let q := System.start t w hw
    have he := (System.eq_Z (S := S) hm hz (p := q) rfl hv.symm s).1
    refine ⟨hw, lt_of_not_ge (fun h => ?_)⟩
    exact System.not_returns_of_speed_le (S := S) (q := q) h
      ⟨s, hs, (he.symm.trans hzero).le⟩
  · rintro ⟨hw, hu⟩
    let q := System.start t w hw
    have hr := System.returns_of_lt_speed (S := S) (q := q) hu
    have h := S.launch.spec hr
    exact ⟨hw, S.Z q, S.W q, S.motion q, S.Z_zero q, S.W_zero q, _, h.1, h.2.1⟩

theorem exact_slice (S : System) (t : ℝ) :
    ThreeBody.SitnikovSize.velocities S t = {w : ℝ | 0 < w ∧ (0,w) ∈ Oscillatory S.c t} := by
  ext w
  constructor
  · rintro ⟨hw, h⟩
    let q := System.start t w hw
    exact ⟨hw, S.Z q, S.W q, S.motion q, Prod.ext (S.Z_zero q) (S.W_zero q), h⟩
  · rintro ⟨hw, z, v, hm, hi, h⟩
    let q := System.start t w hw
    have hz : z 0 = 0 := congrArg Prod.fst hi
    have hv : v 0 = w := congrArg Prod.snd hi
    have he : z = S.Z q := funext fun s =>
      (System.eq_Z (S := S) hm hz (p := q) rfl hv.symm s).1
    rw [he] at h
    exact ⟨hw, h⟩

/-- No abstract definition of the critical speed occurs in this statement. -/
theorem critical_slice {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) (t ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (3 / 5) < dimH
      ({w : ℝ | 0 < w ∧ (0,w) ∈ Oscillatory (dist2 e E) t} ∩
        Ioo (sSup (returningSpeeds (dist2 e E) t) - ε)
          (sSup (returningSpeeds (dist2 e E) t))) := by
  have hc : sSup (returningSpeeds (dist2 e E) t) = K.system.speed t := by
    change sSup (returningSpeeds K.system.c t) = K.system.speed t
    rw [exact_returning, csSup_Ioo (System.speed_pos t)]
  rw [hc]
  have h := ThreeBody.SitnikovSize.kepler_slice K t ε hε
  rw [exact_slice] at h
  exact h

end ThreeBody.SitnikovSize.Physical

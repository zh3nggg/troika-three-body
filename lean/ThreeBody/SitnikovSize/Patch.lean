import ThreeBody.SitnikovSize.Seed

/-! Quantitative realization on vertical slices, uniform on a short interval
of launch dates. The same choice of tail alphabet works at every point. -/
noncomputable section
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open scoped ENNReal
namespace ThreeBody.SitnikovSize

variable {S : System} {U : Set Start} {p q : Start} {t s : ℝ}

structure Patch (S : System) (U : Set Start) (t s : ℝ) where
  length : ℝ
  length_pos : 0 < length
  C : ℝ
  C_pos : 0 < C
  point : UnitI × UnitI → Start
  date : ∀ i, (point i).1.1 = t+length*i.1.val
  inside : ∀ i, point i ∈ U ∩ S.oscillatory
  decode : ∀ i j, gap i.2 j.2 ≤ C * dist (point i) (point j) ^ s

lemma patch_entry (g : S.Gates) (H : S.Symmetric) {K : ℕ}
    (hK : g.threshold+(g.β-g.α) < 2*π*K)
    (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) (T : ℝ) :
    ∃ δ > 0, ∃ M ≥ (1:ℝ), ∀ i : UnitI, ∀ u : ℕ → ℕ,
      ∃ q ∈ U, q.1.1 = p.1.1+δ*i.val ∧ Returns S.Z q ∧
        T ≤ returnTime S.Z q ∧ returnTime S.Z q ≤ M ∧
        Tracks S (2*π*K) (g.β-g.α) (S.land q) u := by
  obtain ⟨δ,hδ,B,h⟩ := uniform_edges hp hU
  obtain ⟨k,hk⟩ := exists_int_gt ((max B (p.1.1+δ+max T g.threshold)-g.α)/(2*π))
  rw [div_lt_iff₀ two_pi_pos] at hk
  let M := max 1 (g.β+2*π*k-p.1.1)
  refine ⟨δ,hδ,M,le_max_left _ _,fun i u => ?_⟩
  have ht : p.1.1+δ*i.val ∈ Icc p.1.1 (p.1.1+δ) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hδ.le i.2.1),
      add_le_add_right (mul_le_of_le_one_right hδ.le i.2.2.le) _⟩
  obtain ⟨γ,a,b,he,hd,hu,hb⟩ := h _ ht
  have h₁ := le_max_left B (p.1.1+δ+max T g.threshold)
  have h₂ := le_max_right B (p.1.1+δ+max T g.threshold)
  obtain ⟨q,hq,hdate,hr,hl,hh,hw⟩ := tail_entry g H he hd hu
    (T := T) (k := k) (by linarith only [hk,h₁,hb])
    (by linarith only [hk,h₂,ht.2]) hK u
  rw [land_date hr] at hh
  exact ⟨q,hq,hdate,hr,hl.le,le_max_of_le_right (by linarith only [hh,hdate,ht.1]),hw⟩

lemma make_patch (g : S.Gates) (H : S.Symmetric) {K : ℕ}
    (hK : g.threshold+(g.β-g.α) < 2*π*K)
    (V : Window S (2*π*K) (g.β-g.α)) (hs : 0 < s)
    (F : Schedule (fun i => factor V.A i ^ s))
    (hp : p ∈ parabolicAt S 0) (hU : U ∈ 𝓝 p) :
    Nonempty (Patch S U p.1.1 s) := by
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus H
  obtain ⟨δ,hδ,M,hM,h⟩ := patch_entry g H hK hp hU T
  choose f hf hdate hr hl hu ht using fun i : UnitI × UnitI => h i.1 (F.code i.2)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  have hc := zero_lt_one.trans_le F.constant_ge
  refine ⟨⟨δ,hδ,F.constant*(L*cost M)^s,by positivity,f,hdate,?_,?_⟩⟩
  · intro i
    refine ⟨hf i, oscillatory_of_tail (n := 1) ?_ ?_⟩
    · intro j hj
      rw [show j = 0 by omega,Function.iterate_zero_apply]
      exact hr i
    · rw [Function.iterate_one]
      exact mem_oscillatory_iff.mpr (tracks_oscillatory (ht i) V.R_pos (F.unbounded _))
  · intro i j
    have hi := V.inverse_holder hs F (ht i) (ht j)
    have hm := hmod _ _ (hr i) (hr j) (hl i) (hl j) M (hu i) (hu j)
    have hm' : truncated (S.land (f i)) (S.land (f j)) ≤
        dist (f i) (f j) * (L*cost M) :=
      hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)
    have hb := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) hm' hs.le) hc.le
    rw [Real.mul_rpow dist_nonneg hB.le] at hb
    exact hi.trans (hb.trans_eq (by ring))

theorem patches (g : S.Gates) (H : S.Symmetric) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ p : Start, p ∈ parabolicAt S 0 →
      ∀ U ∈ 𝓝 p, Nonempty (Patch S U p.1.1 s) := by
  obtain ⟨R,hR⟩ := window_exists H (sub_nonneg.mpr g.lt.le)
  obtain ⟨K,hK⟩ := exists_nat_gt (max R (g.threshold+(g.β-g.α)) / (2*π))
  rw [div_lt_iff₀ two_pi_pos] at hK
  obtain ⟨V⟩ := hR (2*π*K) (by linarith [le_max_left R (g.threshold+(g.β-g.α))])
  obtain ⟨s,hs,⟨F⟩⟩ := strict_schedule V.A_ge
  refine ⟨s,hs,fun p hp _ hu => make_patch g H ?_ V (by linarith [hs.1] : 0 < s) F hp hu⟩
  linarith [le_max_right R (g.threshold+(g.β-g.α))]

end ThreeBody.SitnikovSize

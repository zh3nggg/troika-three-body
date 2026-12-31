import ThreeBody.SitnikovSize.CrossDecode

/-!
Limit the approximating motions at *one and the same* launch date. The incoming
flight is uniformly long but bounded in duration within a given construction.
Each subsequent flight only needs a bound for its own finite prefix.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
namespace ThreeBody.SitnikovSize.Cross

variable {S : System} {R W : ℝ} {p q : Start}

/-- Closedness under convergence with each individual window fixed eventually. -/
lemma tracks_limit {v : ℕ → Start} {u : ℕ → ℕ}
    (hv : Tendsto v atTop (𝓝 q))
    (hf : ∀ i, ∀ᶠ n in atTop, Fits S R W (S.land^[i] (v n)) (u i)) :
    Tracks S R W q u := by
  have key (i : ℕ) (h : Tendsto (fun n => S.land^[i] (v n)) atTop (𝓝 (S.land^[i] q))) :
      Fits S R W (S.land^[i] q) (u i) := by
    have hr : Returns S.Z (S.land^[i] q) := by
      refine returns_of_tendsto h (C := W + R * ((u i : ℝ) + 1)) ?_
      filter_upwards [hf i] with n hn
      exact ⟨hn.1, sub_le_iff_le_add.mp (abs_le.mp hn.2).2⟩
    have ht := (S.launch.continuousAt_returnTime hr).tendsto.comp h
    exact ⟨hr, le_of_tendsto (ht.sub_const _).abs ((hf i).mono fun _ hn => hn.2)⟩
  intro i
  apply key
  induction i with
  | zero => exact hv
  | succ i ih =>
    simp only [Function.iterate_succ', Function.comp_apply]
    exact (continuousAt_land (key i ih).1).tendsto.comp ih

/-- Each itinerary can be realised at a speed in the closure of oscillatory
speeds at precisely this date. All itineraries share one entrance bound M. -/
lemma fixed_entry (g : S.Gates) (H : S.Symmetric) {K : ℕ}
    (hK : g.threshold+(g.β-g.α) < 2*π*K) (hR : 0 < 2*π*K)
    (hp : p ∈ parabolicAt S 0) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ M ≥ (1:ℝ), ∀ u : ℕ → ℕ, ∃ q : Start, q.1.1 = p.1.1 ∧
      q.1.2 ∈ Ioo (p.1.2-ε) p.1.2 ∧ q.1.2 ∈ closure (velocities S p.1.1) ∧
      Returns S.Z q ∧ T ≤ returnTime S.Z q ∧ returnTime S.Z q ≤ M ∧
      Tracks S (2*π*K) (g.β-g.α) (S.land q) u := by
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt (show 0 < p.1.2 from p.2)
    (show p.1.2-ε < p.1.2 by linarith))
  let U := {q : Start | a < q.1.2}
  have hu : U ∈ 𝓝 p := (by fun_prop : Continuous fun q : Start => q.1.2).continuousAt
    (lt_mem_nhds ha')
  obtain ⟨δ,_,M,hM,h⟩ := patch_entry g H hK hp hu T
  have slow {q : Start} (he : q.1.1 = p.1.1) (hr : Returns S.Z q) : q.1.2 < p.1.2 := by
    by_contra! hle
    exact (mem_parabolicAt_zero.mp hp).1 (returns_of_slower he.symm hle hr).1
  refine ⟨M,hM,fun u => ?_⟩
  let z : UnitI := ⟨0,le_rfl,zero_lt_one⟩
  let w (n i : ℕ) := if i < n then u i else i
  choose v hv he hr hl hm ht using fun n => h z (w n)
  simp only [z, mul_zero, add_zero] at he
  have hvb (n) : (v n).1 ∈ Icc p.1.1 p.1.1 ×ˢ Icc a p.1.2 :=
    ⟨⟨(he n).ge,(he n).le⟩, (show a < (v n).1.2 from hv n).le, (slow (he n) (hr n)).le⟩
  obtain ⟨q,hq,φ,hφ,hvφ⟩ := (isCompact_box ((le_max_left _ _).trans_lt ha)).tendsto_subseq hvb
  have hqr : Returns S.Z q := returns_of_tendsto hvφ
    (C := M) (Eventually.of_forall fun n => ⟨hr _, hm _⟩)
  have heq : q.1.1 = p.1.1 := le_antisymm hq.1.2 hq.1.1
  have htime := (S.launch.continuousAt_returnTime hqr).tendsto.comp hvφ
  refine ⟨q,heq,⟨((le_max_right _ _).trans_lt ha).trans_le hq.2.1,slow heq hqr⟩,?_,hqr,
    ge_of_tendsto htime (Eventually.of_forall fun n => hl _),
    le_of_tendsto htime (Eventually.of_forall fun n => hm _),?_⟩
  · have hcont : Continuous fun q : Start => q.1.2 := by fun_prop
    apply mem_closure_of_tendsto ((hcont.tendsto _).comp hvφ)
    refine Eventually.of_forall fun n => ?_
    let m := φ n
    refine ⟨(v m).2, ?_⟩
    change S.Oscillatory (start p.1.1 (v m).1.2 (v m).2)
    rw [show start p.1.1 (v m).1.2 (v m).2 = v m from Subtype.ext (Prod.ext (he m).symm rfl)]
    apply mem_oscillatory_iff.mp
    refine oscillatory_of_tail (n := 1) ?_ ?_
    · intro j hj
      rw [show j = 0 by omega,Function.iterate_zero_apply]
      exact hr m
    · rw [Function.iterate_one]
      refine mem_oscillatory_iff.mpr (tracks_oscillatory (ht m) hR ?_)
      exact fun i j => ⟨m+i+j, by omega, by simp only [w, ite_eq_right (by omega : ¬m+i+j < m)]; omega⟩
  · refine tracks_limit ((continuousAt_land hqr).tendsto.comp hvφ) fun i => ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with n hn
    simpa only [w, ite_eq_left hn, Function.comp_apply] using ht (φ n) i

end ThreeBody.SitnikovSize.Cross

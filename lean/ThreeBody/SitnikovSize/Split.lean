import ThreeBody.SitnikovSize.Flight

noncomputable section
open Real Set ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System
namespace ThreeBody.SitnikovSize

/-- Two passages of the comparison altitude, with peak time between them. -/
structure Passage (S : System) (z v : ℝ → ℝ) (T : ℝ) where
  enter : ℝ
  peak : ℝ
  leave : ℝ
  enter_nonneg : 0 ≤ enter
  enter_peak : enter ≤ peak
  peak_leave : peak ≤ leave
  leave_end : leave ≤ T
  early : enter ≤ slabTime S
  late : T - leave ≤ slabTime S
  startHeight : z enter - 1 = cut S
  inside : ∀ i ∈ Icc enter leave, cut S ≤ z i - 1 ∧ z i - 1 ≤ z peak
  speed : ∀ i ∈ Icc enter leave, |b (z i - 1) * v i| ≤ 1
  up : ∀ i ∈ Icc enter peak, 0 ≤ v i
  down : ∀ i ∈ Icc peak leave, v i ≤ 0
  height : z peak ^ 3 ≤ (3 * T) ^ 2

variable {S : System} {d T : ℝ} {z v : ℝ → ℝ}

lemma split_flight (h : Motion S.c d z v) (hz : z 0 = 0)
    (hv : 0 < v 0) (hT : slabTime S < T)
    (he : z T = 0) (hp : ∀ i ∈ Ioo 0 T, 0 < z i) (hw : v T < 0) :
    Nonempty (Passage S z v T) := by
  have ht := (slabTime_pos S).trans hT
  have hn (i) (hi : i ∈ Icc 0 T) : 0 ≤ z i := by
    rcases hi.1.eq_or_lt with h0 | h0
    · rw [← h0, hz]
    rcases hi.2.eq_or_lt with h1 | h1
    · rw [h1, he]
    exact (hp _ ⟨h0, h1⟩).le
  have hva : AntitoneOn v (Icc 0 T) := fun x hx y hy hxy =>
    h.slowing hxy fun s hs => hn s ⟨hx.1.trans hs.1.le, hs.2.le.trans hy.2⟩
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc' ht.le h.continuous_v.continuousOn ⟨hw.le, hv.le⟩
  have hm' : m < T := lt_of_le_of_ne hm.2 fun heq => by rw [heq] at hm0; linarith
  have hu (i) (hi : i ∈ Icc 0 m) : 0 ≤ v i := by
    rw [← hm0]
    exact hva ⟨hi.1, hi.2.trans hm.2⟩ hm hi.2
  have hd (i) (hi : i ∈ Icc m T) : v i ≤ 0 := by
    rw [← hm0]
    exact hva hm ⟨hm.1.trans hi.1, hi.2⟩ hi.1
  have hup : MonotoneOn z (Icc 0 m) := fun x hx y hy hxy =>
    h.rising hxy fun i hi => hu i ⟨hx.1.trans hi.1.le, hi.2.le.trans hy.2⟩
  have hdn : AntitoneOn z (Icc m T) := by
    intro x hx y hy hxy
    have hh := mono_of_deriv (f := fun i => -z i) (f' := fun i => -v i) hxy
      h.continuous_z.neg.continuousOn (fun i _ => (h.dz i).neg)
      fun i hi => neg_nonneg.mpr (hd i ⟨hx.1.trans hi.1.le, hi.2.le.trans hy.2⟩)
    exact neg_le_neg_iff.mp hh
  have hmL : m ∈ Icc 0 m := ⟨hm.1, le_rfl⟩
  have hmR : m ∈ Icc m T := ⟨le_rfl, hm.2⟩
  have hupp (i) (hi : i ∈ Icc 0 T) : z i ≤ z m := by
    rcases le_total i m with him | hmi
    · exact hup ⟨hi.1, him⟩ hmL him
    · exact hdn hmR ⟨hmi, hi.2⟩ hmi
  have hmid : ceiling S < z m := by
    by_contra! hcon
    have h1 := in_slab h (hn _ ⟨le_rfl, ht.le⟩) (b := T) fun i hi =>
      ⟨hp i hi, (hupp i (Ioo_subset_Icc_self hi)).trans hcon⟩
    linarith
  have hc : 0 < ceiling S := by unfold ceiling; linarith [cut_ge S]
  obtain ⟨a, ha, ha0⟩ := intermediate_value_Icc hm.1 h.continuous_z.continuousOn
    (show ceiling S ∈ Icc (z 0) (z m) from ⟨hz.trans_le hc.le, hmid.le⟩)
  obtain ⟨c, hcc, hc0⟩ := intermediate_value_Icc' hm.2 h.continuous_z.continuousOn
    (show ceiling S ∈ Icc (z T) (z m) from ⟨he.trans_le hc.le, hmid.le⟩)
  have hearly : a ≤ slabTime S := by
    have h1 := in_slab h (hz.trans_ge le_rfl) (b := a) fun i hi =>
      ⟨hp i ⟨hi.1, hi.2.trans_le (ha.2.trans hm.2)⟩,
       (hup ⟨hi.1.le, hi.2.le.trans ha.2⟩ ha hi.2.le).trans_eq ha0⟩
    simpa using h1
  have hlate : T - c ≤ slabTime S := by
    exact in_slab h (hn _ ⟨hm.1.trans hcc.1, hcc.2⟩) fun i hi =>
      ⟨hp i ⟨lt_of_le_of_lt (hm.1.trans hcc.1) hi.1, hi.2⟩,
       (hdn hcc ⟨hcc.1.trans hi.1.le, hi.2.le⟩ hi.1.le).trans_eq hc0⟩
  have hinner (i) (hi : i ∈ Icc a c) : cut S ≤ z i - 1 := by
    have h1 : ceiling S ≤ z i := by
      rcases le_total i m with him | hmi
      · exact ha0.symm.trans_le (hup ha ⟨ha.1.trans hi.1, him⟩ hi.1)
      · exact hc0.symm.trans_le (hdn ⟨hmi, hi.2.trans hcc.2⟩ hcc hi.2)
    unfold ceiling at h1
    linarith
  have hs (i) (hi : i ∈ Icc 0 T) : z i * v i ^ 2 ≤ 2 :=
    speed_height (energy_upTo h hm.1 hm.2 hn hm0 hi)
  have hsub : Icc a c ⊆ Icc 0 T := Icc_subset_Icc ha.1 hcc.2
  refine ⟨⟨a, m, c, ha.1, ha.2, hcc.1, hcc.2, hearly, hlate, ?_,
    fun i hi => ⟨hinner _ hi, by linarith [hupp i (hsub hi)]⟩,
    fun i hi => speed_scaled (by linarith [hinner i hi, cut_ge S]) (by linarith) (hs i (hsub hi)),
    fun i hi => hu i ⟨ha.1.trans hi.1, hi.2⟩, fun i hi => hd i ⟨hi.1, hi.2.trans hcc.2⟩, ?_⟩⟩
  · rw [ha0, ceiling]
    ring
  · exact (peak_bound h hz hm.1
      (fun i hi => hp _ ⟨hi.1, hi.2.trans_lt hm'⟩)
      (fun i hi => hs i ⟨hi.1, hi.2.trans hm.2⟩)).trans
        (pow_le_pow_left₀ (by linarith [hm.1]) (by linarith [hm.2]) 2)

end ThreeBody.SitnikovSize

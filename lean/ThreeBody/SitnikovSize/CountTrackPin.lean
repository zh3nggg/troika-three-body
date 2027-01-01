import ThreeBody.SitnikovSize.CountTrackOffset

/-!
A launch has a locally fixed crossing index relative to a physical
observation date away from the zero section. We use both the return
map and its reflected inverse, including the case of no earlier return.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata Neighbour RareFlight

variable {S : System} {d a : ℝ} {p : Start} {n z : ℕ}

def Pinned (S : System) (d : ℝ) (p : Start) (z : ℕ) :=
  ∀ᶠ q in 𝓝 p, q ∈ S.oscillatory → Offset S d q z

lemma count_neg (S : System) (d T : ℝ) (x : ℝ × ℝ) :
    count S d (-x) T = count S d x T := by
  simp [count,crossings,S.state_neg_state]

lemma Offset.step {j : ℤ} (h : Offset S d p j) (hr : Returns S.Z p) :
    Offset S d (S.land p) (j+1) := by
  intro T k hT hl hu
  have he (m : ℕ) :
      p.1.1-d+arrival S p (m+1) = (S.land p).1.1-d+arrival S (S.land p) m := by
    unfold arrival
    rw [Function.iterate_succ_apply]
    ring
  have hh := h T (k+1) hT (by rwa [he]) (by rwa [he])
  rw [stateAt_land d hr,count_neg] at hh
  push_cast at hh ⊢
  linarith only [hh]

lemma Pinned.step (h : S.Symmetric) (hp : Pinned S d p z) (hr : Returns S.Z p) :
    Pinned S d (S.land p) (z+1) := by
  have hw : {q | q ∈ S.oscillatory → Offset S d q z} ∈ 𝓝 p := hp
  filter_upwards [h.image_land_mem_nhds hr (inter_mem hw
    (S.launch.isOpen_returns.mem_nhds hr))] with r hr'
  obtain ⟨q,⟨hq,hret⟩,rfl⟩ := hr'
  intro ho
  have hq' : q ∈ S.oscillatory := by
    refine oscillatory_of_tail (n := 1) ?_ ho
    intro i hi
    rw [show i = 0 by omega,Function.iterate_zero_apply]
    exact hret
  rw [Nat.cast_succ]
  exact (hq hq').step hret

lemma Pinned.iterate (h : S.Symmetric) (hp : Pinned S d p z) (hr : p ∈ through S n) :
    Pinned S d (S.land^[n] p) (z+n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc]
    exact (ih (through_mono n.le_succ hr)).step h (hr n n.lt_succ_self)

lemma first_offset (h : S.Symmetric) (hp : p ∈ S.oscillatory) (hd : d < p.1.1)
    (hb : ∀ t ∈ Ioc 0 (p.1.1-d), 0 < S.Z (rev p) t) :
    Offset S d p 1 := by
  have he : crossings S d (S.stateAt d p) 0 (p.1.1-d) = {p.1.1-d} := by
    ext t
    simp only [crossings,mem_inter_iff,mem_Ioc,mem_ofPred_eq,shifted_state,mem_singleton_iff]
    constructor
    · rintro ⟨⟨ht,hl⟩,hz⟩
      by_contra hn
      have hh := hb (p.1.1-d-t) ⟨sub_pos.mpr (hl.lt_of_ne hn),by linarith only [ht]⟩
      rw [show d-p.1.1+t = -(p.1.1-d-t) by ring,(h.Z_rev p _).1,neg_eq_zero] at hz
      exact hh.ne' hz
    · rintro rfl
      exact ⟨⟨sub_pos.mpr hd,le_rfl⟩,by rw [show d-p.1.1+(p.1.1-d) = 0 by ring,Z_zero]⟩
  intro T k _ hl hu
  have hr : All S p := hp.1
  have ht := (le_add_of_nonneg_right (arrival_nonneg hr k)).trans hl
  have hh := split_count (osc_state hp d) (sub_pos.mpr hd).le ht
  rw [he,ncard_singleton,hr.count_from_launch d hl hu,add_comm] at hh
  push_cast
  exact_mod_cast hh

lemma pin_first (h : S.Symmetric) (hd : d < p.1.1) (ha : p.1.1-d < a)
    (hb : ∀ t ∈ Ioc 0 a, 0 < S.Z (rev p) t) : Pinned S d p 1 := by
  have hl : Continuous (fun q : Start => q.1.1) := by fun_prop
  have hu : Continuous (fun q : Start => q.1.1-d) := by fun_prop
  filter_upwards [hl.continuousAt.eventually (lt_mem_nhds hd),
      hu.continuousAt.eventually (gt_mem_nhds ha),
      continuous_rev.continuousAt.eventually (S.launch.eventually_pos hb)] with q hq hq' hq''
  intro ho
  rw [Nat.cast_one]
  exact first_offset h ho hq fun t ht => hq'' t ⟨ht.1,ht.2.trans hq'.le⟩

lemma pin_before (h : S.Symmetric) (hd : d < p.1.1) (hz : (S.stateAt d p).1 ≠ 0)
    (hn : p.1.1-d < n*spacing S) : ∃ z, Pinned S d p z := by
  induction n generalizing p with
  | zero => simp only [Nat.cast_zero,zero_mul] at hn; linarith only [hn,hd]
  | succ n ih =>
    by_cases hr : Returns S.Z (rev p)
    · set τ := returnTime S.Z (rev p)
      obtain ⟨_,hτ,hpos,_⟩ := S.launch.spec hr
      rcases lt_trichotomy (p.1.1-d) τ with hl|he|hu
      · obtain ⟨a,ha,ha'⟩ := exists_between hl
        exact ⟨1,pin_first h hd ha fun t ht => hpos t ⟨ht.1,ht.2.trans_lt ha'⟩⟩
      · change S.Z (rev p) τ = 0 at hτ
        change S.Z p (d-p.1.1) ≠ 0 at hz
        rw [show d-p.1.1 = -τ by linarith only [he],(h.Z_rev p _).1,hτ,neg_zero] at hz
        exact (hz rfl).elim
      let q := rev (S.land (rev p))
      have he : q.1.1 = p.1.1-τ := by
        change -(S.land (rev p)).1.1 = _
        rw [land_date hr]
        change -(-p.1.1+τ) = _
        ring
      have hr' : Returns S.Z q := (h.land_rev_land hr).1
      have hp : S.land q = p := by simp [q,(h.land_rev_land hr).2]
      have hq : (S.stateAt d q).1 ≠ 0 := by
        rw [stateAt_land d hr',hp,Prod.fst_neg,neg_ne_zero]
        exact hz
      have hs : spacing S ≤ τ := spacing_le hr
      rw [Nat.cast_succ] at hn
      obtain ⟨z,hz'⟩ := ih (p := q) (by linarith only [he,hu]) hq
        (by linarith only [he,hn,hs])
      exact ⟨z+1,by simpa only [hp] using hz'.step h hr'⟩
    · exact ⟨1,pin_first h hd (lt_add_one (p.1.1-d)) fun t ht => pos_of_not_returns hr ht.1⟩

end ThreeBody.SitnikovSize.CountTrack

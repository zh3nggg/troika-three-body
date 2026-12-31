import ThreeBody.SitnikovSize.TwinBaire

/-!
Synchronization is unaffected by moving the date of observation. The same
subsequence is valid for all dates, not merely a countable dense subset.
The set of typical launches is chosen after the schedules and before all
target pairs.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {d H V T α β θ dir σ ε : ℝ} {x : ℝ × ℝ} {Y : Set Start}
  {p : Start} {r : ℕ → ℝ}

variable {a b : ℕ → ℝ}

lemma shift_share (S : System) (p : Start) (d σ H V : ℝ)
    (hd : dir * dir = 1) (hT : 0 < T) (he : 0 < ε) (hl : 2*|d|/ε < T) :
    |share S d (S.stateAt d p) dir σ H V T -
      share S 0 (S.stateAt 0 p) dir σ H V T| < ε := by
  have ha : ∀ t, t ∈ region S d (S.stateAt d p) dir σ H V ↔
      dir*d+t ∈ region S 0 (S.stateAt 0 p) dir σ H V := by
    intro t
    have hh : 0-p.1.1 + dir*(dir*d+t) = d-p.1.1 + dir*t := by
      rw [mul_add,← mul_assoc,hd]
      ring
    simp only [region,mem_ofPred_eq,shifted_state,hh]
  have hi : |dir| = 1 := by
    have h : dir = 1 ∨ dir = -1 := by
      exact (mul_eq_zero.mp (show (dir-1)*(dir- -1) = 0 by nlinarith)).imp
        sub_eq_zero.mp sub_eq_zero.mp
    rcases h with rfl|rfl <;> simp
  rw [share,share,← sub_div,abs_div,abs_of_pos hT,div_lt_iff₀ hT]
  refine (occ_translated ha T).trans_lt ?_
  rw [abs_mul,hi,one_mul,mul_comm ε T]
  exact (div_lt_iff₀ he).mp hl

lemma shift_reports (p : Start) (d : ℝ) (hd : dir * dir = 1) (hT : 0 < T)
    (he : 0 < ε) (hl : 2*|d|/(ε/2) < T)
    (h : reports S 0 (S.stateAt 0 p) dir H V T θ (ε/2)) :
    reports S d (S.stateAt d p) dir H V T θ ε := by
  have hu (σ : ℝ) := shift_share S p d σ H V hd hT (half_pos he) hl
  have close {x y z : ℝ} (h₁ : |x-y| < ε/2) (h₂ : |y-z| < ε/2) : |x-z| < ε :=
    (abs_sub_le x y z).trans_lt (by simpa only [add_halves] using add_lt_add h₁ h₂)
  exact ⟨close (hu 1) h.1,close (hu (-1)) h.2⟩

lemma synchronized.shift (h : synchronized S 0 (S.stateAt 0 p) a b α β)
    (ha : Tendsto a atTop atTop) (d : ℝ) :
    synchronized S d (S.stateAt d p) a b α β := by
  intro H hH V hV ε he
  filter_upwards [h H hH V hV _ (half_pos he),ha.eventually (eventually_gt_atTop 0),
    ha.eventually (eventually_gt_atTop (2*|d|/(ε/2)))] with n hn hn₀ hn₁
  intro T hT
  exact ⟨shift_reports p d (by norm_num) (hn₀.trans_le hT.1) he (hn₁.trans_le hT.1) (hn T hT).1,
    shift_reports p d (by norm_num) (hn₀.trans_le hT.1) he (hn₁.trans_le hT.1) (hn T hT).2⟩

lemma recurrent_residual (h : densePairs S Y) (F : Start → Start) (hf : Continuous F)
    (ho : ∀ p ∈ paired S 0 0, F p ∈ S.oscillatory) :
    ∀ᶠ p : Y in residual Y, F p.1 ∈ S.oscillatory := by
  have hk (k : ℕ) : ∀ᶠ p : Y in residual Y, ∃ n ≥ k, F p.1 ∈ through S (n+1) ∧
      (k:ℝ) < returnTime S.Z (S.land^[n] (F p.1)) := by
    apply residual_of_dense_open
    · refine isOpen_iff_mem_nhds.mpr ?_
      rintro p ⟨n,hn,hr,ht⟩
      have hh := through_succ_iff.mp hr
      have hc := hf.comp (continuous_subtypeVal : Continuous (Subtype.val : Y → Start))
      have ht' := (S.launch.continuousAt_returnTime hh.2).comp (continuousAt_iterate_land hh.1)
      filter_upwards [hc.continuousAt.eventually ((isOpen_through _ _).mem_nhds hr),
        hc.continuousAt.eventually (ht'.eventually (lt_mem_nhds ht))] with q hq hq'
      exact ⟨n,hn,hq,hq'⟩
    · intro p
      apply _root_.mem_closure_iff.mpr
      intro U hu hp
      obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hu
      obtain ⟨q,⟨hq,hqw⟩,hpq⟩ := h p.1 p.2 W (hw.mem_nhds hp) 0 ⟨le_rfl,zero_le_one⟩
        0 ⟨le_rfl,zero_le_one⟩
      have hr := ho q hpq
      obtain ⟨n,hn,ht⟩ := frequently_atTop.mp (hr.2 ((k:ℝ)+1)) k
      exact ⟨⟨q,hq⟩,hqw,n,hn,fun i _ => hr.1 i,(lt_add_one _).trans_le ht⟩
  filter_upwards [eventually_countable_forall.mpr hk] with p hp
  refine ⟨fun i => ?_,fun T => ?_⟩
  · obtain ⟨n,hn,hr,_⟩ := hp i
    exact hr _ (Nat.lt_succ_of_le hn)
  · obtain ⟨k,hk⟩ := exists_nat_gt T
    refine frequently_atTop.mpr fun m => ?_
    obtain ⟨n,hn,_,ht⟩ := hp (max k m)
    have hle : (k:ℝ) ≤ max k m := by exact_mod_cast le_max_left k m
    exact ⟨n,(le_max_right _ _).trans hn,((hk.trans_le hle).trans ht).le⟩

/-- All four shares converge uniformly throughout the selected windows.
The same indices work for arbitrary observation dates and all fixed tests. -/
def fullHistory (S : System) (p : Start) (a b : ℕ → ℝ) :=
  (∀ d, S.stateAt d p ∈ bothPlane S.c d) ∧
  ∀ α ∈ Icc (0:ℝ) 1, ∀ β ∈ Icc (0:ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ d, synchronized S d (S.stateAt d p) (a ∘ φ) (b ∘ φ) α β

theorem residual_history (hs : S.Symmetric) (h : densePairs S Y)
    (ha : Tendsto a atTop atTop) (b : ℕ → ℝ) :
    ∀ᶠ p : Y in residual Y, fullHistory S p.1 a b := by
  filter_upwards [common_windows hs h ha b,
    recurrent_residual h id continuous_id (fun _ hp => hp.1.2),
    recurrent_residual h rev continuous_rev (fun _ hp => hp.2.2)] with p hp hf hb
  constructor
  · intro d
    have hx : S.stateAt d p.1 ∈ S.trace d {p.1} := Or.inl ⟨p.1,rfl,rfl⟩
    exact (mem_bothPlane_of_trace hx).mpr ⟨mem_oscillatory_iff.mp hf,
      past_rev hs (mem_oscillatory_iff.mp hb)⟩
  · intro α hα β hβ
    obtain ⟨φ,hφ,hφ'⟩ := hp α hα β hβ
    exact ⟨φ,hφ,hφ'.shift (ha.comp hφ.tendsto_atTop)⟩

theorem history_schedules {ι : Type*} [Countable ι] (hs : S.Symmetric)
    (hc : IsCompact Y) (h : densePairs S Y)
    (a b : ι → ℕ → ℝ) (ha : ∀ i, Tendsto (a i) atTop atTop) :
    ∃ D : Set Y, IsGδ D ∧ Dense D ∧ ∀ p ∈ D, ∀ i, fullHistory S p.1 (a i) (b i) := by
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hc
  exact eventually_residual.mp (eventually_countable_forall.mpr fun i =>
    residual_history hs h (ha i) (b i))

end ThreeBody.SitnikovSize.Twin

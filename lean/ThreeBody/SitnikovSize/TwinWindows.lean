import ThreeBody.SitnikovSize.TwinOpen

/-!
A finite testing window may be arbitrarily wide. Rather than sampling a
discrete grid of observation lengths, take a compact interval of lengths
and use openness in the initial state and the length together.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {d H V T α β θ dir σ ε : ℝ} {x : ℝ × ℝ} {Y : Set Start}
  {p : Start} {r : ℕ → ℝ}

lemma occ_shrink (E : Set ℝ) (T U : ℝ) :
    occupation E T ≤ occupation E U + |T-U| := by
  have he : Ioc 0 T ∩ E ⊆ (Ioc 0 U ∩ E) ∪ Ioc U T := by
    rintro t ⟨⟨ht,hu⟩,hp⟩
    rcases le_or_gt t U with h|h
    · exact Or.inl ⟨⟨ht,h⟩,hp⟩
    · exact Or.inr ⟨h,hu⟩
  have hf : volume (Ioc 0 U ∩ E) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left (by finiteness)
  have hc : volume ((Ioc 0 U ∩ E) ∪ Ioc U T) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,by finiteness⟩) (measure_union_le _ _)
  refine (measureReal_mono he hc).trans ((measureReal_union_le _ _).trans ?_)
  rw [volume_real_Ioc]
  exact add_le_add le_rfl (max_le (le_abs_self _) (abs_nonneg _))

lemma joint_open (S : System) (d dir σ H V a : ℝ) :
    IsOpen {z : (ℝ × ℝ) × ℝ | 0 < z.2 ∧ a < share S d z.1 dir σ H V z.2} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨x,T⟩ ⟨ht,hx⟩
  change 0 < T at ht
  change a < occupation (region S d x dir σ H V) T / T at hx
  obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀ ht).mp hx)
  have h₁ := (occ_open (E := fun q => region S d q dir σ H V)
    (open_test _ _ _ _ _ _) T b).preimage
      (continuous_fst : Continuous (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ))
  have h₂ : Continuous (fun z : (ℝ × ℝ) × ℝ => a*z.2 + |T-z.2|) := by fun_prop
  have h₃ : a * (x,T).2 + |T-(x,T).2| < b := by simpa using hb
  filter_upwards [h₁.mem_nhds (x := (x,T)) hb',
    h₂.continuousAt.eventually (gt_mem_nhds h₃),
    continuous_snd.continuousAt.eventually (lt_mem_nhds ht)] with z hz hz' hu
  refine ⟨hu,(lt_div_iff₀ hu).mpr ?_⟩
  have hz₀ : b < occupation (region S d z.1 dir σ H V) T := hz
  change a * z.2 + |T-z.2| < b at hz'
  linarith only [hz₀,hz',occ_shrink (region S d z.1 dir σ H V) T z.2]

def checks (S : System) (d : ℝ) (x : ℝ × ℝ) (dir H V a b θ ε : ℝ) :=
  ∀ T ∈ Icc a b, tests S d x dir H V T θ ε

lemma checks_open (S : System) (d dir H V b θ ε : ℝ) {a : ℝ} (ha : 0 < a) :
    IsOpen {x | checks S d x dir H V a b θ ε} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have ho := (joint_open S d dir 1 H V (θ-ε)).inter
    (joint_open S d dir (-1) H V (1-θ-ε))
  obtain ⟨U,W,hU,_,hu,hw,huw⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    (isCompact_Icc (a := a) (b := b)) ho (by
      rintro ⟨y,t⟩ ⟨rfl : y = x,ht⟩
      exact ⟨⟨ha.trans_le ht.1,(hx t ht).1⟩,ha.trans_le ht.1,(hx t ht).2⟩)
  filter_upwards [hU.mem_nhds (hu (mem_singleton x))] with y hy
  intro t ht
  have hh := huw (a := (y,t)) ⟨hy,hw ht⟩
  exact ⟨hh.1.2,hh.2.2⟩

variable {a b : ℕ → ℝ}

lemma checks_eventually (ha : Tendsto a atTop atTop) (b : ℕ → ℝ)
    (h : statistics S d x dir θ) (hH : 0 < H) (hV : 0 < V) (he : 0 < ε) :
    ∀ᶠ n in atTop, checks S d x dir H V (a n) (b n) θ ε := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp (tests_eventually h hH hV he)
  filter_upwards [ha.eventually (eventually_ge_atTop t)] with n hn
  exact fun T hT => ht _ (hn.trans hT.1)

def densePairs (S : System) (Y : Set Start) :=
  ∀ p ∈ Y, ∀ U ∈ 𝓝 p, ∀ α ∈ Icc (0:ℝ) 1, ∀ β ∈ Icc (0:ℝ) 1,
    (Y ∩ U ∩ paired S α β).Nonempty

lemma dense_pairs {s : ℝ} (hs : 0 < s) (h : localProfiles S Y s) :
    densePairs S Y := by
  intro p hp U hu α hα β hβ
  have ht := h p hp U hu α hα β hβ
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he,dimH_empty] at ht
  exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*s)).not_ge ht

/-- One pair of profiles, one threshold and one tolerance. The entire
window of observation lengths must pass the four tests simultaneously. -/
lemma checks_residual (hs : S.Symmetric) (h : densePairs S Y)
    (ha : Tendsto a atTop atTop) (b : ℕ → ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1)
    (hH : 0 < H) (hV : 0 < V) (he : 0 < ε) (k : ℕ) :
    ∀ᶠ p : Y in residual Y, ∃ i ≥ k, 0 < a i ∧
      checks S 0 (S.stateAt 0 p.1) 1 H V (a i) (b i) α ε ∧
      checks S 0 (S.stateAt 0 p.1) (-1) H V (a i) (b i) β ε := by
  apply residual_of_dense_open
  · refine isOpen_iff_mem_nhds.mpr ?_
    rintro p ⟨i,hi,ht,h₁,h₂⟩
    have hc := (S.continuous_stateAt 0).comp
      (continuous_subtypeVal : Continuous (Subtype.val : Y → Start))
    have ho := ((checks_open S 0 1 H V (b i) α ε ht).inter
      (checks_open S 0 (-1) H V (b i) β ε ht)).preimage hc
    filter_upwards [ho.mem_nhds (x := p) ⟨h₁,h₂⟩] with q hq
    exact ⟨i,hi,ht,hq⟩
  · intro p
    apply _root_.mem_closure_iff.mpr
    intro U hu hp
    obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨q,⟨hq,hqw⟩,h₁,h₂⟩ := h p.1 p.2 W (hw.mem_nhds hp) α hα β hβ
    have hf := checks_eventually ha b (forward_statistics h₁.1 0) hH hV he
    have hb := checks_eventually ha b (backward_statistics hs h₂.1 0) hH hV he
    obtain ⟨i,hi,ht,hf',hb'⟩ := ((eventually_ge_atTop k).and
      ((ha.eventually (eventually_gt_atTop 0)).and (hf.and hb))).exists
    exact ⟨⟨q,hq⟩,hqw,i,hi,ht,hf',hb'⟩

end ThreeBody.SitnikovSize.Twin

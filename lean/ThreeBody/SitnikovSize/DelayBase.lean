import ThreeBody.SitnikovSize.TwinCalendar

/-!
Arbitrarily long first flights with a fixed precision exponent. Shrink the
same compact family on both sides. A closure retains local relative estimates
if its defining condition is open in the original family.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T L s t α β : ℝ} {p q : Start} {m n k : ℕ}
  {Y U V : Set Start}

def delayed (S : System) (T : ℝ) : Set Start :=
  {p | Returns S.Z p → T < returnTime S.Z p}

lemma open_delayed (S : System) (T : ℝ) : IsOpen (delayed S T) := by
  apply isClosed_compl_iff.mp
  apply isSeqClosed_iff_isClosed.mp
  intro f p hf hp
  have hh (n) : Returns S.Z (f n) ∧ returnTime S.Z (f n) ≤ T := by
    have hn := hf n
    change ¬ (Returns S.Z (f n) → T < returnTime S.Z (f n)) at hn
    simpa only [not_forall,not_lt,exists_prop] using hn
  have hr := returns_of_tendsto hp (Eventually.of_forall hh)
  have ht := (S.launch.continuousAt_returnTime hr).tendsto.comp hp
  exact fun h => (h hr).not_ge (le_of_tendsto ht (Eventually.of_forall fun n => (hh n).2))

def bothDelayed (S : System) (T : ℝ) := delayed S T ∩ rev ⁻¹' delayed S T

lemma open_bothDelayed (S : System) (T : ℝ) : IsOpen (bothDelayed S T) :=
  (open_delayed S T).inter ((open_delayed S T).preimage continuous_rev)

def trim (S : System) (Y : Set Start) (T : ℝ) := closure (Y ∩ bothDelayed S T)

lemma trim_nested (S : System) (Y : Set Start) : Antitone (trim S Y) := by
  intro T L h
  exact closure_mono fun p hp => ⟨hp.1,fun hr => h.trans_lt (hp.2.1 hr),
    fun hr => h.trans_lt (hp.2.2 hr)⟩

lemma trim_subset (hc : IsCompact Y) : trim S Y T ⊆ Y :=
  closure_minimal inter_subset_left hc.isClosed

lemma compact_trim (S : System) (T : ℝ) (hc : IsCompact Y) : IsCompact (trim S Y T) :=
  hc.of_isClosed_subset isClosed_closure (trim_subset hc)

lemma delay_trim (hp : p ∈ trim S Y T) : delay S p T ∧ delay S (rev p) T := by
  constructor
  · intro hr
    by_contra! h
    obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp hp _
      (S.launch.eventually_returnTime_lt hr h)
    exact (hq'.2.1 hq.1).not_ge hq.2.le
  · intro hr
    by_contra! h
    obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp hp _
      (continuous_rev.continuousAt.eventually (S.launch.eventually_returnTime_lt hr h))
    exact (hq'.2.2 hq.1).not_ge hq.2.le

lemma spectrum.mono (h : spectrum S U s k) (hu : U ⊆ V) (ht : t ≤ s) :
    spectrum S V t k := by
  refine ⟨fun m hm n hn => ?_,fun α hα n hn => ?_,
    fun m hm β hβ => ?_,fun α hα β hβ => ?_⟩
  · obtain ⟨p,hp,h₁,h₂⟩ := h.1 m hm n hn
    exact ⟨p,hu hp,h₁,h₂⟩
  · exact (ENNReal.ofReal_le_ofReal ht).trans ((h.2.1 α hα n hn).trans
      (dimH_mono (inter_subset_inter_left _ hu)))
  · exact (ENNReal.ofReal_le_ofReal ht).trans ((h.2.2.1 m hm β hβ).trans
      (dimH_mono (inter_subset_inter_left _ hu)))
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))).trans
      ((h.2.2.2 α hα β hβ).trans (dimH_mono (inter_subset_inter_left _ hu)))

def localSpectrum (S : System) (Y : Set Start) (s : ℝ) :=
  ∀ p ∈ Y, ∀ U ∈ 𝓝 p, ∃ k, spectrum S (Y ∩ U) s k

lemma localSpectrum.trim (h : localSpectrum S Y s) (ht : t ≤ s) (T : ℝ) :
    localSpectrum S (trim S Y T) t := by
  intro p hp U hu
  obtain ⟨q,hq,hq'⟩ := _root_.mem_closure_iff.mp hp _
    isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  obtain ⟨k,hk⟩ := h _ hq'.1 _ (inter_mem (mem_interior_iff_mem_nhds.mp hq)
    ((open_bothDelayed S T).mem_nhds hq'.2))
  exact ⟨k,hk.mono (fun x hx => ⟨subset_closure ⟨hx.1,hx.2.2⟩,hx.2.1⟩) ht⟩

lemma trim_center (hp : p ∈ Y) (hf : p ∈ parabolicAt S 0)
    (hb : rev p ∈ parabolicAt S 0) (T : ℝ) : p ∈ trim S Y T :=
  subset_closure ⟨hp,fun hr => ((mem_parabolicAt_zero.mp hf).1 hr).elim,
    fun hr => ((mem_parabolicAt_zero.mp hb).1 hr).elim⟩

lemma all_trim (h : ∀ T, p ∈ trim S Y T) :
    ¬ Returns S.Z p ∧ ¬ Returns S.Z (rev p) :=
  ⟨fun hr => (lt_add_one _).not_ge ((delay_trim (h (returnTime S.Z p+1))).1 hr),
   fun hr => (lt_add_one _).not_ge ((delay_trim (h (returnTime S.Z (rev p)+1))).2 hr)⟩

end ThreeBody.SitnikovSize.Twin

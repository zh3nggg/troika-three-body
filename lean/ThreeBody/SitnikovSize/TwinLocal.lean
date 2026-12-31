import ThreeBody.SitnikovSize.CrossEntry
import ThreeBody.SitnikovSize.NeighbourLocal

/-!
Compact localization of simultaneous itineraries.

No shrinking of coding cylinders in the launch plane is assumed. The only
closedness needed is sequential, for limits with each digit eventually fixed.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour

abbrev Seq := ℕ → ℕ × ℕ

def same (v u : Seq) (k : ℕ) := ∀ i < k, v i = u i

def reads (S : System) (R W : ℝ) (p : Start) (u : Seq) :=
  Tracks S R W p (fun n => (u n).1) ∧ Tracks S R W (rev p) (fun n => (u n).2)

/-- Within the first n digits of target, some longer finite prefix admits
all pairs of continuations inside U. The realization need not be unique. -/
def carries (S : System) (R W : ℝ) (U : Set Start) (target : Seq) (n : ℕ) :=
  ∃ (u : Seq) (k : ℕ), n ≤ k ∧ same u target n ∧
    ∀ v, same v u k → ∃ p ∈ U, reads S R W p v

variable {S : System} {R W : ℝ} {K A B U : Set Start} {n : ℕ} {target : Seq}

lemma carries.mono (h : carries S R W A target n) (ha : A ⊆ B) : carries S R W B target n := by
  obtain ⟨u,k,hk,h₀,hr⟩ := h
  refine ⟨u,k,hk,h₀,fun v hv => ?_⟩
  obtain ⟨p,hp,ht⟩ := hr v hv
  exact ⟨p,ha hp,ht⟩

lemma read_limit (ha : IsCompact A) (u : Seq)
    (h : ∀ k, ∃ v, same v u k ∧ ∃ p ∈ A, reads S R W p v) :
    ∃ p ∈ A, reads S R W p u := by
  choose v hv f hf ht using h
  obtain ⟨p,hp,φ,hφ,hpφ⟩ := ha.tendsto_subseq hf
  refine ⟨p,hp,Cross.tracks_limit hpφ ?_,
    Cross.tracks_limit (continuous_rev.continuousAt.tendsto.comp hpφ) ?_⟩
  · intro i
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with m hm
    rw [← hv (φ m) i hm]
    exact (ht (φ m)).1 i
  · intro i
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with m hm
    rw [← hv (φ m) i hm]
    exact (ht (φ m)).2 i

/-- A compact piece missing a code also misses an entire finite prefix.
It follows that carriage cannot be created by a finite union. -/
lemma carries.union (ha : IsCompact A) (h : carries S R W (A ∪ B) target n) :
    carries S R W A target n ∨ carries S R W B target n := by
  obtain ⟨u,k,hk,h₀,hr⟩ := h
  by_cases hh : ∀ v, same v u k → ∃ p ∈ A, reads S R W p v
  · exact Or.inl ⟨u,k,hk,h₀,hh⟩
  push Not at hh
  obtain ⟨v,hv,hv'⟩ := hh
  have hno : ¬ ∀ l, ∃ w, same w v l ∧ ∃ p ∈ A, reads S R W p w := by
    intro ht
    obtain ⟨p,hp,hp'⟩ := read_limit ha v ht
    exact hv' p hp hp'
  push Not at hno
  obtain ⟨l,hl⟩ := hno
  right
  refine ⟨v,max k l,hk.trans (le_max_left _ _),
    fun i hi => (hv i (hi.trans_le hk)).trans (h₀ i hi),fun w hw => ?_⟩
  obtain ⟨p,hp,hp'⟩ := hr w (fun i hi => (hw i (hi.trans_le (le_max_left _ _))).trans (hv i hi))
  exact ⟨p,hp.resolve_left (fun h => hl w (fun i hi => hw i (hi.trans_le (le_max_right _ _)))
    p h hp'),hp'⟩

/-- A single point works simultaneously for every scale of the neighbourhood
and arbitrarily long prescribed prefixes of the given target. -/
lemma localize (hk : IsCompact K) (h : ∃ᶠ n in atTop, carries S R W K target n) :
    ∃ p ∈ K, ∀ U ∈ 𝓝 p, ∃ᶠ n in atTop, carries S R W (K ∩ U) target n := by
  let small (V : Set Start) := ∀ᶠ n in atTop, ¬ carries S R W (K ∩ closure V) target n
  by_contra! hbad
  have hh : small K := by
    refine hk.induction_on (p := small) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      rw [closure_empty,inter_empty]
      rintro ⟨u,_,_,_,hu⟩
      obtain ⟨p,hp,_⟩ := hu u (fun _ _ => rfl)
      exact hp
    · intro A B hab hb
      exact hb.mono fun _ hn hA => hn (hA.mono (inter_subset_inter_right _ (closure_mono hab)))
    · intro A B ha hb
      filter_upwards [ha,hb] with n hn hm
      rw [closure_union,inter_union_distrib_left]
      exact fun hu => (carries.union (hk.inter_right isClosed_closure) hu).elim hn hm
    · intro x hx
      obtain ⟨U,hu,h⟩ := hbad x hx
      obtain ⟨V,hv,hc,hsub⟩ := exists_mem_nhds_isClosed_subset hu
      refine ⟨V,mem_nhdsWithin_of_mem_nhds hv,?_⟩
      have hh : ∀ᶠ n in atTop, ¬ carries S R W (K ∩ U) target n := by simpa using h
      exact hh.mono fun n hn hV => hn (hV.mono
        (inter_subset_inter_right _ (hc.closure_eq.subset.trans hsub)))
  exact h (hh.mono fun _ hn hK => hn (hK.mono (subset_inter (Subset.refl _) subset_closure)))

/-- The compact set on which every relative neighbourhood already contains
realizations of a full cylinder of double itineraries. -/
def support (S : System) (R W : ℝ) (K : Set Start) :=
  {p ∈ K | ∀ U ∈ 𝓝 p, ∃ u, carries S R W (K ∩ U) u 0}

theorem compact_support (hk : IsCompact K) : IsCompact (support S R W K) := by
  refine hk.of_isClosed_subset ?_ (fun _ h => h.1)
  apply isClosed_of_closure_subset
  intro p hp
  have hh : support S R W K ⊆ K := fun _ h => h.1
  refine ⟨hk.isClosed.closure_subset_iff.mpr hh hp,fun U hu => ?_⟩
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff.mp hp _ isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  exact hq'.2 U (mem_interior_iff_mem_nhds.mp hq)

lemma closed_reads (u : Seq) : IsClosed {p | reads S R W p u} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f p hf hp
  exact ⟨Cross.tracks_limit hp (fun i => Eventually.of_forall fun n => (hf n).1 i),
    Cross.tracks_limit (continuous_rev.continuousAt.tendsto.comp hp)
      (fun i => Eventually.of_forall fun n => (hf n).2 i)⟩

lemma in_support (ha : IsCompact A) (haK : A ⊆ K) {u : Seq}
    (h : ∃ᶠ n in atTop, carries S R W A u n) :
    ∃ p ∈ support S R W K ∩ A, reads S R W p u := by
  obtain ⟨p,hp,hU⟩ := localize ha h
  have hsup : p ∈ support S R W K := by
    refine ⟨haK hp,fun U hu => ?_⟩
    obtain ⟨_,v,k,_,_,hv⟩ := (hU U hu).exists
    exact ⟨v,v,k,Nat.zero_le k,fun _ _ => rfl,fun w hw => by
      obtain ⟨q,hq,hr⟩ := hv w hw
      exact ⟨q,⟨haK hq.1,hq.2⟩,hr⟩⟩
  refine ⟨p,⟨hsup,hp⟩,?_⟩
  by_contra hn
  obtain ⟨V,hv,hc,hm⟩ := exists_mem_nhds_isClosed_subset
    ((closed_reads (S := S) (R := R) (W := W) u).isOpen_compl.mem_nhds
      (show p ∈ {p | reads S R W p u}ᶜ from hn))
  have happ (k : ℕ) : ∃ v, same v u k ∧ ∃ q ∈ A ∩ V, reads S R W q v := by
    obtain ⟨n,⟨v,l,_,hs,hr⟩,hk⟩ := ((hU V hv).and_eventually (eventually_ge_atTop k)).exists
    exact ⟨v,fun i hi => hs i (hi.trans_le hk),hr v (fun _ _ => rfl)⟩
  obtain ⟨q,hq,hqr⟩ := read_limit (ha.inter_right hc) u happ
  exact hm hq.2 hqr

lemma support_carries (hk : IsCompact K) {p : Start} (hp : p ∈ support S R W K)
    (hu : U ∈ 𝓝 p) : ∃ u, carries S R W (support S R W K ∩ U) u 0 := by
  obtain ⟨V,hv,hc,hm⟩ := exists_mem_nhds_isClosed_subset hu
  obtain ⟨u,v,k,hk',hs,hr⟩ := hp.2 V hv
  refine ⟨u,v,k,hk',hs,fun w hw => ?_⟩
  have ha : ∃ᶠ n in atTop, carries S R W (K ∩ V) w n := by
    apply Eventually.frequently
    refine Eventually.of_forall fun n => ⟨w,max n k,le_max_left _ _,fun _ _ => rfl,fun b hb => ?_⟩
    exact hr b fun i hi => (hb i (hi.trans_le (le_max_right _ _))).trans (hw i hi)
  obtain ⟨q,hq,hqr⟩ := in_support (hk.inter_right hc) inter_subset_left ha
  exact ⟨q,⟨hq.1,hm hq.2.2⟩,hqr⟩

end ThreeBody.SitnikovSize.Twin

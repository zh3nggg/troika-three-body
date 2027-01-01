import ThreeBody.SitnikovSize.HistoryFamily
import ThreeBody.SitnikovSize.DelayTheorem

/-!
An exact criterion on a prescribed pair of fraction histories. The same
family of delayed carriers works for every admissible pair. The compact
sets witnessing uniform tracking may depend on the pair.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {f : ℝ → ℝ}

variable {F : ℝ → ℝ × ℝ} {C : ℕ → Set Start} {I : Set ℝ}

lemma trim_zero (S : System) (hc : IsCompact Y) : trim S Y 0 = Y := by
  refine subset_antisymm (trim_subset hc) (fun p hp => subset_closure ?_)
  exact ⟨hp,fun hr => (S.launch.spec hr).1,fun hr => (S.launch.spec hr).1⟩

lemma trim_basis (h : ∀ p ∈ Y, ∀ U ∈ 𝓝 p, ∃ j, C j ⊆ Y ∩ U) :
    ∀ T, ∀ p ∈ trim S Y T, ∀ U ∈ 𝓝 p, ∃ j, C j ⊆ trim S Y T ∩ U := by
  intro T p hp U hu
  obtain ⟨q,hq,hy⟩ := _root_.mem_closure_iff.mp hp _
    isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  obtain ⟨j,hj⟩ := h q hy.1 _ (inter_mem (mem_interior_iff_mem_nhds.mp hq)
    ((open_bothDelayed S T).mem_nhds hy.2))
  exact ⟨j,fun r hr => ⟨subset_closure ⟨(hj hr).1,(hj hr).2.2⟩,(hj hr).2.1⟩⟩

def abundant (S : System) (Y : ℝ → Set Start) (s : ℝ) (C : ℕ → Set Start) :=
    (∀ j, C j ⊆ Y 0 ∧ IsCompact (C j) ∧ ENNReal.ofReal (2*s) ≤ dimH (C j) ∧
      ∀ d, S.stateAt d '' C j ⊆ bothPlane S.c d ∧ IsCompact (S.stateAt d '' C j) ∧
        ENNReal.ofReal (2*s) ≤ dimH (S.stateAt d '' C j)) ∧
    (∀ T, ∀ p ∈ Y T, ∀ U ∈ 𝓝 p, ∃ j, C j ⊆ Y T ∩ U) ∧
    (∀ T d, ∀ V : Set (ℝ × ℝ), IsOpen V → (V ∩ S.stateAt d '' Y T).Nonempty →
      ∃ j, S.stateAt d '' C j ⊆ V ∩ S.stateAt d '' Y T)

theorem prescribed_patches (hs : S.Symmetric) (c : Carrier S) (hs₀ : 0 < s)
    (hw : works c.win.A s h N) {t : ℝ} (ht : t ≤ s)
    (hf : feasible F) :
    ∃ C, abundant S (trim S c.Y) t C ∧ ∀ j, coherent S (C j) F := by
  obtain ⟨A,hA,hcover⟩ := patch_basis c
  let θ := futureWeights c.R F
  let z := pastWeights c.R F
  have hθ : legal θ := weights_legal c.win.R_pos _
  have hz : legal z := weights_legal c.win.R_pos _
  let C := fun j => (A j).slice h N θ z
  have hc (j) : C j ⊆ c.Y := fun _ hp => hA j hp.1
  have hbase : ∀ p ∈ c.Y, ∀ U ∈ 𝓝 p, ∃ j, C j ⊆ c.Y ∩ U := by
    intro p hp U hu
    obtain ⟨j,hj⟩ := hcover p hp U hu
    exact ⟨j,fun q hq => ⟨hc j hq,hj hq.1⟩⟩
  have hlocal := trim_basis (S := S) hbase
  refine ⟨C,⟨fun j => ?_,hlocal,?_⟩,fun j => coupled_coherent hs c.win (A j) h N hf⟩
  · have hcompact : IsCompact (C j) := family_compact (A j).compact
    have hdim : ENNReal.ofReal (2*t) ≤ dimH (C j) :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))).trans
        (family_dimension c.win hs₀ hw (A j).full hθ hz)
    refine ⟨by rw [trim_zero S c.compact]; exact hc j,hcompact,hdim,
      fun d => ⟨?_,hcompact.image (S.continuous_stateAt d),hdim.trans (dimH_stateAt S d _)⟩⟩
    rintro _ ⟨p,hp,rfl⟩
    have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
    exact (mem_bothPlane_of_trace hx).mpr
      ⟨mem_oscillatory_iff.mp (hp.2.1.osc c.win hθ),
        past_rev hs (mem_oscillatory_iff.mp (hp.2.2.osc c.win hz))⟩
  · rintro T d V ho ⟨_,hv,q,hq,rfl⟩
    obtain ⟨j,hj⟩ := hlocal T _ hq _ ((ho.preimage (S.continuous_stateAt d)).mem_nhds hv)
    refine ⟨j,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(hj hp).2,mem_image_of_mem _ (hj hp).1⟩

def fullLaw (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ F : ℝ → ℝ × ℝ, (∀ t, F t ∈ square) →
    (feasible F ↔ ∃ C, abundant S Y s C ∧ ∀ j, coherent S (C j) F)

def prescribedFamilies (S : System) (I : Set ℝ) :=
  ∃ (s : ℝ) (Y : ℝ → Set Start), geometry S I s Y ∧ fullLaw S s Y

lemma feasible_of_abundant (hs : 0 < s) {Y : ℝ → Set Start} (hf : ∀ t, F t ∈ square)
    (h : ∃ C, abundant S Y s C ∧ ∀ j, coherent S (C j) F) : feasible F := by
  obtain ⟨C,hC,h⟩ := h
  have hn : (C 0).Nonempty := by
    have hu := (hC.1 0).2.2.1
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,dimH_empty] at hu
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*s)).not_ge hu
  obtain ⟨p,hp⟩ := hn
  exact (h 0).feasible hp hf

theorem prescribed_gates (g : S.Gates) (hs : S.Symmetric) :
    prescribedFamilies S (Icc g.α g.β) := by
  obtain ⟨c,_,hi⟩ := carrier g hs 0
  obtain ⟨s,h₀,hb⟩ := c.delay_bounds
  obtain ⟨t,ht,h,N,hw⟩ := schedules c.win.A_ge
  have hu : 3/5 < min s t := lt_min h₀.1 ht.1
  exact ⟨min s t,trim S c.Y,
    c.geometry_of_bounds hs hi ⟨hu,(min_le_left _ _).trans_lt h₀.2⟩ (min_le_left _ _) hb,
    fun _ hf => ⟨prescribed_patches hs c (by linarith only [ht.1] : 0 < t)
      (h := h) (N := N) hw (min_le_right _ _),
      feasible_of_abundant (by linarith only [hu] : 0 < min s t) hf⟩⟩

theorem kepler_prescribed {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    prescribedFamilies K.system (Icc (-(π/2)) (π/2)) := by
  obtain ⟨g,ha,hb⟩ := K.exists_gates
  rw [← ha,← hb]
  exact prescribed_gates g K.symmetric

def external (E G : Set ℝ) (t : ℝ) := (occupation E t/t,occupation G t/t)

lemma occupation_fraction (E : Set ℝ) : fractions (fun t => occupation E t/t) := by
  intro t
  rcases le_or_gt t 0 with ht|ht
  · simp [occupation,Ioc_eq_empty_of_le ht]
  · refine ⟨div_nonneg (occ_nonneg E t) ht.le,(div_le_iff₀ ht).mpr ?_⟩
    refine (measureReal_mono inter_subset_left (by finiteness : volume (Ioc 0 t) ≠ ∞)).trans ?_
    rw [volume_real_Ioc,sub_zero,max_eq_left ht.le,one_mul]

theorem prescribedFamilies.external_sets (h : prescribedFamilies S I) :
    ∃ (s : ℝ) (Y : ℝ → Set Start), geometry S I s Y ∧
      ∀ E G : Set ℝ, ∃ C, abundant S Y s C ∧ ∀ j, coherent S (C j) (external E G) := by
  obtain ⟨s,Y,hy,hu⟩ := h
  exact ⟨s,Y,hy,fun E G => (hu _ (fun t => ⟨occupation_fraction E t,occupation_fraction G t⟩)).mp
    ⟨occupation_admissible E,occupation_admissible G⟩⟩

end ThreeBody.SitnikovSize.Twin.Flex

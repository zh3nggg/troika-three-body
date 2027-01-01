import ThreeBody.SitnikovSize.HistoryRule

/-!
For any physical initial condition, the exact set of accumulation points
of the positive-sector shares in the two directions of time is a compact
connected subset of the unit square. No symbolic coding is used here.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

section General

variable {X : Type*} [MetricSpace X] {K : Set X} {v : ℝ → X} {x : X}

lemma nested_connected (A : ℕ → Set X) (hm : ∀ i, A (i+1) ⊆ A i) (hc : ∀ i, IsCompact (A i))
    (hh : ∀ i, IsConnected (A i)) : IsConnected (⋂ i, A i) := by
  have closed (i : ℕ) := (hc i).isClosed
  refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hm
    (fun i => (hh i).1) (hc 0) closed,?_⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter closed)).mpr
  intro u v hu hv hcov hd
  obtain ⟨U,V,hU,hV,huU,hvV,hD⟩ := normal_separation hu hv hd
  have cover : ∃ n, A n ⊆ U ∪ V := by
    by_contra! h
    let B i := A i ∩ (U ∪ V)ᶜ
    have hc' (i) : IsCompact (B i) := (hc i).inter_right (hU.union hV).isClosed_compl
    have hn (i) : (B i).Nonempty := by
      obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (h i)
      exact ⟨y,hy,hy'⟩
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
      (fun i => inter_subset_inter_left _ (hm i)) hn (hc' 0) (fun i => (hc' i).isClosed)
    exact (mem_iInter.mp hy 0).2 ((union_subset_union huU hvV)
      (hcov (mem_iInter.mpr fun i => (mem_iInter.mp hy i).1)))
  obtain ⟨n,hn⟩ := cover
  rcases isPreconnected_iff_subset_of_disjoint.mp (hh n).2 U V hU hV hn
      (by rw [hD.inter_eq,inter_empty]) with h|h
  · exact Or.inl fun y hy => (hcov hy).resolve_right fun hv' =>
      disjoint_left.mp hD (h (mem_iInter.mp hy n)) (hvV hv')
  · exact Or.inr fun y hy => (hcov hy).resolve_left fun hu' =>
      disjoint_left.mp hD (huU hu') (h (mem_iInter.mp hy n))

def limits (v : ℝ → X) := ⋂ n : ℕ, closure (v '' Ici (scale n))

lemma mem_limits : x ∈ limits v ↔ ∀ ε > 0, ∀ T : ℝ, ∃ t ≥ T, dist (v t) x < ε := by
  constructor
  · intro hx ε he T
    obtain ⟨n,hn⟩ := exists_nat_gt T
    obtain ⟨_,⟨t,ht,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hx n) ε he
    exact ⟨t,le_trans (show T ≤ scale n by unfold scale; linarith) ht,by rwa [dist_comm]⟩
  · intro hx
    refine mem_iInter.mpr fun n => Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨t,ht,hd⟩ := hx ε he (scale n)
    exact ⟨_,mem_image_of_mem _ ht,by rwa [dist_comm]⟩

lemma limits_connected (hc : IsCompact K) (hv : ∀ t > 0, v t ∈ K)
    (ht : ∀ t > 0, ContinuousAt v t) :
    limits v ⊆ K ∧ IsCompact (limits v) ∧ IsConnected (limits v) := by
  let A (n : ℕ) := closure (v '' Ici (scale n))
  have hs (i : ℕ) : A i ⊆ K := by
    refine closure_minimal ?_ hc.isClosed
    rintro _ ⟨t,h,rfl⟩
    exact hv t ((scale_pos i).trans_le h)
  have hh (i : ℕ) : IsConnected (A i) :=
    (isConnected_Ici.image v (fun t h => (ht t ((scale_pos i).trans_le h)).continuousWithinAt)).closure
  have h : limits v ⊆ K := (iInter_subset A 0).trans (hs _)
  refine ⟨h,hc.of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure) h,
    nested_connected A (fun i => ?_) (fun i => hc.of_isClosed_subset isClosed_closure (hs i)) hh⟩
  apply closure_mono
  apply image_mono
  exact Ici_subset_Ici.mpr (by unfold scale; gcongr; exact Nat.le_succ i)

end General

def pairShare (S : System) (d : ℝ) (x : ℝ × ℝ) (H V T : ℝ) :=
  (share S d x 1 1 H V T,share S d x (-1) 1 H V T)

lemma occ_continuous (E : Set ℝ) : Continuous (occupation E) := by
  apply Metric.continuous_iff.mpr
  intro t ε he
  refine ⟨ε,he,fun u hu => ?_⟩
  rw [Real.dist_eq] at hu ⊢
  have h := occ_shrink E t u
  rw [abs_sub_comm t u] at h
  exact (abs_le.mpr ⟨by linarith only [h],by linarith only [occ_shrink E u t]⟩).trans_lt hu

theorem physical_limits (S : System) (d : ℝ) (x : ℝ × ℝ) (H V : ℝ) :
    limits (pairShare S d x H V) ⊆ square ∧ IsCompact (limits (pairShare S d x H V)) ∧
      IsConnected (limits (pairShare S d x H V)) := by
  have bound (E : Set ℝ) (t : ℝ) (ht : 0 < t) : occupation E t/t ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (occ_nonneg E t) ht.le,(div_le_iff₀ ht).mpr ?_⟩
    refine (measureReal_mono inter_subset_left (by finiteness : volume (Ioc 0 t) ≠ ∞)).trans ?_
    rw [volume_real_Ioc,sub_zero,max_eq_left ht.le,one_mul]
  refine limits_connected (isCompact_Icc.prod isCompact_Icc)
    (fun t ht => ⟨bound _ t ht,bound _ t ht⟩) ?_
  intro t ht
  have hv (E : Set ℝ) : ContinuousAt (fun u => occupation E u / u) t :=
    (occ_continuous E).continuousAt.div continuousAt_id ht.ne'
  exact (hv _).prodMk_nhds (hv _)

end ThreeBody.SitnikovSize.Twin.Flex

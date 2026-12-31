import ThreeBody.SitnikovSize.NeighbourDensity

/-!
Two separated time sets cannot both have discrepancy o(√T) from half time.
A visit to each set in a time block forces a fixed gap inside that block.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set Filter Topology MeasureTheory Neighbour
open scoped ENNReal

def Separated (E G : Set ℝ) (δ : ℝ) := ∀ x ∈ E, ∀ y ∈ G, δ ≤ |x-y|

variable {E G : Set ℝ} {a b δ : ℝ}

lemma Separated.symm (h : Separated E G δ) : Separated G E δ := by
  intro x hx y hy
  rw [abs_sub_comm]
  exact h y hy x hx

lemma Separated.disjoint (h : Separated E G δ) (hd : 0 < δ) : Disjoint E G := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have := h x hx x hy
  rw [sub_self,abs_zero] at this
  exact hd.not_ge this

lemma find_event (he : occupation E a < occupation E b) : ∃ t ∈ E, t ∈ Ioc a b := by
  by_contra! h
  have hh : Ioc 0 b ∩ E ⊆ Ioc 0 a ∩ E := by
    rintro t ⟨⟨ht,hu⟩,hf⟩
    exact ⟨⟨ht,le_of_not_gt (fun hl => h t hf ⟨hl,hu⟩)⟩,hf⟩
  exact he.not_ge (measureReal_mono hh (measure_ne_top_of_subset inter_subset_left (by finiteness)))

lemma ordered_gap (hd : 0 < δ) (hs : Separated E G δ)
    {x y : ℝ} (hx : x ∈ E) (hy : y ∈ G) (hxy : x ≤ y) :
    ∃ r ≥ x, r+δ/2 ≤ y ∧ Ioc r (r+δ/2) ⊆ (E ∪ G)ᶜ := by
  let A := E ∩ Icc x y
  have he : x ∈ A := ⟨hx,le_rfl,hxy⟩
  have hn : A.Nonempty := ⟨x,he⟩
  have hb : BddAbove A := ⟨y,fun _ hz => hz.2.2⟩
  have hl := le_csSup hb he
  have hu : sSup A ≤ y-δ := by
    apply csSup_le hn
    intro z hz
    have hh := hs z hz.1 y hy
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2.2)] at hh
    linarith only [hh]
  refine ⟨sSup A,hl,by linarith only [hu,hd],?_⟩
  rintro t ⟨ht,ht'⟩ (he'|hg')
  · have hh : t ∈ A := ⟨he',hl.trans ht.le,by linarith only [ht',hu,hd]⟩
    exact ht.not_ge (le_csSup hb hh)
  · have hh : sSup A ≤ t-δ := by
      apply csSup_le hn
      intro z hz
      have hh := hs z hz.1 t hg'
      rw [abs_of_nonpos (sub_nonpos.mpr ((le_csSup hb hz).trans ht.le))] at hh
      linarith only [hh]
    linarith only [ht',hh,hd]

lemma gap_in_block (hd : 0 < δ) (hs : Separated E G δ)
    (he : occupation E a < occupation E b) (hg : occupation G a < occupation G b) :
    ∃ r ≥ a, r+δ/2 ≤ b ∧ Ioc r (r+δ/2) ⊆ (E ∪ G)ᶜ := by
  obtain ⟨x,hx,hxa,hxb⟩ := find_event he
  obtain ⟨y,hy,hya,hyb⟩ := find_event hg
  rcases le_total x y with h|h
  · obtain ⟨r,hr,hu,hg⟩ := ordered_gap hd hs hx hy h
    exact ⟨r,hxa.le.trans hr,hu.trans hyb,hg⟩
  · obtain ⟨r,hr,hu,hg⟩ := ordered_gap hd hs.symm hy hx h
    rw [union_comm] at hg
    exact ⟨r,hya.le.trans hr,hu.trans hxb,hg⟩

lemma total_time (hd : Disjoint E G) (he : MeasurableSet E) (hg : MeasurableSet G)
    {T : ℝ} (ht : 0 ≤ T) :
    occupation E T + occupation G T + occupation (E ∪ G)ᶜ T = T := by
  have h₁ : Disjoint (Ioc 0 T ∩ E) (Ioc 0 T ∩ G) :=
    hd.mono inter_subset_right inter_subset_right
  have h₂ : Disjoint (Ioc 0 T ∩ (E ∪ G)) (Ioc 0 T ∩ (E ∪ G)ᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  unfold occupation
  rw [← measureReal_union h₁ (measurableSet_Ioc.inter hg)
      (measure_ne_top_of_subset inter_subset_left (by finiteness))
      (measure_ne_top_of_subset inter_subset_left (by finiteness)),
    ← inter_union_distrib_left,← measureReal_union h₂ (measurableSet_Ioc.inter (he.union hg).compl)
      (measure_ne_top_of_subset inter_subset_left (by finiteness))
      (measure_ne_top_of_subset inter_subset_left (by finiteness)),
    ← inter_union_distrib_left,union_compl_self,inter_univ,volume_real_Ioc_of_le ht,sub_zero]

def halfError (E G : Set ℝ) (T : ℝ) :=
  max |occupation E T - T/2| |occupation G T - T/2|

lemma event_between_squares {c : ℝ} (hc : c < 1/2) (n : ℕ)
    (hl : |occupation E ((n:ℝ)^2) - (n:ℝ)^2/2| < c*n)
    (hu : |occupation E (((n:ℝ)+1)^2) - ((n:ℝ)+1)^2/2| < c*((n:ℝ)+1)) :
    occupation E ((n:ℝ)^2) < occupation E (((n:ℝ)+1)^2) := by
  linarith only [(abs_lt.mp hl).2,(abs_lt.mp hu).1,hc,
    mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α := ℝ) n)]

/-- A common positive obstruction for all pairs with the indicated separation. -/
theorem square_obstruction (hd : 0 < δ) (hs : Separated E G δ)
    (he : MeasurableSet E) (hg : MeasurableSet G) :
    ∃ᶠ n : ℕ in atTop, min (1/4:ℝ) (δ/8)*n ≤ halfError E G ((n:ℝ)^2) := by
  let c := min (1/4:ℝ) (δ/8)
  have hc : c < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have hc' : c ≤ δ/8 := min_le_right _ _
  by_contra h
  rw [not_frequently] at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hbound (n : ℕ) (hn : N ≤ n) : halfError E G ((n:ℝ)^2) < c*n := lt_of_not_ge (hN n hn)
  have hgap (n : ℕ) (hn : N ≤ n) :
      occupation (E ∪ G)ᶜ ((n:ℝ)^2) + δ/2 ≤ occupation (E ∪ G)ᶜ (((n+1:ℕ):ℝ)^2) := by
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (hbound n hn)
    have hnext := hbound (n+1) (by omega)
    rw [Nat.cast_succ] at hnext ⊢
    obtain ⟨h₃,h₄⟩ := max_lt_iff.mp hnext
    obtain ⟨r,hr,hr',hh⟩ := gap_in_block hd hs
      (event_between_squares hc n h₁ h₃) (event_between_squares hc n h₂ h₄)
    have ht := occ_step (sq_nonneg _) (hr.trans ((le_add_of_nonneg_right (half_pos hd).le).trans hr'))
      hr hr' hh
    linarith only [ht]
  have hsum (n : ℕ) (hn : N ≤ n) :
      ((n:ℝ)-N)*(δ/2) ≤ occupation (E ∪ G)ᶜ ((n:ℝ)^2) := by
    induction n, hn using Nat.le_induction with
    | base => simpa using occ_nonneg (E ∪ G)ᶜ ((N:ℝ)^2)
    | succ n hn ih =>
      have hh := hgap n hn
      rw [Nat.cast_succ] at hh ⊢
      linarith only [hh,ih]
  let m := 2*N+1
  have hm : N ≤ m := by unfold m; omega
  have hl := hsum m hm
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (hbound m hm)
  have htotal := total_time (hs.disjoint hd) he hg (sq_nonneg (m:ℝ))
  have hc'' := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) m)
  have hδ : 2*(N:ℝ)*δ < (m:ℝ)*δ := by
    exact mul_lt_mul_of_pos_right (by exact_mod_cast show 2*N < m by unfold m; omega) hd
  linarith only [hl,(abs_lt.mp h₁).1,(abs_lt.mp h₂).1,htotal,hc'',hδ]

end ThreeBody.SitnikovSize.Tracking

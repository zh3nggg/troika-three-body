import ThreeBody.SitnikovSize.SegmentStack

/-!
Removing all requests of any one of the m+1 types makes every
remaining observation exactly compatible, at all scales at once.
Thus no fixed number of request types suffices to test compatibility.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

namespace Tiles

variable {m n j i k : ℕ}

def deleted (m j : ℕ) : Schedule :=
  {p | ∃ n : ℕ, (j < m ∧ p = whole m (3^n)) ∨
      ∃ i < m, i ≠ j ∧ p = tile m i (3^n)}

def cell (m j n : ℕ) := Ioc (left m j (3^n)) (left m (j+1) (3^n))

def hits (m j : ℕ) : Set ℝ := ⋃ n : ℕ, cell m j n

lemma hits_measurable (m j : ℕ) : MeasurableSet (hits m j) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioc

lemma separated (hm : 0 < m) (hj : j ≤ m+1) (h : n < k) (i : ℕ) :
    left m j (3^n) ≤ left m i (3^k) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hj' : (j:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hj
  have ht : (3:ℝ)^(n+1) ≤ 3^k := pow_le_pow_right₀ (by norm_num) h
  have hl : (3:ℝ)^n ≥ 0 := by positivity
  calc
    left m j (3^n) ≤ 3*m*3^n := mul_le_mul_of_nonneg_right
      (by linarith only [hm',hj']) hl
    _ = m*3^(n+1) := by rw [pow_succ]; ring
    _ ≤ m*3^k := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ left m i (3^k) := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma outside_cell (hm : 0 < m) (hj : j ≤ m) (hi : i < m) (hne : i ≠ j) (n : ℕ) :
    Ioc (left m i (3^n)) (left m (i+1) (3^n)) ∩ hits m j = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro t ⟨ht,hh⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hh
  rcases lt_trichotomy n k with h|rfl|h
  · exact hk.1.not_ge (ht.2.trans (separated hm (by omega) h _))
  · rcases lt_or_gt_of_ne hne with h|h
    · exact hk.1.not_ge (ht.2.trans ((left_mono m (by positivity)).monotone
        (show i+1 ≤ j from h)))
    · exact ht.1.not_ge (hk.2.trans ((left_mono m (by positivity)).monotone
        (show j+1 ≤ i from h)))
  · exact ht.1.not_ge (hk.2.trans (separated hm (by omega) h _))

lemma inside_whole (hm : 0 < m) (hj : j < m) (n : ℕ) :
    Ioc (left m 0 (3^n)) (left m m (3^n)) ∩ hits m j = cell m j n := by
  ext t
  constructor
  · rintro ⟨ht,hh⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hh
    rcases lt_trichotomy n k with h|rfl|h
    · exact (hk.1.not_ge (ht.2.trans (separated hm (by omega) h _))).elim
    · exact hk
    · exact (ht.1.not_ge (hk.2.trans (separated hm (by omega) h _))).elim
  · intro ht
    have hu := (left_mono m (by positivity : 0 < (3:ℝ)^n)).monotone
    exact ⟨⟨(hu (Nat.zero_le _)).trans_lt ht.1,ht.2.trans (hu hj)⟩,mem_iUnion.mpr ⟨n,ht⟩⟩

lemma deleted_sub (m j : ℕ) : deleted m j ⊆ stack m := by
  rintro p ⟨n,⟨_,rfl⟩|⟨i,hi,_,rfl⟩⟩
  · exact ⟨n,Or.inl rfl⟩
  · exact ⟨n,Or.inr ⟨i,hi,rfl⟩⟩

theorem deletion_exact (hm : 0 < m) (hj : j ≤ m) :
    ∃ A : Count, ∀ p ∈ deleted m j, A p.b-A p.a = p.amount := by
  let A := clocked (hits m j) (hits_measurable m j)
  refine ⟨A,fun p hp => ?_⟩
  have h : p.a ≤ p.b := sub_nonneg.mp ((valid_stack hm _ (deleted_sub _ _ hp)).1.le)
  have he : A p.b-A p.a = mass (hits m j) p.a p.b := mass_step (hits_measurable _ _) h
  rw [he,mass]
  obtain ⟨n,⟨hl,rfl⟩|⟨i,hi,hne,rfl⟩⟩ := hp
  · rw [whole_amount hm]
    change volume.real (Ioc (left m 0 _) (left m m _) ∩ _) = _
    rw [inside_whole hm hl,cell,volume_real_Ioc,
      show left m (j+1) (3^n)-left m j (3^n) = 3^n from tile_length m j _,
      max_eq_left (by positivity)]
  · rw [tile_amount]
    change volume.real (Ioc (left m i _) (left m (i+1) _) ∩ _) = _
    rw [outside_cell hm hj hi hne]
    simp

theorem deletion_radius (hm : 0 < m) (hj : j ≤ m) : radius (deleted m j) = 0 := by
  have hv : valid (deleted m j) := fun p hp => valid_stack hm p (deleted_sub _ _ hp)
  obtain ⟨A,hA⟩ := deletion_exact hm hj
  refine le_antisymm (hv.lower le_rfl ?_) hv.radius_mem.1
  intro ε he
  refine ⟨0,A,fun p hp _ => ?_⟩
  rw [hA p hp,sub_self,abs_zero,zero_add]
  exact mul_nonneg he.le (hv _ hp).1.le

end Tiles
end ThreeBody.SitnikovSize.Twin.Segment

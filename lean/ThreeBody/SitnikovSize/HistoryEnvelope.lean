import ThreeBody.SitnikovSize.HistoryRule

/-!
Arbitrary prescribed observations. Different values at a single time
are allowed. A supremum of ramps handles gaps in the observed times
without imposing any regularity on the data.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

abbrev Data := Set (ℝ × ℝ)

def valid (D : Data) := ∀ t c, (t,c) ∈ D → 0 ≤ t ∧ c ∈ Icc (0:ℝ) 1

def compatible (D : Data) :=
  ∀ ε > 0, ∀ᶠ T in atTop, ∀ c, (T,c) ∈ D → ∀ t d, (t,d) ∈ D → t ≤ T →
    T*c-t*d ∈ Icc (-(ε*T)) (T-t+ε*T)

def permits (D : Data) (η : ℝ) :=
  ∀ ε > 0, ∀ᶠ T in atTop, ∀ c, (T,c) ∈ D → ∀ t d, (t,d) ∈ D → t ≤ T →
    T*c-t*d ∈ Icc (-(η*(T+t)+ε*T)) (T-t+(η*(T+t)+ε*T))

lemma compatible_iff_permits_zero (D : Data) : compatible D ↔ permits D 0 := by
  simp only [compatible,permits,zero_mul,zero_add]

def fitsData (D : Data) (η : ℝ) (f : ℝ → ℝ) :=
  ∀ ε > 0, ∀ᶠ T in atTop, ∀ c, (T,c) ∈ D → |f T - c| < η+ε

def offers (D : Data) (η T : ℝ) :=
  insert (0:ℝ) {v | ∃ s r : ℝ, (∃ d, (s,d) ∈ D ∧ r ≤ s*(d-η)) ∧ r ≤ s ∧
    (∀ t c, (t,c) ∈ D → t ≤ s → r ≤ t*(c+η)+(s-t)) ∧ v = r-max 0 (s-T)}

def envelope (D : Data) (η T : ℝ) := sSup (offers D η T)

def fitted (D : Data) (η T : ℝ) := envelope D η T/T

variable {D : Data} {T t c ε η : ℝ}

lemma zero_offer (D : Data) (η T : ℝ) : 0 ∈ offers D η T := Or.inl rfl

lemma offers_bdd (D : Data) (η T : ℝ) : ∀ v ∈ offers D η T, v ≤ max 0 T := by
  rintro v (rfl|⟨s,r,_,hr,_,rfl⟩)
  · exact le_max_left _ _
  · linarith only [hr,le_max_right (0:ℝ) (s-T),le_max_right (0:ℝ) T]

lemma le_envelope {v : ℝ} (h : v ∈ offers D η T) : v ≤ envelope D η T :=
  le_csSup (show BddAbove (offers D η T) from ⟨_,fun _ hv => offers_bdd D η T _ hv⟩) h

lemma envelope_le {v : ℝ} (h : ∀ u ∈ offers D η T, u ≤ v) : envelope D η T ≤ v :=
  csSup_le ⟨0,zero_offer D η T⟩ (fun _ hu => h _ hu)

lemma envelope_bounds (D : Data) (η T : ℝ) : envelope D η T ∈ Icc (0:ℝ) (max 0 T) :=
  ⟨le_envelope (zero_offer D η T),envelope_le (offers_bdd D η T)⟩

lemma envelope_step (D : Data) (η : ℝ) (ht : t ≤ T) :
    envelope D η T - envelope D η t ∈ Icc 0 (T-t) := by
  constructor
  · apply sub_nonneg.mpr
    apply envelope_le
    rintro u (rfl|⟨s,r,hs,hr,h,rfl⟩)
    · exact (envelope_bounds D η T).1
    · exact (sub_le_sub_left (max_le_max le_rfl (sub_le_sub_left ht s)) r).trans
        (le_envelope (Or.inr ⟨s,r,hs,hr,h,rfl⟩))
  · rw [sub_le_iff_le_add]
    apply envelope_le
    rintro u (rfl|⟨s,r,hs,hr,h,rfl⟩)
    · exact add_nonneg (sub_nonneg.mpr ht) (envelope_bounds D η t).1
    · have h₀ : r-max 0 (s-t) ≤ envelope D η t := le_envelope (Or.inr ⟨s,r,hs,hr,h,rfl⟩)
      have hh : max 0 (s-t) ≤ T-t+max 0 (s-T) :=
        max_le (add_nonneg (sub_nonneg.mpr ht) (le_max_left _ _))
          (by linarith only [le_max_right (0:ℝ) (s-T)])
      linarith only [h₀,hh]

lemma fitted_fractions (D : Data) (η : ℝ) : fractions (fitted D η) := by
  intro t
  obtain ⟨ha,hb⟩ := envelope_bounds D η t
  rcases le_or_gt t 0 with ht|ht
  · rw [max_eq_left ht] at hb
    simp [fitted,le_antisymm hb ha]
  · rw [max_eq_right ht.le] at hb
    exact ⟨div_nonneg ha ht.le,(div_le_iff₀ ht).mpr (by simpa)⟩

lemma fitted_exact (D : Data) (η T : ℝ) : T*fitted D η T = envelope D η T := by
  by_cases ht : T = 0
  · subst T
    have hh : envelope D η 0 = 0 :=
      le_antisymm ((envelope_bounds D η 0).2.trans (max_le le_rfl le_rfl)) (envelope_bounds D η 0).1
    simp [hh]
  · exact mul_div_cancel₀ _ ht

lemma fitted_admissible (D : Data) (η : ℝ) : admissible (fitted D η) := by
  intro ε he
  filter_upwards [eventually_gt_atTop 0] with T ht
  intro t hh
  rw [fitted_exact,fitted_exact]
  have h := envelope_step D η hh.2
  constructor <;> linarith only [h.1,h.2,mul_pos he ht]

lemma envelope_error (hv : valid D) (hq : 0 ≤ η) (he : 0 < ε) (hc : (T,c) ∈ D)
    (h : ∀ t d, (t,d) ∈ D → t ≤ T →
      T*c-t*d ∈ Icc (-(η*(T+t)+ε*T)) (T-t+(η*(T+t)+ε*T))) :
    |envelope D η T-T*c| ≤ (η+ε)*T := by
  obtain ⟨ht,hl,hu⟩ := hv _ _ hc
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    have hm : T*c-(η+ε)*T ∈ offers D η T := by
      refine Or.inr ⟨T,T*c-(η+ε)*T,⟨c,hc,?_⟩,?_,?_,by simp⟩
      · linarith only [mul_nonneg he.le ht]
      · exact (sub_le_self _ (mul_nonneg (add_nonneg hq he.le) ht)).trans
          (mul_le_of_le_one_right ht hu)
      · intro t d hd hh
        linarith only [(h t d hd hh).2]
    linarith only [le_envelope hm]
  · rw [sub_le_iff_le_add]
    apply envelope_le
    rintro u (rfl|⟨s,r,⟨d,hd,hu'⟩,_,hr,rfl⟩)
    · exact add_nonneg (mul_nonneg (add_nonneg hq he.le) ht) (mul_nonneg ht hl)
    · rcases le_total s T with hs|hs
      · linarith only [hu',(h s d hd hs).1,le_max_left (0:ℝ) (s-T)]
      · linarith only [hr _ _ hc hs,le_max_right (0:ℝ) (s-T),mul_nonneg he.le ht]

theorem permits.envelope_fits (h : permits D η) (hv : valid D) (hq : 0 ≤ η) :
    fitsData D η (fitted D η) := by
  intro ε he
  filter_upwards [h _ (half_pos he),eventually_gt_atTop 0] with T hh ht
  intro c hc
  rw [fitted,div_sub' ht.ne',abs_div,abs_of_pos ht,div_lt_iff₀ ht]
  exact (envelope_error hv hq (half_pos he) hc (hh c hc)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [he]) ht)

end ThreeBody.SitnikovSize.Twin.Flex

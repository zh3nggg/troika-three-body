import ThreeBody.SitnikovSize.NeighbourCode
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Elapsed time in E after launch and up to time T. -/
def occupation (E : Set ℝ) (T : ℝ) := volume.real (Ioc 0 T ∩ E)

def density (E : Set ℝ) (ρ : ℝ) :=
  Tendsto (fun T => occupation E T / T) atTop (𝓝 ρ)

variable {E G : Set ℝ} {a b x y T : ℝ}

lemma occ_nonneg (E : Set ℝ) (a : ℝ) : 0 ≤ occupation E a := measureReal_nonneg

lemma occ_mono (E : Set ℝ) : Monotone (occupation E) := by
  intro a b hab
  exact measureReal_mono (inter_subset_inter_left E (Ioc_subset_Ioc_right hab))
    (measure_ne_top_of_subset inter_subset_left (by finiteness))

lemma occ_step (ha : 0 ≤ a) (hab : a ≤ b) (hx : a ≤ x) (hy : y ≤ b)
    (ht : Ioc x y ⊆ E) : occupation E a + (y-x) ≤ occupation E b := by
  have hd : Disjoint (Ioc 0 a ∩ E) (Ioc x y) :=
    disjoint_left.mpr fun _ hp hq => hq.1.not_ge (hp.1.2.trans hx)
  have he : (Ioc 0 a ∩ E) ∪ Ioc x y ⊆ Ioc 0 b ∩ E := by
    rintro z (h|h)
    · exact ⟨⟨h.1.1,h.1.2.trans hab⟩,h.2⟩
    · exact ⟨⟨lt_of_le_of_lt (ha.trans hx) h.1,h.2.trans hy⟩,ht h⟩
  have h := measureReal_mono (μ := volume) he
    (measure_ne_top_of_subset inter_subset_left (by finiteness))
  rw [measureReal_union hd measurableSet_Ioc
    (measure_ne_top_of_subset inter_subset_left (by finiteness)),volume_real_Ioc] at h
  exact (add_le_add_right (le_max_left _ _) _).trans h

lemma occ_pair (hd : Disjoint E G) (hg : MeasurableSet G) (hT : 0 ≤ T) :
    occupation E T + occupation G T ≤ T := by
  have hd' : Disjoint (Ioc 0 T ∩ E) (Ioc 0 T ∩ G) :=
    hd.mono inter_subset_right inter_subset_right
  have h := measureReal_mono (μ := volume)
    (union_subset (inter_subset_left (s := Ioc 0 T) (t := E))
      (inter_subset_left (t := G)))
  rw [measureReal_union hd' (measurableSet_Ioc.inter hg)
    (measure_ne_top_of_subset inter_subset_left (by finiteness))
    (measure_ne_top_of_subset inter_subset_left (by finiteness)),
    volume_real_Ioc_of_le hT,sub_zero] at h
  exact h

variable {R C θ : ℝ} {t : ℕ → ℝ}

lemma bracket (hR : 0 < R) (hm : Monotone t) (hlo : ∀ k : ℕ, R*(k:ℝ)^3 ≤ t k)
    {j : ℕ} (hj : t j ≤ T) : ∃ k ≥ j, t k ≤ T ∧ T < t (k+1) := by
  have he : ∃ k, T < t (k+1) := by
    obtain ⟨m,hm⟩ := exists_nat_gt (T/R)
    rw [div_lt_iff₀ hR] at hm
    have hu : (m:ℝ) ≤ ((m+1:ℕ):ℝ)^3 := by
      push_cast
      nlinarith only [sq_nonneg (m:ℝ),pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3,
        Nat.cast_nonneg (α := ℝ) m]
    refine ⟨m,lt_of_lt_of_le ?_ (hlo (m+1))⟩
    linarith only [hm,mul_le_mul_of_nonneg_left hu hR.le]
  let k := Nat.find he
  have hs : T < t (k+1) := Nat.find_spec he
  have hk : j ≤ k := by
    by_contra! h
    exact hs.not_ge ((hm h).trans hj)
  refine ⟨k,hk,?_,hs⟩
  by_cases hk0 : k = 0
  · exact (hm (show k ≤ j by omega)).trans hj
  have hl : ¬T < t (k-1+1) := Nat.find_min he (show k-1 < k by omega)
  rwa [Nat.sub_add_cancel (by omega),not_lt] at hl

/-- Subquadratic observation gaps are unnecessary. Quadratic gaps suffice
when the accumulated clock is cubic. -/
lemma occ_lower (hR : 0 < R) (hC : 0 ≤ C) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hm : Monotone t) (hlo : ∀ k : ℕ, R*(k:ℝ)^3 ≤ t k)
    (hhi : ∀ k : ℕ, t k ≤ R*(k:ℝ)^3+C*((k:ℝ)+1)^2)
    (he : ∀ k : ℕ, θ*R*(k:ℝ)^3-C*((k:ℝ)+1)^2 ≤ occupation E (t k))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, θ*T-occupation E T < ε*T := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((7*R+13*C)/(ε*R))
  rw [div_lt_iff₀ (mul_pos hε hR)] at hn
  filter_upwards [eventually_ge_atTop (t (n+1))] with T ht
  obtain ⟨k,hk,ha,hb⟩ := bracket hR hm hlo ht
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast show 1 ≤ k by omega
  have h2 : (n:ℝ) ≤ k := by exact_mod_cast show n ≤ k by omega
  have h3 : 7*R+13*C < k*(ε*R) :=
    hn.trans_le (mul_le_mul_of_nonneg_right h2 (mul_pos hε hR).le)
  have h4 : 0 < (k:ℝ) := by linarith
  have h5 : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [h1]
  have h6 : ((k:ℝ)+1)^3 - (k:ℝ)^3 ≤ 7*(k:ℝ)^2 := by linarith only [h1,h5]
  have h7 : ((k:ℝ)+2)^2 ≤ 9*(k:ℝ)^2 := by linarith only [h1,h5]
  have h8 : ((k:ℝ)+1)^2 ≤ 4*(k:ℝ)^2 := by linarith only [h1,h5]
  have hub := hb.trans_le (hhi _)
  rw [Nat.cast_succ] at hub
  have low := (hlo k).trans ha
  have hh : θ*(T-R*(k:ℝ)^3) ≤ T-R*(k:ℝ)^3 :=
    mul_le_of_le_one_left (sub_nonneg.mpr low) hθ.2
  linarith only [hh,hub,(he k).trans (occ_mono E ha),
    mul_le_mul_of_nonneg_left h6 hR.le,mul_le_mul_of_nonneg_left h7 hC,
    mul_le_mul_of_nonneg_left h8 hC,mul_le_mul_of_nonneg_left low hε.le,
    mul_lt_mul_of_pos_right h3 (pow_pos h4 2)]

lemma density_of_lower (hd : Disjoint E G) (hg : MeasurableSet G)
    (he : ∀ ε > 0, ∀ᶠ T in atTop, θ*T-occupation E T < ε*T)
    (hf : ∀ ε > 0, ∀ᶠ T in atTop, (1-θ)*T-occupation G T < ε*T) :
    density E θ := by
  rw [density,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ),he ε hε,hf ε hε] with T ht hlo hhi
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ ht,sub_lt_iff_lt_add,div_lt_iff₀ ht]
  constructor <;> linarith only [hlo,hhi,occ_pair hd hg ht.le]

theorem density_pair (hR : 0 < R) (hC : 0 ≤ C) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hm : Monotone t) (hlo : ∀ k : ℕ, R*(k:ℝ)^3 ≤ t k)
    (hhi : ∀ k : ℕ, t k ≤ R*(k:ℝ)^3+C*((k:ℝ)+1)^2)
    (hd : Disjoint E G) (hE : MeasurableSet E) (hG : MeasurableSet G)
    (he : ∀ k : ℕ, θ*R*(k:ℝ)^3-C*((k:ℝ)+1)^2 ≤ occupation E (t k))
    (hg : ∀ k : ℕ, (1-θ)*R*(k:ℝ)^3-C*((k:ℝ)+1)^2 ≤ occupation G (t k)) :
    density E θ ∧ density G (1-θ) := by
  have hθ' : 1-θ ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  have ha := fun ε hε => occ_lower hR hC hθ hm hlo hhi he (ε := ε) hε
  have hb := fun ε hε => occ_lower hR hC hθ' hm hlo hhi hg (ε := ε) hε
  exact ⟨density_of_lower hd hG ha hb,density_of_lower hd.symm hE hb (by simpa using ha)⟩

end ThreeBody.SitnikovSize.Neighbour

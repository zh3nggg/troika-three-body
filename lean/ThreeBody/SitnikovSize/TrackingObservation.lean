import ThreeBody.SitnikovSize.TrackingControl
import ThreeBody.SitnikovSize.NeighbourTranslate

/-!
Square-root approximation in actual elapsed time. The observation can stop
at any instant, including the interior of a long excursion.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set Filter Topology MeasureTheory Neighbour

/-- Bounded cumulative error on the square-root scale. -/
def Follows (E : Set ℝ) (F : Target) : Prop :=
  ∃ D ≥ 0, ∀ᶠ T in atTop, |occupation E T - F T| ≤ D * √T

variable {E G : Set ℝ} {a D : ℝ} {F : Target} {t : ℕ → ℝ}

lemma translated (h : ∀ t, t ∈ G ↔ a+t ∈ E) (he : Follows E F) : Follows G F := by
  obtain ⟨D,hD,he⟩ := he
  refine ⟨2*|a|+D,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with T ht hT
  have hh : 1 ≤ √T := by simpa using Real.sqrt_le_sqrt hT
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*|a| by positivity)
  have he' := abs_le.mp (occ_translated h T)
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [hh',ht.1,ht.2,he'.1,he'.2]

lemma index_bound (hm : Monotone t) (hlo : ∀ n : ℕ, (n:ℝ)^2 ≤ 4*t n)
    {T : ℝ} (ht : t 0 ≤ T) (hT : 1 ≤ T) :
    ∃ n : ℕ, t n ≤ T ∧ T < t (n+1) ∧ (n:ℝ)+1 ≤ 3*√T := by
  have hex : ∃ n, T < t (n+1) := by
    obtain ⟨m,hh⟩ := exists_nat_gt (4*T)
    refine ⟨m,?_⟩
    have hu := hlo (m+1)
    rw [Nat.cast_succ] at hu
    linarith only [hh,hu,sq_nonneg (m:ℝ),Nat.cast_nonneg (α := ℝ) m]
  let n := Nat.find hex
  have hn : t n ≤ T := by
    by_cases hz : n = 0
    · exact (hm hz.le).trans ht
    have he : ¬T < t (n-1+1) := Nat.find_min hex (show n-1 < n by omega)
    rwa [Nat.sub_add_cancel (by omega),not_lt] at he
  have h1 : 1 ≤ √T := by simpa using Real.sqrt_le_sqrt hT
  have h2 : (n:ℝ) ≤ 2*√T := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hT)]
    linarith only [hlo n,hn]
  exact ⟨n,hn,Nat.find_spec hex,by linarith only [h1,h2]⟩

lemma lower_at_all (F : Target) (hD : 0 ≤ D) (hm : Monotone t)
    (hlo : ∀ n : ℕ, (n:ℝ)^2 ≤ 4*t n)
    (hstep : ∀ n, t (n+1)-t n ≤ D*((n:ℝ)+1))
    (hE : ∀ n, F (t n)-occupation E (t n) ≤ D*((n:ℝ)+1)) :
    ∀ᶠ T in atTop, F T - occupation E T ≤ 6*D*√T := by
  filter_upwards [eventually_ge_atTop (t 0),eventually_ge_atTop (1:ℝ)] with T ht hT
  obtain ⟨n,hn,hu,h⟩ := index_bound hm hlo ht hT
  linarith only [(F.step hn).2,hu,hstep n,hE n,occ_mono E hn,
    mul_le_mul_of_nonneg_left h hD]

lemma follows_lower (F : Target) (hD : 0 ≤ D) (hd : Disjoint E G) (hg : MeasurableSet G)
    (he : ∀ᶠ T in atTop, F T - occupation E T ≤ D*√T)
    (hf : ∀ᶠ T in atTop, F.flip T - occupation G T ≤ D*√T) :
    Follows E F := by
  refine ⟨D,hD,?_⟩
  filter_upwards [he,hf,eventually_ge_atTop (0:ℝ)] with T ha hb ht
  rw [Target.flip_apply] at hb
  rw [abs_le]
  constructor <;> linarith only [ha,hb,occ_pair hd hg ht]

lemma follows_pair (F : Target) (hD : 0 ≤ D) (hm : Monotone t)
    (hlo : ∀ n : ℕ, (n:ℝ)^2 ≤ 4*t n)
    (hstep : ∀ n, t (n+1)-t n ≤ D*((n:ℝ)+1))
    (hd : Disjoint E G) (me : MeasurableSet E) (mg : MeasurableSet G)
    (hE : ∀ n, F (t n)-occupation E (t n) ≤ D*((n:ℝ)+1))
    (hG : ∀ n, F.flip (t n)-occupation G (t n) ≤ D*((n:ℝ)+1)) :
    Follows E F ∧ Follows G F.flip := by
  have hp := lower_at_all F hD hm hlo hstep hE
  have hq := lower_at_all F.flip hD hm hlo hstep hG
  exact ⟨follows_lower F (by positivity) hd mg hp hq,
    follows_lower F.flip (by positivity) hd.symm me hq (by simpa using hp)⟩

end ThreeBody.SitnikovSize.Tracking

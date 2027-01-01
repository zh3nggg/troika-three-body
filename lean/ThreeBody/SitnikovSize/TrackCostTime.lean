import ThreeBody.SitnikovSize.TrackCostSum

/-!
For t large, n digits of sizes at most b√(t log t) with n itself at
most b√(t log t) cannot carry elapsed time t and have bounded average
logarithmic cost if b is small enough.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackCost
open Real Set Filter Topology LogTrack

variable {x B b t K L : ℝ} {n : ℕ}

lemma log_charge (hx : 1 ≤ x) (hb : x ≤ B) :
    x*Real.log B ≤ B*(Real.log x + 1) := by
  have hx' := zero_lt_one.trans_le hx
  have hb' := hx'.trans_le hb
  have hh := Real.log_le_sub_one_of_pos (div_pos hb' hx')
  rw [Real.log_div hb'.ne' hx'.ne',le_sub_iff_add_le,le_div_iff₀ hx'] at hh
  linarith only [hh,hx',mul_le_mul_of_nonneg_right hb (Real.log_nonneg hx)]

lemma total_log (u : Fin n → ℕ) (hb : ∀ j, (u j:ℝ)+1 ≤ B) :
    (∑ j, ((u j:ℝ)+1))*Real.log B ≤ B*(load u + n) := by
  have hh (j : Fin n) : ((u j:ℝ)+1)*Real.log B ≤ B*(Real.log ((u j:ℝ)+1)+1) :=
    log_charge (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hb j)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j)
  rw [← Finset.sum_mul,← Finset.mul_sum] at he
  simpa [load,Finset.sum_add_distrib] using he

lemma scale_pos (ht : 0 < t) : 0 < scale t := by
  have hh := zero_lt_one.trans_le (ell_ge ht.le)
  unfold scale
  positivity

lemma scale_sq (ht : 0 ≤ t) : scale t ^ 2 = t*ell t :=
  Real.sq_sqrt (mul_nonneg ht (zero_le_one.trans (ell_ge ht)))

lemma eventual_log (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ ell t ≤ 4*Real.log (b*scale t) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/b^2))] with t ht h₁ h₂
  have ht' := zero_lt_one.trans_le ht
  have h₃ : 1 ≤ ell t*b^2 := by
    refine (div_le_iff₀ (by positivity)).mp (h₂.trans ?_)
    unfold ell
    linarith only [Real.log_le_log ht' (show t ≤ t+1 by linarith)]
  have hs : t ≤ (b*scale t)^2 := by
    rw [mul_pow,scale_sq ht'.le]
    linarith only [mul_le_mul_of_nonneg_left h₃ ht'.le]
  have hl := Real.log_le_log ht' hs
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hu := Real.log_le_log (show 0 < t+1 by positivity)
    (show t+1 ≤ 2*t by linarith only [ht])
  rw [Real.log_mul (by norm_num) ht'.ne'] at hu
  refine ⟨ht,?_⟩
  unfold ell
  linarith only [h₁,hl,hu,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma obstruction (hK : 0 < K) (hL : 0 < L) :
    ∃ b > 0, ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, ∀ u : Fin n → ℕ,
    t ≤ K*(∑ j, ((u j:ℝ)+1)) → (n:ℝ) ≤ b*scale t →
    (∀ j, (u j:ℝ)+1 ≤ b*scale t) → L*n < load u := by
  let b := √(1/(8*K*(L+1)))
  have hb : 0 < b := by unfold b; positivity
  have he : K*(L+1)*b^2 = 1/8 := by
    unfold b
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨b,hb,?_⟩
  filter_upwards [eventual_log hb] with t ht
  intro n u hsum hn hu
  by_contra! hcon
  have ht' := zero_lt_one.trans_le ht.1
  have ht'' := zero_lt_one.trans_le (ell_ge ht'.le)
  have hp := mul_pos hb (scale_pos ht')
  have hl : 0 ≤ Real.log (b*scale t) := by linarith only [ht.2,ht'']
  have hh : t*ell t ≤ (1/2)*(t*ell t) := by
    calc
      _ ≤ 4*K*((∑ j, ((u j:ℝ)+1))*Real.log (b*scale t)) := by
        linarith only [mul_le_mul_of_nonneg_left ht.2 ht'.le,
          mul_le_mul_of_nonneg_right hsum hl]
      _ ≤ 4*K*(b*scale t*(load u+n)) :=
        mul_le_mul_of_nonneg_left (total_log u hu) (by positivity)
      _ ≤ 4*K*(b*scale t*((L+1)*(b*scale t))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hp.le
        linarith only [hcon,mul_le_mul_of_nonneg_left hn (show 0 ≤ L+1 by positivity)]
      _ = 4*(K*(L+1)*b^2)*scale t ^ 2 := by ring
      _ = _ := by rw [he,scale_sq ht'.le]; ring
  linarith only [hh,mul_pos ht' ht'']

end ThreeBody.SitnikovSize.TrackCost

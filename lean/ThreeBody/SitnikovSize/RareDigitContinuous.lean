import ThreeBody.SitnikovSize.RareDigitDimension

/-!
Round the requested exponential base upwards. The factor of two lost in
rounding is uniform for all positive crossing coefficients and both modes.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System RareFlight
open scoped ENNReal

variable {l l' : ℝ} {S : System}

lemma rounded (hl : 0 < l) (u : Bool) :
    ∃ b : ℕ, 2 ≤ b ∧ ratio b u ≤ l ∧
      3/20 * Real.exp (-(stride u/l)) ≤ exponent b := by
  let y := Real.exp (stride u/l)
  have hc : 0 < stride u := by cases u <;> norm_num [stride]
  have hy : 1 < y := Real.one_lt_exp_iff.mpr (div_pos hc hl)
  let b := ⌈y⌉₊
  have hb : y ≤ b := Nat.le_ceil y
  have hb' : 1 < (b:ℝ) := hy.trans_le hb
  have hn : 2 ≤ b := by exact_mod_cast hb'
  have hu : (b:ℝ) < y+1 := Nat.ceil_lt_add_one (zero_le_one.trans hy.le)
  have hj : (b:ℝ) ≤ 2*y := by linarith
  refine ⟨b,hn,?_,?_⟩
  · have hh := Real.log_le_log (zero_lt_one.trans hy) hb
    unfold y at hh
    rw [Real.log_exp] at hh
    rw [ratio,div_le_iff₀ (log_pos_of_base hn),mul_comm]
    exact (div_le_iff₀ hl).mp hh
  · have h₀ : 0 < (b:ℝ) := zero_lt_one.trans hb'
    have h₁ : 0 < y := zero_lt_one.trans hy
    rw [Real.exp_neg,← div_eq_mul_inv,exponent]
    change 3/20 / y ≤ 3/(10*(b:ℝ))
    rw [div_le_div_iff₀ h₁ (by positivity)]
    linarith only [hj]

lemma sparse_inclusion (hl : l ≤ l') (d : ℝ) :
    sparsePlane S d l ⊆ sparsePlane S d l' := by
  rintro _ ⟨p,⟨hp,hs⟩,rfl⟩
  exact ⟨p,⟨hp,fun v hv => hs v (hl.trans_lt hv)⟩,rfl⟩

theorem speed_continuous (g : S.Gates) (h : S.Symmetric) (hl : 0 < l) (u : Bool)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (3/20 * Real.exp (-(stride u/l))) ≤ dimH
      (speeds S a l u ∩ Ioo (S.speed a-ε) (S.speed a)) := by
  obtain ⟨b,hb,hr,he⟩ := rounded hl u
  refine (ENNReal.ofReal_le_ofReal he).trans ((speed_bound g h hb u a hε).trans (dimH_mono ?_))
  rintro v ⟨⟨hv,ho,hs,hp⟩,hi⟩
  exact ⟨⟨hv,ho,fun z hz => hs z (hr.trans_lt hz),hp⟩,hi⟩

theorem free_continuous (g : S.Gates) (h : S.Symmetric) (hl : 0 < l) (d : ℝ)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1 + 3/20 * Real.exp (-(1/l))) ≤ dimH (U ∩ sparsePlane S d l) := by
  obtain ⟨b,hb,hr,he⟩ := rounded hl false
  refine (ENNReal.ofReal_le_ofReal (add_le_add_right he 1)).trans
    ((free_lower g h hb d hu hn).trans (dimH_mono ?_))
  exact inter_subset_inter (Subset.refl _) (sparse_inclusion hr d)

theorem preferred_continuous (g : S.Gates) (h : S.Symmetric) (hl : 0 < l) (d : ℝ)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hn : (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty) :
    ENNReal.ofReal (1 + 3/20 * Real.exp (-(2/l))) ≤ dimH
      (U ∩ (sparsePlane S d l ∩ {x | preferred S d x})) := by
  obtain ⟨b,hb,hr,he⟩ := rounded hl true
  refine (ENNReal.ofReal_le_ofReal (add_le_add_right he 1)).trans
    ((preferred_lower g h hb d hu hn).trans (dimH_mono ?_))
  exact inter_subset_inter (Subset.refl _) (inter_subset_inter (sparse_inclusion hr d)
    (Subset.refl _))

end ThreeBody.SitnikovSize.RareDigit

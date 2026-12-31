import ThreeBody.SitnikovSize.TrackingInverse

/-!
The factor two in each inverse step pays more than the linear cost
of the first different digit. The inverse Hölder coefficient therefore
tends to zero uniformly, without any continuity of the orbit selector.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.FineTrack
open Real Set Tracking ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System

private lemma quadratic (n : ℕ) : ((n:ℝ)+1)^2 ≤ 4*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have h' : (2:ℝ) ≤ n := by exact_mod_cast h
      rw [pow_succ (2:ℝ) n,Nat.cast_succ]
      nlinarith only [ih,h',mul_self_nonneg ((n:ℝ)-2)]
    · have ht : n < 2 := by omega
      interval_cases n <;> norm_num

lemma eventual_cost {D ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, D*((n:ℝ)+1) ≤ ε*2^n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4*D/ε)
  refine ⟨N,fun n hn => ?_⟩
  have hh : 4*D < ((n:ℝ)+1)*ε :=
    (div_lt_iff₀ hε).mp (hN.trans (by
      have hh' : (N:ℝ) ≤ n := by exact_mod_cast hn
      linarith only [hh']))
  have he := mul_le_mul_of_nonneg_right hh.le (show 0 ≤ (n:ℝ)+1 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_left (quadratic n) hε.le]

lemma finite_prefix {D : ℝ} (hD : 1 ≤ D) (N : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ η > 0, ∀ δ : ℕ → ℝ, δ 0 ≤ η →
    (∀ n, δ (n+1) ≤ D*2^n*δ n) → ∀ n ≤ N, δ n < C := by
  induction N generalizing C with
  | zero =>
    exact ⟨C/2,by positivity,fun δ h _ n hn => by
      rw [Nat.eq_zero_of_le_zero hn]
      linarith only [h,hC]⟩
  | succ N ih =>
    have h : 1 ≤ D * 2^N :=
      one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by norm_num))
    have hp := zero_lt_one.trans_le h
    obtain ⟨η,hη,hh⟩ := ih (C/(D*2^N)) (div_pos hC hp)
    refine ⟨η,hη,fun δ h₀ hs n hn => ?_⟩
    by_cases hn' : n ≤ N
    · exact (hh δ h₀ hs n hn').trans_le (div_le_self hC.le h)
    · rw [show n = N+1 by omega]
      exact (hs N).trans_lt ((lt_div_iff₀' hp).mp (hh δ h₀ hs N le_rfl))

variable {A R : ℝ} (B : Family A) (F : Target)

lemma linear_cost (hA : 1 ≤ A) (R : ℝ) (x : UnitI) (n : ℕ) :
    weight A (word B F R x n) ≤ B.decoder * ((n:ℝ)+1) := by
  have hn : (word B F R x n:ℝ)+1 ≤ B.C*((n:ℝ)+1) := by
    exact_mod_cast (word_valid B F R x).upper n
  rw [weight_eq hA,Family.decoder,mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (rpow_nonneg (zero_le_one.trans hA) _)

theorem decode (R : ℝ) (hA : 1 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {x y : UnitI} (δ : ℕ → ℝ)
    (_hn : ∀ n, 0 ≤ δ n)
    (_hs : ∀ n, δ (n+1) ≤ max (weight A (word B F R x n)) (weight A (word B F R y n)) * δ n)
    (_hd : ∀ n, word B F R x n ≠ word B F R y n → 1 ≤ δ n ∨ 1 ≤ δ (n+1)), δ 0 ≤ η →
    gap x y ≤ ε * δ 0 := by
  obtain ⟨N,hN⟩ := eventual_cost (D := B.decoder) hε
  obtain ⟨η,hη,hprefix⟩ := finite_prefix (decoder_ge B hA) N 1 zero_lt_one
  refine ⟨η,hη,?_⟩
  intro x y δ hn hs hd hδ
  have hh (n : ℕ) : δ (n+1) ≤ B.decoder*2^n*δ n :=
    (hs n).trans (mul_le_mul_of_nonneg_right
      (max_le (word_cost B F hA R x n) (word_cost B F hA R y n)) (hn n))
  have hsmall := hprefix δ hδ hh
  by_contra! hcon
  let G (n : ℕ) := gap (run B F R x n).2 (run B F R y n).2
  have hbad (n : ℕ) :
      (run B F R x n).1 = (run B F R y n).1 ∧
      ε * 2^n * δ n < G n ∧ 2^n * gap x y ≤ G n := by
    induction n with
    | zero => exact ⟨rfl,by rw [pow_zero,mul_one]; exact hcon,by rw [pow_zero,one_mul]; exact le_rfl⟩
    | succ n ih =>
      have he : word B F R x n = word B F R y n := by
        by_contra hne
        have hlarge : N ≤ n := by
          by_contra! hu
          rcases hd n hne with h|h
          · exact (hsmall n hu.le).not_ge h
          · exact (hsmall (n+1) hu).not_ge h
        have hbound := hN n hlarge
        have h₁ : 1 ≤ ε * 2^n * δ n := by
          rcases hd n hne with h|h
          · have he := (weight_ge hA _).trans ((linear_cost B F hA R x n).trans hbound)
            exact one_le_mul_of_one_le_of_one_le he h
          · exact h.trans ((hs n).trans (mul_le_mul_of_nonneg_right
              ((max_le (linear_cost B F hA R x n) (linear_cost B F hA R y n)).trans hbound)
              (hn n)))
        exact (h₁.trans_lt ih.2.1).not_ge (gap_le _ _)
      obtain ⟨hu,hg⟩ := common B F R x y n ih.1 he
      have ha := hs n
      rw [← he,max_self] at ha
      have hw := weight_ge hA (word B F R x n)
      change 2 * weight A (word B F R x n) * G n ≤ G (n+1) at hg
      refine ⟨hu,?_,?_⟩
      · rw [pow_succ]
        have h₁ := mul_le_mul_of_nonneg_left ha
          (show 0 ≤ ε * 2^n from mul_nonneg hε.le (by positivity))
        have h₂ := mul_lt_mul_of_pos_left ih.2.1 (zero_lt_one.trans_le hw)
        linarith only [hg,h₁,h₂]
      · rw [pow_succ]
        have h₁ := mul_le_mul_of_nonneg_right hw (show 0 ≤ G n from gap_nonneg _ _)
        linarith only [hg,h₁,ih.2.2]
  have hp := lt_of_le_of_lt (mul_nonneg hε.le (hn 0)) hcon
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1/gap x y) (show (1:ℝ) < 2 by norm_num)
  exact ((div_lt_iff₀ hp).mp h).not_ge ((hbad n).2.2.trans (gap_le _ _))

end ThreeBody.SitnikovSize.FineTrack

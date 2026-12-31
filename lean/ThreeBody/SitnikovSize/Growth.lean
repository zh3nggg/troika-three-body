import ThreeBody.SitnikovSize.Split
import ThreeBody.SitnikovSize.Energy

/-! A polynomial modulus on the full high part of a first flight. -/
noncomputable section
open Real Set ThreeBody.Sitnikov
namespace ThreeBody.SitnikovSize

variable {S : System} {d T : ℝ} {z v w u : ℝ → ℝ}

lemma Q_nonneg (z v w u : ℝ → ℝ) (s : ℝ) : 0 ≤ diffQ z v w u s := by
  unfold diffQ Q
  positivity

namespace Passage
variable (P : Passage S z v T)

lemma peak_ge : 1 ≤ z P.peak := by
  have hh := P.inside P.peak ⟨P.enter_peak, P.peak_leave⟩
  linarith [hh.1, cut_ge S]

lemma bounds {i : ℝ} (hi : i ∈ Icc P.enter P.leave) :
    (0 ≤ log (z i - 1) ∧ log (z i - 1) ≤ log (z P.peak)) ∧
    (0 ≤ cut S / (z i - 1) ∧ cut S / (z i - 1) ≤ 1) ∧
    -1 ≤ b (z i - 1) * v i ∧ b (z i - 1) * v i ≤ 1 := by
  obtain ⟨h1,h2⟩ := P.inside i hi
  have hc := cut_ge S
  have hp : 0 < z i - 1 := by linarith
  exact ⟨⟨log_nonneg (by linarith), log_le_log hp h2⟩,
    ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr h1⟩, abs_le.mp (P.speed i hi)⟩

lemma up_estimate (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    {i : ℝ} (hi : i ∈ Icc P.enter P.peak)
    (htube : ∀ j ∈ Ioo P.enter i, |z j - w j| ≤ 1) :
    diffQ z v w u i ≤ diffQ z v w u P.enter * (exp 25 * z P.peak ^ 4) := by
  have hsub : Icc P.enter i ⊆ Icc P.enter P.leave := Icc_subset_Icc_right (hi.2.trans P.peak_leave)
  refine (leg_estimate hz hw (σ := 1) hi.1 (fun j hj => (P.inside j (hsub hj)).1)
    (fun j hj => P.speed j (hsub hj)) (fun j hj => ?_) htube).trans ?_
  · have h1 := P.up j ⟨hj.1, hj.2.trans hi.2⟩
    rw [one_mul, abs_of_nonneg (mul_nonneg (show 0 ≤ b (z j - 1) from sqrt_nonneg _) h1)]
  · apply mul_le_mul_of_nonneg_left _ (Q_nonneg _ _ _ _ _)
    have hpp : 0 < z P.peak := by linarith [P.peak_ge]
    have h0 := P.bounds (hsub (show P.enter ∈ Icc P.enter i from ⟨le_rfl, hi.1⟩))
    have h1 := P.bounds (hsub (show i ∈ Icc P.enter i from ⟨hi.1, le_rfl⟩))
    have he : z P.peak ^ 4 = exp ((4 : ℕ) * log (z P.peak)) := by
      rw [exp_natCast_mul, exp_log hpp]
    rw [he, ← exp_add, exp_le_exp]
    unfold budget
    push_cast
    linarith

lemma down_estimate (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    {i : ℝ} (hi : i ∈ Icc P.peak P.leave)
    (htube : ∀ j ∈ Ioo P.peak i, |z j - w j| ≤ 1) :
    diffQ z v w u i ≤ diffQ z v w u P.peak * (exp 25 * z P.peak) := by
  have hsub : Icc P.peak i ⊆ Icc P.enter P.leave := Icc_subset_Icc P.enter_peak hi.2
  refine (leg_estimate hz hw (σ := -1) hi.1 (fun j hj => (P.inside j (hsub hj)).1)
    (fun j hj => P.speed j (hsub hj)) (fun j hj => ?_) htube).trans ?_
  · have h1 := P.down j ⟨hj.1, hj.2.trans hi.2⟩
    rw [neg_one_mul, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b (z j - 1) from sqrt_nonneg _) h1)]
  · apply mul_le_mul_of_nonneg_left _ (Q_nonneg _ _ _ _ _)
    have hpp : 0 < z P.peak := by linarith [P.peak_ge]
    have h0 := P.bounds (hsub (show P.peak ∈ Icc P.peak i from ⟨le_rfl, hi.1⟩))
    have h1 := P.bounds (hsub (show i ∈ Icc P.peak i from ⟨hi.1, le_rfl⟩))
    refine le_trans (b := exp (25 + log (z P.peak))) ?_ (by rw [exp_add, exp_log hpp])
    rw [exp_le_exp]
    unfold budget
    linarith

lemma high_estimate (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    {i : ℝ} (hi : i ∈ Icc P.enter P.leave)
    (htube : ∀ j ∈ Ioo P.enter i, |z j - w j| ≤ 1) :
    diffQ z v w u i ≤ diffQ z v w u P.enter * (exp 25 ^ 2 * z P.peak ^ 5) := by
  have hp : 0 < z P.peak := by linarith [P.peak_ge]
  have h1 : 1 ≤ exp 25 * z P.peak :=
    one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num)) P.peak_ge
  rw [show exp 25 ^ 2 * z P.peak ^ 5 =
    exp 25 * z P.peak ^ 4 * (exp 25 * z P.peak) by ring, ← mul_assoc]
  rcases le_total i P.peak with hi' | hi'
  · exact (P.up_estimate hz hw ⟨hi.1, hi'⟩ htube).trans
      (le_mul_of_one_le_right (mul_nonneg (Q_nonneg _ _ _ _ _) (by positivity)) h1)
  · have h2 := P.up_estimate hz hw ⟨P.enter_peak, le_rfl⟩
      fun j hj => htube _ ⟨hj.1, hj.2.trans_le hi'⟩
    have h3 := P.down_estimate hz hw ⟨hi', hi.2⟩
      fun j hj => htube _ ⟨P.enter_peak.trans_lt hj.1, hj.2⟩
    exact h3.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

end Passage

def cost (T : ℝ) := (3 * T) ^ (5 / 3 : ℝ)

lemma cost_ge {T : ℝ} (hT : 1 ≤ T) : 1 ≤ cost T :=
  Real.one_le_rpow (by linarith) (by norm_num)

lemma cost_mono {T U : ℝ} (hT : 0 ≤ T) (h : T ≤ U) : cost T ≤ cost U :=
  Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)

lemma Passage.cost_squared (P : Passage S z v T) : z P.peak ^ 5 ≤ cost T ^ 2 := by
  have ht := P.enter_nonneg.trans (P.enter_peak.trans (P.peak_leave.trans P.leave_end))
  have hz : 0 < z P.peak := by linarith [P.peak_ge]
  have hc : cost T ^ 3 = (3 * T) ^ 5 := by
    unfold cost
    rw [← Real.rpow_mul_natCast (by positivity), show (5 / 3 : ℝ) * (3 : ℕ) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (sq_nonneg _)
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← pow_mul (cost T), Nat.mul_comm 2 3, pow_mul, hc]
  exact (pow_le_pow_left₀ (by positivity) P.height 5).trans_eq (by ring)

/-- First contact argument for an estimate which is valid in a unit tube. -/
lemma stay_close {a c e : ℝ} {D : ℝ → ℝ} (hac : a ≤ c) (he : e < 1)
    (hc : Continuous D)
    (h : ∀ i ∈ Icc a c, (∀ j ∈ Ioo a i, D j ≤ 1) → D i ≤ e) : D c ≤ e := by
  apply h c ⟨hac, le_rfl⟩
  intro i hi
  by_contra! hcon
  let U := Icc a c ∩ D ⁻¹' Ici 1
  have hn : U.Nonempty := ⟨i, Ioo_subset_Icc_self hi, hcon.le⟩
  have hb : BddBelow U := ⟨a, fun _ hj => hj.1.1⟩
  have hu : IsClosed U := isClosed_Icc.inter (isClosed_Ici.preimage hc)
  have h0 := hu.csInf_mem hn hb
  have h1 := h (sInf U) h0.1 fun j hj => by
    by_contra! hbad
    exact hj.2.not_ge (csInf_le hb ⟨⟨hj.1.le, hj.2.le.trans h0.1.2⟩, hbad.le⟩)
  exact (h1.trans_lt he).not_ge h0.2

def amplify (S : System) := (1 + scale (cut S)) * exp 25

lemma amplify_ge (S : System) : 1 ≤ amplify S := by
  have h := scale_pos (show 0 < cut S by linarith [cut_ge S])
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_exp (by norm_num))

def sep (z v w u : ℝ → ℝ) (i : ℝ) := dist (z i, v i) (w i, u i)

lemma Passage.high_exit (P : Passage S z v T) (hz : Motion S.c d z v) (hw : Motion S.c d w u)
    (hsmall : sep z v w u P.enter * (amplify S * cost T) < 1) :
    sep z v w u P.leave ≤ sep z v w u P.enter * (amplify S * cost T) := by
  have hc : 0 < cut S := by linarith [cut_ge S]
  have hs := scale_pos hc
  have ht := P.enter_nonneg.trans (P.enter_peak.trans (P.peak_leave.trans P.leave_end))
  have hct : 0 ≤ cost T := by unfold cost; positivity
  have hA := amplify_ge S
  have hd : 0 ≤ sep z v w u P.enter := dist_nonneg
  have hstart : diffQ z v w u P.enter ≤ (sep z v w u P.enter * (1 + scale (cut S))) ^ 2 := by
    let x := z P.enter - w P.enter
    let y := v P.enter - u P.enter
    let D := sep z v w u P.enter
    have h1 : |x| ≤ D := by
      unfold D sep x
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_left _ _
    have h2 : |y| ≤ D := by
      unfold D sep y
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_right _ _
    unfold diffQ Q
    rw [P.startHeight]
    change x ^ 2 + (scale (cut S) * y) ^ 2 ≤ (D * (1 + scale (cut S))) ^ 2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3 h4
    linarith only [h3, mul_le_mul_of_nonneg_left h4 (sq_nonneg (scale (cut S))),
      mul_nonneg (sq_nonneg D) hs.le]
  apply stay_close (D := sep z v w u) (P.enter_peak.trans P.peak_leave) hsmall
    ((hz.continuous_z.prodMk hz.continuous_v).dist (hw.continuous_z.prodMk hw.continuous_v))
  intro i hi htube
  have hh := P.high_estimate hz hw hi fun j hj => by
    have hj1 := htube j hj
    rw [sep, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hj1
    exact (le_max_left _ _).trans hj1
  have hp := P.peak_ge
  have hp' : 0 < z P.peak := by linarith
  have hh' : diffQ z v w u i ≤ (sep z v w u P.enter * (amplify S * cost T)) ^ 2 := by
    refine hh.trans ((mul_le_mul hstart (mul_le_mul_of_nonneg_left P.cost_squared
      (sq_nonneg (exp 25))) (by positivity) (sq_nonneg _)).trans_eq ?_)
    unfold amplify
    ring
  have hr : 2 ≤ z i - 1 := (cut_ge S).trans (P.inside i hi).1
  have hl : 1 ≤ scale (z i - 1) := by
    have h1 : 1 ≤ b (z i - 1) := le_sqrt_of_sq_le (by linarith)
    exact one_le_mul_of_one_le_of_one_le (by linarith) h1
  have hb : 0 ≤ sep z v w u P.enter * (amplify S * cost T) :=
    mul_nonneg hd (mul_nonneg (by linarith) hct)
  rw [sep, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  unfold diffQ Q at hh'
  refine max_le (abs_le_of_sq_le_sq (by linarith [sq_nonneg (scale (z i - 1) * (v i - u i))]) hb) ?_
  have hsq := pow_le_pow_left₀ zero_le_one hl 2
  apply abs_le_of_sq_le_sq _ hb
  linarith only [hh', sq_nonneg (z i - w i),
    mul_le_mul_of_nonneg_right hsq (sq_nonneg (v i - u i))]

end ThreeBody.SitnikovSize

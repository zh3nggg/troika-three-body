import ThreeBody.SitnikovSize.TrackLossLog

/-!
A running error and the missed time obey a product lower bound if
the logarithmic digit averages remain bounded. The scalar argument
allows a last flight observed only in part.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackProduct
open Real Set Filter Topology MeasureTheory

lemma piece_log {x d D K : ℝ} (hd : 1 ≤ d) (hD : 0 < D)
    (hx : 0 ≤ x) (hu : x ≤ D) (hk : x ≤ K*d) :
    x*Real.log D ≤ D*(Real.log d+K) := by
  have hd' := zero_lt_one.trans_le hd
  have h := Real.log_le_sub_one_of_pos (div_pos hD hd')
  rw [Real.log_div hD.ne' hd'.ne'] at h
  have hh : x*(D/d) ≤ D*K := by
    rw [← mul_div_assoc,div_le_iff₀ hd']
    linarith only [mul_le_mul_of_nonneg_right hk hD.le]
  linarith only [mul_le_mul_of_nonneg_left h hx,hh,
    mul_le_mul_of_nonneg_right hu (Real.log_nonneg hd),hx]

def coefficient (δ L K : ℝ) : ℝ := δ^2/(128*(L+K))

lemma coefficient_pos {δ L K : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hK : 0 < K) :
    0 < coefficient δ L K := by
  unfold coefficient
  positivity

lemma product_bound {T t W M n a b δ L K : ℝ}
    (hT : 1 ≤ T) (hlog : 2 ≤ Real.log T) (ht : T ≤ 2*t)
    (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ) (hd : δ ≤ 1) (ha : a ∈ Ioc (0:ℝ) 1)
    (hb : b ≤ W) (hn : 1 ≤ n) (hm : n*δ ≤ M) (he : M ≤ 2*W)
    (hdur : ∀ D > 0, 2*W+b ≤ a*D → t ≤ D*(n+1) ∧
      t*Real.log D ≤ D*((L+K)*(n+1))) :
    coefficient δ L K*a*(T*LogTrack.ell T) ≤ W*M := by
  have hM : 0 < M := (mul_pos (zero_lt_one.trans_le hn) hδ).trans_le hm
  have hW : 0 < W := by linarith only [hM,he]
  have ha' := ha.1
  let D := 8*W/(a*δ)
  have hD : 0 < D := by unfold D; positivity
  have hd' : a*δ*D = 8*W := by
    unfold D
    rw [mul_div_cancel₀ _ (mul_pos ha' hδ).ne']
  have hu : 2*W+b ≤ a*D := by
    linarith only [hb,hW,hd',mul_le_mul_of_nonneg_right hd (mul_pos ha' hD).le]
  obtain ⟨hl,hh⟩ := hdur D hD hu
  have hcount : (n+1)*δ ≤ 2*M := by
    linarith only [hm,mul_le_mul_of_nonneg_right hn hδ.le]
  have hn' : 2*(n+1) ≤ D := by
    apply le_of_mul_le_mul_right _ hδ
    linarith only [hcount,he,hd',mul_le_mul_of_nonneg_right ha.2 (mul_pos hδ hD).le]
  have hsq : T ≤ D^2 := by
    linarith only [ht,hl,mul_le_mul_of_nonneg_left hn' hD.le]
  have hT' := zero_lt_one.trans_le hT
  have h₁ := Real.log_le_log hT' hsq
  rw [Real.log_pow,Nat.cast_ofNat] at h₁
  have h₂ := Real.log_le_log (show 0 < T+1 by positivity)
    (show T+1 ≤ 2*T by linarith only [hT])
  rw [Real.log_mul (by norm_num) hT'.ne'] at h₂
  have h₃ : LogTrack.ell T ≤ 4*Real.log D := by
    unfold LogTrack.ell
    linarith only [hlog,h₁,h₂,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have he' : T*LogTrack.ell T ≤ 8*(D*((L+K)*(n+1))) := by
    linarith only [mul_le_mul_of_nonneg_left h₃ hT'.le,
      mul_le_mul_of_nonneg_right ht (show 0 ≤ Real.log D by linarith only [hlog,h₁]),hh]
  apply le_trans (mul_le_mul_of_nonneg_left he'
    (mul_pos (coefficient_pos hδ hL hK) ha').le)
  calc
    _ = W*((n+1)*δ)/2 := by
      unfold coefficient D
      field_simp
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hcount hW.le]

end ThreeBody.SitnikovSize.TrackProduct

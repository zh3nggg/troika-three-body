import ThreeBody.SitnikovSize.NeighbourDimension

/-!
Independent limiting time proportions at the two ends of the same orbit.
For the reversed launch the height changes sign, so its target for the
positive end is the complement of the physical backward target.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System
open scoped ENNReal

def paired (S : System) (α β : ℝ) : Set Start :=
  {p | p ∈ directed S α ∩ S.oscillatory ∧
       rev p ∈ directed S (1-β) ∩ S.oscillatory}

def prepend (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => u n

variable {S : System} {R W θ α β s : ℝ} {p q : Start} {u : ℕ → ℕ}

lemma tail_tracks (h : Tracks S R W p (prepend u)) : Tracks S R W (S.land p) u := by
  intro i
  have ha := h (i+1)
  rw [Function.iterate_succ_apply] at ha
  exact ha

lemma prepend_directed (w : Window S R W) {P : ℕ → ℝ} {F : Plan P θ} {x : UnitI}
    (hθ : θ ∈ Icc (0:ℝ) 1) (h : Tracks S R W p (prepend (F.F.code x))) :
    p ∈ directed S θ ∩ S.oscillatory :=
  guided_orbit w hθ (h 0).1 (tail_tracks h)

lemma prepend_inverse (w : Window S R W) (hs : 0 < s)
    (F : Plan (fun i => factor w.A i ^ s) θ) {x y : UnitI}
    (hp : Tracks S R W p (prepend (F.F.code x)))
    (hq : Tracks S R W q (prepend (F.F.code y))) :
    gap x y ≤ (F.F.constant * factor w.A 0 ^ s) * truncated p q ^ s := by
  have hu := w.step p q 0 0 (hp 0) (hq 0)
  rw [max_self] at hu
  have hv := w.inverse_holder hs F.F (tail_tracks hp) (tail_tracks hq)
  have hc := zero_lt_one.trans_le F.F.constant_ge
  have h := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (truncated_nonneg _ _) hu hs.le) hc.le
  rw [Real.mul_rpow (zero_le_one.trans (factor_ge w.A_ge _)) (truncated_nonneg _ _),
    ← mul_assoc] at h
  exact hv.trans h

lemma paired_bound (w : Window S R W)
    (realise : ∀ u v : ℕ → ℕ, ∃ p : Start, Tracks S R W p u ∧ Tracks S R W (rev p) v)
    (hs : 0 < s) (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1)
    (F : Plan (fun i => factor w.A i ^ s) α)
    (G : Plan (fun i => factor w.A i ^ s) (1-β)) :
    ENNReal.ofReal (s+s) ≤ dimH (paired S α β) := by
  choose f ha hb using fun i : UnitI × UnitI =>
    realise (prepend (F.F.code i.1)) (prepend (G.F.code i.2))
  have hβ' : 1-β ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hβ.2,sub_le_self _ hβ.1⟩
  have hfactor := zero_lt_one.trans_le (factor_ge w.A_ge 0)
  have hf := mul_pos (zero_lt_one.trans_le F.F.constant_ge) (rpow_pos_of_pos hfactor s)
  have hg := mul_pos (zero_lt_one.trans_le G.F.constant_ge) (rpow_pos_of_pos hfactor s)
  refine dimension_square hs hs hf hg f (fun i => ?_) (fun i j => ?_) (fun i j => ?_)
  · exact ⟨prepend_directed w hα (ha i),prepend_directed w hβ' (hb i)⟩
  · have h := prepend_inverse w hs F (ha i) (ha j)
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hf.le)
  · have h := prepend_inverse w hs G (hb i) (hb j)
    rw [truncated_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hg.le)

theorem paired_dimension (g : S.Gates) (H : S.Symmetric) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ α ∈ Icc (0:ℝ) 1, ∀ β ∈ Icc (0:ℝ) 1,
      ENNReal.ofReal (s+s) ≤ dimH (paired S α β) := by
  obtain ⟨k,hk⟩ := g.prescribed_two_sided H
  obtain ⟨R₀,hR⟩ := window_exists H (sub_nonneg.mpr g.lt.le)
  obtain ⟨K,hK⟩ := exists_nat_ge (max (k:ℝ) (R₀/(2*π)))
  have hkK : k ≤ K := by exact_mod_cast (le_max_left _ _).trans hK
  have hR' := (div_le_iff₀ two_pi_pos).mp ((le_max_right _ _).trans hK)
  obtain ⟨w⟩ := hR (2*π*K) (by linarith)
  obtain ⟨s,hs,h⟩ := plans w.A_ge
  refine ⟨s,hs,fun α hα β hβ => ?_⟩
  obtain ⟨F⟩ := h α hα
  obtain ⟨G⟩ := h (1-β) ⟨sub_nonneg.mpr hβ.2,sub_le_self _ hβ.1⟩
  refine paired_bound w ?_ (by linarith only [hs.1] : 0 < s) hα hβ F G
  intro u v
  obtain ⟨p,_,hu,hv⟩ := both_realise g H hkK hk u v
  exact ⟨p,hu,hv⟩

end ThreeBody.SitnikovSize.Neighbour

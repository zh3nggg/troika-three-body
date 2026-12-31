import ThreeBody.SitnikovSize.TrackingDimension

/-! Independent prescribed cumulative functions on the same initial state. -/
noncomputable section
namespace ThreeBody.SitnikovSize.Tracking
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour
open scoped ENNReal

def joint (S : System) (F G : Target) : Set Start :=
  {p | p ∈ controlled S F ∩ S.oscillatory ∧
     rev p ∈ controlled S G.flip ∩ S.oscillatory}

def both (S : System) (d : ℝ) (F G : Target) : Set (ℝ × ℝ) :=
  {x | x ∈ bothPlane S.c d ∧ records S d x 1 F ∧ records S d x (-1) G}

variable {S : System} {R W : ℝ} {p q : Start} {F G : Target} {x y : UnitI} {g : S.Gates}

lemma backward_records (h : S.Symmetric) (hp : rev p ∈ controlled S G.flip) (d : ℝ) :
    records S d (S.stateAt d p) (-1) G := by
  intro H hH V hV
  obtain ⟨hu,hl⟩ := hp H hH V hV
  rw [Target.flip_flip] at hl
  refine ⟨translated (backward_region h d p 1 H V) hl,?_⟩
  have he := backward_region h d p (-1) H V
  simp only [neg_neg] at he
  exact translated he hu

lemma joint_state (h : S.Symmetric) (d : ℝ) (F G : Target) :
    S.stateAt d '' joint S F G ⊆ both S d F G := by
  rintro _ ⟨p,⟨⟨ha,hf⟩,⟨hb,hr⟩⟩,rfl⟩
  have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
  exact ⟨(mem_bothPlane_of_trace hx).mpr ⟨mem_oscillatory_iff.mp hf,
    past_rev h (mem_oscillatory_iff.mp hr)⟩,forward_records ha d,backward_records h hb d⟩

lemma padded (w : Window S R W) (B : Family w.A)
    (h : Tracks S R W p (prepend (word B F R x))) : p ∈ controlled S F ∩ S.oscillatory :=
  controlled_launch w B (h 0).1 (tail_tracks h)

lemma padded_inverse (w : Window S R W) (B : Family w.A)
    (hp : Tracks S R W p (prepend (word B F R x)))
    (hq : Tracks S R W q (prepend (word B F R y))) :
    gap x y ≤ (B.decoder * factor w.A 0 ^ exponent) * truncated p q ^ exponent := by
  have hu := w.step p q 0 0 (hp 0) (hq 0)
  rw [max_self] at hu
  have hv := inverse w B F (tail_tracks hp) (tail_tracks hq)
  have hc := zero_lt_one.trans_le (decoder_ge B w.A_ge)
  have h := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (truncated_nonneg _ _) hu exponent_pos.le) hc.le
  rw [Real.mul_rpow (zero_le_one.trans (factor_ge w.A_ge _)) (truncated_nonneg _ _),
    ← mul_assoc] at h
  exact hv.trans h

theorem joint_bound (u : Setup g) (F G : Target) :
    ENNReal.ofReal (6/5) ≤ dimH (joint S F G) := by
  let R := 2*π*u.K
  choose f ha hb using fun i : UnitI × UnitI =>
    u.realise (prepend (word u.B F R i.1)) (prepend (word u.B G.flip R i.2))
  have hfactor := zero_lt_one.trans_le (factor_ge u.w.A_ge 0)
  have hd := zero_lt_one.trans_le (decoder_ge u.B u.w.A_ge)
  have hf := mul_pos hd (rpow_pos_of_pos hfactor exponent)
  rw [show (6/5:ℝ) = exponent+exponent by norm_num [exponent]]
  refine dimension_square exponent_pos exponent_pos hf hf f (fun i => ?_) (fun i j => ?_) (fun i j => ?_)
  · exact ⟨padded u.w u.B (ha i),padded u.w u.B (hb i)⟩
  · have h := padded_inverse u.w u.B (ha i) (ha j)
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) exponent_pos.le) hf.le)
  · have h := padded_inverse u.w u.B (hb i) (hb j)
    rw [truncated_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) exponent_pos.le) hf.le)

theorem both_bound (g : S.Gates) (h : S.Symmetric) (F G : Target) (d : ℝ) :
    ENNReal.ofReal (6/5) ≤ dimH (both S d F G) := by
  obtain ⟨u⟩ := setup g h
  exact (joint_bound u F G).trans ((dimH_stateAt S d _).trans (dimH_mono (joint_state h d F G)))

end ThreeBody.SitnikovSize.Tracking

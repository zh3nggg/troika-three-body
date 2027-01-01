import ThreeBody.SitnikovSize.EdgeTrackDimension

/-!
Independent choices of physical goals on the same initial state.
One common exponent covers arbitrary targets on the square-root-log
scale and single-end targets on the logarithmic scale.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.EdgeTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking
open scoped ENNReal

def joint (S : System) (F G : Goal) : Set Start :=
  {p | p ∈ controlled S F ∩ S.oscillatory ∧
     rev p ∈ controlled S G.flip ∩ S.oscillatory}

def both (S : System) (d : ℝ) (F G : Goal) : Set (ℝ × ℝ) :=
  {x | x ∈ bothPlane S.c d ∧ records S d x 1 F ∧ records S d x (-1) G}

variable {S : System} {R W : ℝ} {p q : Start} {F G : Goal} {x y : UnitI} {g : S.Gates}

lemma backward_records (h : S.Symmetric) (hp : rev p ∈ controlled S G.flip) (d : ℝ) :
    records S d (S.stateAt d p) (-1) G := by
  intro H hH V hV
  have hh := (hp H hH V hV).flip
  rw [Goal.flip_flip] at hh
  have he := backward_region h d p (-1) H V
  simp only [neg_neg] at he
  exact hh.translate (backward_region h d p 1 H V) he

lemma joint_state (h : S.Symmetric) (d : ℝ) (F G : Goal) :
    S.stateAt d '' joint S F G ⊆ both S d F G := by
  rintro _ ⟨p,⟨⟨ha,hf⟩,⟨hb,hr⟩⟩,rfl⟩
  have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
  exact ⟨(mem_bothPlane_of_trace hx).mpr ⟨mem_oscillatory_iff.mp hf,
    past_rev h (mem_oscillatory_iff.mp hr)⟩,forward_records ha d,backward_records h hb d⟩

variable {s : ℝ}

lemma prepend_inverse (w : Window S R W) (hs : 0 < s)
    (P : Program w s F) {x y : UnitI}
    (hp : Tracks S R W p (prepend (P.F.code x)))
    (hq : Tracks S R W q (prepend (P.F.code y))) :
    gap x y ≤ (P.F.constant * factor w.A 0 ^ s) * truncated p q ^ s := by
  have hu := w.step p q 0 0 (hp 0) (hq 0)
  rw [max_self] at hu
  have hv := w.inverse_holder hs P.F (tail_tracks hp) (tail_tracks hq)
  have hc := zero_lt_one.trans_le P.F.constant_ge
  have h := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (truncated_nonneg _ _) hu hs.le) hc.le
  rw [Real.mul_rpow (zero_le_one.trans (factor_ge w.A_ge _)) (truncated_nonneg _ _),
    ← mul_assoc] at h
  exact hv.trans h

lemma joint_bound (w : Window S R W)
    (realise : ∀ u v : ℕ → ℕ, ∃ p : Start, Tracks S R W p u ∧ Tracks S R W (rev p) v)
    (hs : 0 < s)
    (P : Program w s F)
    (Q : Program w s G.flip) :
    ENNReal.ofReal (s+s) ≤ dimH (joint S F G) := by
  choose f ha hb using fun i : UnitI × UnitI =>
    realise (prepend (P.F.code i.1)) (prepend (Q.F.code i.2))
  have hfactor := zero_lt_one.trans_le (factor_ge w.A_ge 0)
  have hf := mul_pos (zero_lt_one.trans_le P.F.constant_ge) (rpow_pos_of_pos hfactor s)
  have hg := mul_pos (zero_lt_one.trans_le Q.F.constant_ge) (rpow_pos_of_pos hfactor s)
  refine dimension_square hs hs hf hg f (fun i => ?_) (fun i j => ?_) (fun i j => ?_)
  · exact ⟨launch (P := P) (ha i 0).1 (tail_tracks (ha i)),launch (P := Q) (hb i 0).1 (tail_tracks (hb i))⟩
  · have h := prepend_inverse w hs P (ha i) (ha j)
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hf.le)
  · have h := prepend_inverse w hs Q (hb i) (hb j)
    rw [truncated_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hg.le)

def Bounds (S : System) : Prop :=
  ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ F : Goal,
  (∀ a ε : ℝ, 0 < ε →
    ENNReal.ofReal s ≤ dimH (speeds S a F ∩ Ioo (S.speed a-ε) (S.speed a))) ∧
  (∀ d : ℝ, ∀ U : Set (ℝ × ℝ), IsOpen U →
    (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty →
    ENNReal.ofReal (1+s) ≤ dimH (U ∩ forwardSet S d F)) ∧
  (∀ d : ℝ, ∀ G : Goal, ENNReal.ofReal (s+s) ≤ dimH (both S d F G))

theorem bounds (g : S.Gates) (h : S.Symmetric) : Bounds S := by
  obtain ⟨u⟩ := setup g h
  obtain ⟨s,hs,hh⟩ := programs u.w
  have hp : 0 < s := by linarith only [hs.1]
  refine ⟨s,hs,fun F => ?_⟩
  obtain ⟨P⟩ := hh F
  refine ⟨fun a _ hε => speed_bound h u hp P a hε,fun d _ hu hn => local_bound h u hp P d hu hn,?_⟩
  intro d G
  obtain ⟨Q⟩ := hh G.flip
  exact (joint_bound u.w u.realise hp P Q).trans
    ((dimH_stateAt S d _).trans (dimH_mono (joint_state h d F G)))

theorem tilted_bounds (h : S.Symmetric) (ht : S.Tilted) (hM : S.M ≤ 7) :
    Bounds S := by
  obtain ⟨φ,hφ,hv⟩ := h.speed_lt ht hM
  obtain ⟨g,_,_⟩ := gates_of_speed_lt hφ hv
  exact bounds g h

theorem kepler_bounds {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) : Bounds K.system := by
  obtain ⟨g,_,_⟩ := K.exists_gates
  exact bounds g K.symmetric

end ThreeBody.SitnikovSize.EdgeTrack

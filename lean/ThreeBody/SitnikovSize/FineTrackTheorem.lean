import ThreeBody.SitnikovSize.FineTrackLocal
import ThreeBody.SitnikovSize.TrackingTheorem

/-!
For each prescribed cumulative target, every countable cover has a member
of infinite Hausdorff outer measure at the respective lower-bound exponent.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.FineTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking

theorem joint_measure {S : System} {g : S.Gates} (u : Setup g) (F G : Target) :
    NonSigmaFinite (6/5) (joint S F G) := by
  let R := 2*π*u.K
  choose f ha hb using fun i : UnitI × UnitI =>
    u.realise (prepend (word u.B F R i.1)) (prepend (word u.B G.flip R i.2))
  have hfactor := zero_lt_one.trans_le (factor_ge u.w.A_ge 0)
  have hd := zero_lt_one.trans_le (decoder_ge u.B u.w.A_ge)
  have hf := mul_pos hd (rpow_pos_of_pos hfactor exponent)
  rw [show (6/5:ℝ) = exponent+exponent by norm_num [exponent]]
  refine rectangle exponent_pos exponent_pos hf f (fun i => ?_) (fun i j => ?_) ?_
  · exact ⟨padded u.w u.B (ha i),padded u.w u.B (hb i)⟩
  · have h := padded_inverse u.w u.B (ha i) (ha j)
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) exponent_pos.le) hf.le)
  · refine fine_of_track u.w u.B G.flip f Prod.snd
      (fun i => S.land (rev (f i))) (fun i => tail_tracks (hb i)) hfactor ?_
    intro i j
    have hh := u.w.step _ _ 0 0 (hb i 0) (hb j 0)
    simp only [max_self,Function.iterate_zero_apply,truncated_rev] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hfactor.le)

theorem both_measure {S : System} (g : S.Gates) (h : S.Symmetric) (F G : Target) (d : ℝ) :
    NonSigmaFinite (6/5) (both S d F G) := by
  obtain ⟨u⟩ := setup g h
  exact ((joint_measure u F G).observe (S := S) (by norm_num) d).mono (joint_state h d F G)

def CriticalMeasures (S : System) : Prop :=
  ∀ F : Target,
  (∀ a ε : ℝ, 0 < ε →
    NonSigmaFinite (3/5) (speeds S a F ∩ Ioo (S.speed a-ε) (S.speed a))) ∧
  (∀ d : ℝ, ∀ U : Set (ℝ × ℝ), IsOpen U →
    (U ∩ closure (ThreeBody.Sitnikov.Oscillatory S.c d)).Nonempty →
    NonSigmaFinite (8/5) (U ∩ forwardSet S d F)) ∧
  (∀ d : ℝ, ∀ G : Target, NonSigmaFinite (6/5) (both S d F G))

variable {S : System}

theorem critical_measures (g : S.Gates) (h : S.Symmetric) : CriticalMeasures S :=
  fun F => ⟨fun a _ hε => speed_measure g h F a hε,
    fun d _ hu hn => local_measure g h F d hu hn,fun d G => both_measure g h F G d⟩

theorem tilted_measures (h : S.Symmetric) (ht : S.Tilted) (hM : S.M ≤ 7) :
    CriticalMeasures S := by
  obtain ⟨φ,hφ,hv⟩ := h.speed_lt ht hM
  obtain ⟨g,_,_⟩ := gates_of_speed_lt hφ hv
  exact critical_measures g h

theorem kepler_measures {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    CriticalMeasures K.system := by
  obtain ⟨g,_,_⟩ := K.exists_gates
  exact critical_measures g K.symmetric

end ThreeBody.SitnikovSize.FineTrack

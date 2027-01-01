import ThreeBody.SitnikovSize.TrackLossScale

/-!
Each post-entry flight begins with a uniform time outside both sectors.
The logarithmic schedule has enough flights in every long prefix to
impose a matching lower bound even for unbalanced or changing targets.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackLoss
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking

def Lost (E G : Set ℝ) : Prop :=
  ∃ c > 0, ∀ᶠ t : ℝ in atTop, c*LogTrack.scale t ≤ occupation (E ∪ G)ᶜ t

variable {S : System} {H V R W : ℝ} {p : Start} {i : ℕ → ℕ}

lemma crossing_out (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) i) (hV : 0 < V) (n : ℕ) :
    (n:ℝ)*separation S H V ≤
      occupation (sector S p 1 H V ∪ sector S p (-1) H V)ᶜ (crossing S p n) := by
  have hr := returns_all hp tr
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact occ_nonneg _ _
  | succ n ih =>
    have hz : S.Z p (crossing S p n) = 0 := by
      have h : S.Z p (crossing S p n+0) = (-1)^(n+1)*S.Z (S.land^[n+1] p) 0 :=
        Z_iterate hr (n+1) 0
      simpa [Z_zero] using h
    have ht : crossing S p n + separation S H V ≤ crossing S p (n+1) := by
      have hd : separation S H V ≤ 1 := min_le_left _ _
      linarith only [hd,duration_ge w hp tr n,Nat.cast_nonneg (α := ℝ) (i n)]
    have hh := occ_step (show 0 ≤ crossing S p n from arrival_nonneg hr _)
      (crossing_mono hr (Nat.le_succ n)) le_rfl ht (fun _ hx => TrackCost.no_sector hV hz hx)
    rw [Nat.cast_succ]
    linarith only [ih,hh]

theorem guided_loss {P : ℕ → ℝ} {T : Target} {F : LogTrack.Plan P T R} {x : UnitI}
    (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) (hH : 0 < H) (hV : 0 < V) :
    Lost (sector S p 1 H V) (sector S p (-1) H V) := by
  let t := LogTrack.checkpoint S p F.h
  let A := LogTrack.overhead R W F.h F.N
  have hr := returns_all hp tr
  have hm : Monotone t := (crossing_mono hr).comp (LogTrack.offset_mono F.h).monotone
  have hR : 1 ≤ R := by linarith only [w.separated,w.W_nonneg]
  have hR' := w.R_pos
  have hW := w.W_nonneg
  have h0 : 0 ≤ t 0 := arrival_nonneg hr _
  have hA : 0 ≤ A := by unfold A LogTrack.overhead; positivity
  let D := t 0+A
  have hD : 0 ≤ D := add_nonneg h0 hA
  have h := LogTrack.block_info w hp tr H hV
  have ht := LogTrack.tick_bounds (R := R) hD (le_add_of_nonneg_left h0) h0
    (le_add_of_nonneg_right hA) (fun k => ⟨(h k).1,(h k).2.1⟩)
  have hlo (k : ℕ) : (k:ℝ)^2 ≤ 4*t k := by
    have hu : (k:ℝ)^2 ≤ LogTrack.clock k :=
      le_mul_of_one_le_right (sq_nonneg _) (LogTrack.ell_one k)
    have hv := (le_mul_of_one_le_left ((sq_nonneg _).trans hu) hR).trans (ht k).1
    linarith only [hu,hv,sq_nonneg (k:ℝ)]
  let C := 2*R+4*D
  have hC : 0 < C := by unfold C; positivity
  let δ := separation S H V
  have hδ : 0 < δ := separation_pos S hH hV
  refine ⟨δ/(2*(C+4)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (t 1),eventually_ge_atTop (1:ℝ)] with u h₁ hu
  obtain ⟨k,hk,hk',_⟩ := index_bound hm hlo ((hm (Nat.zero_le 1)).trans h₁) hu
  have hp' : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega] at hk'
    exact hk'.not_ge h₁
  have hs := scale_count (h := F.h) hC (zero_le_one.trans hu) hp'
    ((hk'.le.trans (ht (k+1)).2).trans (long_block hR' hD k))
  have hl := crossing_out (H := H) w hp tr hV (LogTrack.offset F.h k)
  apply le_trans _ (hl.trans (occ_mono _ hk))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs hδ.le]

end ThreeBody.SitnikovSize.TrackLoss

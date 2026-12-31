import ThreeBody.SitnikovSize.TwinWindows

/-!
Synchronization at one date. For each target pair there is a subsequence
of entire windows shared by all four fractions. The subsequence is
chosen before the spatial and velocity cutoffs.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {d H V T α β θ dir σ ε : ℝ} {x : ℝ × ℝ} {Y : Set Start}
  {p : Start} {r : ℕ → ℝ}

variable {a b : ℕ → ℝ}

def reports (S : System) (d : ℝ) (x : ℝ × ℝ) (dir H V T θ ε : ℝ) :=
  |share S d x dir 1 H V T - θ| < ε ∧
  |share S d x dir (-1) H V T - (1-θ)| < ε

def synchronized (S : System) (d : ℝ) (x : ℝ × ℝ) (a b : ℕ → ℝ) (α β : ℝ) :=
  ∀ H > 0, ∀ V > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ Icc (a n) (b n),
    reports S d x 1 H V T α ε ∧ reports S d x (-1) H V T β ε

def scale (i : ℕ) := (i:ℝ) + 1
def tolerance (i : ℕ) := (scale i)⁻¹

lemma scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity
lemma tolerance_pos (i : ℕ) : 0 < tolerance i := inv_pos.mpr (scale_pos i)

lemma fine (H : ℝ) (hV : 0 < V) (he : 0 < ε) :
    ∀ᶠ j in atTop, H ≤ scale j ∧ tolerance j ≤ V ∧ 2*tolerance j ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max H (max V⁻¹ (ε/2)⁻¹))
  filter_upwards [eventually_ge_atTop N] with j hj
  have hc : (N:ℝ) ≤ j := by exact_mod_cast hj
  have h : max H (max V⁻¹ (ε/2)⁻¹) < scale j := by unfold scale; linarith
  have h₁ := (le_max_right _ _).trans_lt h
  have h₂ : tolerance j < V :=
    (inv_lt_comm₀ (scale_pos _) hV).mpr ((le_max_left _ _).trans_lt h₁)
  have h₃ : tolerance j < ε/2 :=
    (inv_lt_comm₀ (scale_pos _) (half_pos he)).mpr ((le_max_right _ _).trans_lt h₁)
  exact ⟨(le_max_left _ _).trans h.le,h₂.le,by linarith⟩

lemma dense_targets :
    ∃ z : ℕ → ℝ, (∀ i, z i ∈ Icc (0:ℝ) 1) ∧
      ∀ α ∈ Icc (0:ℝ) 1, ∀ j, ∃ i, |α-z i| < tolerance j := by
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (Icc (0:ℝ) 1)
  refine ⟨fun i => (z i).1,fun i => (z i).2,fun α hα j => ?_⟩
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp (hz ⟨α,hα⟩) _ (tolerance_pos j)
  exact ⟨i,by simpa only [Subtype.dist_eq,Real.dist_eq,abs_sub_comm] using hi⟩

lemma common_windows (hs : S.Symmetric) (h : densePairs S Y)
    (ha : Tendsto a atTop atTop) (b : ℕ → ℝ) :
    ∀ᶠ p : Y in residual Y, ∀ α ∈ Icc (0:ℝ) 1, ∀ β ∈ Icc (0:ℝ) 1,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        synchronized S 0 (S.stateAt 0 p.1) (a ∘ φ) (b ∘ φ) α β := by
  obtain ⟨z,hz,hd⟩ := dense_targets
  have hk : ∀ᶠ p : Y in residual Y, ∀ i j n : ℕ, ∃ m ≥ n, 0 < a m ∧
      checks S 0 (S.stateAt 0 p.1) 1 (scale n) (tolerance n) (a m) (b m) (z i) (tolerance n) ∧
      checks S 0 (S.stateAt 0 p.1) (-1) (scale n) (tolerance n) (a m) (b m) (z j)
        (tolerance n) :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j =>
      eventually_countable_forall.mpr fun n => checks_residual hs h ha b (hz i) (hz j)
        (scale_pos n) (tolerance_pos n) (tolerance_pos n) n
  filter_upwards [hk] with p hp
  intro α hα β hβ
  choose i hi using hd α hα
  choose j hj using hd β hβ
  choose m hm ht hf hb using fun n => hp (i n) (j n) n
  obtain ⟨φ,hφ,hφ'⟩ := strictMono_subseq_of_id_le hm
  refine ⟨m ∘ φ,hφ',fun H hH V hV ε he => ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (fine H hV he)] with n hn
  intro T hT
  have hpos : 0 < T := (ht (φ n)).trans_le hT.1
  exact ⟨tests_close (hf _ _ hT) hH hn.1 hn.2.1 hpos
      (by linarith only [hi (φ n),hn.2.2]),
    tests_close (hb _ _ hT) hH hn.1 hn.2.1 hpos
      (by linarith only [hj (φ n),hn.2.2])⟩

end ThreeBody.SitnikovSize.Twin

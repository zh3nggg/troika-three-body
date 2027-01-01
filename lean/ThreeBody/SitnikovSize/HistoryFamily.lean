import ThreeBody.SitnikovSize.HistoryTime
import ThreeBody.SitnikovSize.FlexFamily

/-!
A fixed finite prefix and a bounded change of time origin cost a uniform
additive error in the cumulative counts. The past is encoded using the
complementary share because reversal interchanges the physical signs.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {f : ℝ → ℝ}

lemma date_bound (hc : IsCompact Y) (R W : ℝ) (u : ℕ → ℕ) (m : ℕ) :
    ∃ B, ∀ p ∈ Y, prefixFits S R W u m p → |(S.land^[m] p).1.1| ≤ B := by
  induction m with
  | zero =>
    obtain ⟨B,hB⟩ := hc.bddAbove_image
      (show ContinuousOn (fun p : Start => |p.1.1|) Y by fun_prop)
    exact ⟨B,fun _ hp _ => hB (mem_image_of_mem _ hp)⟩
  | succ m ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B+(W+R*((u m : ℝ)+1)),fun p hp hf => ?_⟩
    have hh := hf m m.lt_succ_self
    have ht := (S.launch.spec hh.1).1
    rw [Function.iterate_succ_apply',land_date hh.1]
    refine (abs_add_le _ _).trans (add_le_add (hB p hp
      (fun i hi => hf i (hi.trans m.lt_succ_self))) ?_)
    rw [abs_of_pos ht]
    exact sub_le_iff_le_add.mp (abs_le.mp hh.2).2

lemma earlier_share {E G : Set ℝ} {a B : ℝ} (h : ∀ t, t ∈ E ↔ a+t ∈ G)
    (ha : |a| ≤ B) (hε : 0 < ε) (hT : 0 < T) (ht : 2*B/(ε/2) < T)
    (hg : α-ε/2 < occupation G T / T) : α-ε < occupation E T / T := by
  rw [lt_div_iff₀ hT] at hg ⊢
  rw [div_lt_iff₀ (half_pos hε)] at ht
  linarith only [ht,hg,ha,(abs_le.mp (occ_translated h T)).1]

lemma reversed_tests (hs : S.Symmetric) (p : Start)
    (ht : tests S 0 (S.stateAt 0 (rev p)) 1 H V T (1-β) ε) :
    tests S 0 (S.stateAt 0 p) (-1) H V T β ε := by
  have he (σ : ℝ) : region S 0 (S.stateAt 0 p) (-1) σ H V =
      region S 0 (S.stateAt 0 (rev p)) 1 (-σ) H V := by
    ext t
    rw [backward_region hs,forward_region]
    change p.1.1-0+t ∈ _ ↔ 0- -p.1.1+t ∈ _
    rw [sub_zero,zero_sub,neg_neg]
  simp only [tests,share,sub_sub_cancel] at ht
  simp only [tests,share,he,neg_neg]
  exact ⟨ht.2,ht.1⟩

lemma moving_future (win : Window S R W) (hc : IsCompact Y) (h N : ℕ)
    (u : ℕ → ℕ) (k : ℕ) (hf : admissible f)
    (H : ℝ) (hV : 0 < V) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ p ∈ Y, aligned S R W h N u k (weights R f) p →
      tests S 0 (S.stateAt 0 p) 1 H V T (f T) ε := by
  obtain ⟨B,hB⟩ := date_bound (S := S) hc R W u (2*k)
  have h₀ : 0 ≤ W+R*((u (2*k):ℝ)+1) := by
    have := win.R_pos
    have := win.W_nonneg
    positivity
  filter_upwards [moving_tail win hf h N H hV h₀ (half_pos hε),
    eventually_gt_atTop 0,eventually_gt_atTop (2*B/(ε/2))] with T ht hT hl
  rintro p hp ⟨hpre,hr⟩
  let q := S.land^[2*k] p
  have hh : Fits S R W q (u (2*k)) := hpre _ (Nat.lt_succ_self _)
  have hu := sub_le_iff_le_add.mp (abs_le.mp hh.2).2
  rw [Function.iterate_succ_apply'] at hr
  have hk := ht q hh.1 hu hr
  have hd : |0-q.1.1| ≤ B := by
    rw [zero_sub,abs_neg]
    exact hB p hp (fun i hi => hpre i (by omega))
  rw [state_even 0 k (S := S) (p := p) (fun i hi => (hpre i (by omega)).1)]
  exact ⟨earlier_share (forward_region S 0 q 1 H V) hd hε hT hl hk.1,
    earlier_share (forward_region S 0 q (-1) H V) hd hε hT hl hk.2⟩

variable {F : ℝ → ℝ × ℝ}

def coherent (S : System) (Y : Set Start) (F : ℝ → ℝ × ℝ) :=
  ∀ d : ℝ, ∀ H > 0, ∀ V > 0, ∀ ε > 0, ∀ᶠ T in atTop, ∀ p ∈ Y,
    reports S d (S.stateAt d p) 1 H V T (F T).1 ε ∧
    reports S d (S.stateAt d p) (-1) H V T (F T).2 ε

def feasible (F : ℝ → ℝ × ℝ) :=
  admissible (fun t => (F t).1) ∧ admissible (fun t => (F t).2)

lemma coherent.feasible (h : coherent S Y F) (hp : p ∈ Y)
    (hf : ∀ t, F t ∈ square) : feasible F := by
  constructor
  · apply admissible_of_occupation (E := region S 0 (S.stateAt 0 p) 1 1 1 1)
      (fun t => (hf t).1)
    intro ε he
    filter_upwards [h 0 _ zero_lt_one _ zero_lt_one _ he] with T ht
    exact (ht p hp).1.1
  · apply admissible_of_occupation (E := region S 0 (S.stateAt 0 p) (-1) 1 1 1)
      (fun t => (hf t).2)
    intro ε he
    filter_upwards [h 0 _ zero_lt_one _ zero_lt_one _ he] with T ht
    exact (ht p hp).2.1

def futureWeights (R : ℝ) (F : ℝ → ℝ × ℝ) := weights R (fun t => (F t).1)
def pastWeights (R : ℝ) (F : ℝ → ℝ × ℝ) := weights R (fun t => 1-(F t).2)

lemma coupled_coherent (hs : S.Symmetric) (win : Window S R W)
    (A : Patch S R W) (h N : ℕ) (hF : feasible F) :
    coherent S (A.slice h N (futureWeights R F) (pastWeights R F)) F := by
  intro d H hH V hV ε he
  filter_upwards [moving_future win A.compact h N (fun i => (A.w i).1) A.k hF.1 H hV
      (half_pos he),
    moving_future win (A.compact.image continuous_rev) h N (fun i => (A.w i).2) A.k
      hF.2.flip H hV (half_pos he),
    eventually_gt_atTop 0,eventually_gt_atTop (2*|d|/(ε/2))] with T hu hv ht hd
  rintro p ⟨hp,hp₁,hp₂⟩
  have hu' := hu _ hp hp₁
  have hv' := reversed_tests hs p (hv _ (mem_image_of_mem _ hp) hp₂)
  refine ⟨shift_reports p d (by norm_num) ht he hd ?_,
    shift_reports p d (by norm_num) ht he hd ?_⟩
  · exact tests_close hu' hH le_rfl le_rfl ht (by simp)
  · exact tests_close hv' hH le_rfl le_rfl ht (by simp)

end ThreeBody.SitnikovSize.Twin.Flex

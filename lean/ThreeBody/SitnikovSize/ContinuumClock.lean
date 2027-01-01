import ThreeBody.SitnikovSize.ContinuumWalk
import ThreeBody.SitnikovSize.HistoryRule

/-!
Select one index of all the first n+1 calendars at once. The successive
stages grow fast enough to make a vanishing-step walk vary slowly on
every fixed multiplicative time interval.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {a b : ℕ → ℕ → ℝ} {w : ℕ → X}
  {t T ε : ℝ}

structure Calendar (a b : ℕ → ℕ → ℝ) where
  cut : ℕ → ℝ
  pick : ℕ → ℕ
  zero : cut 0 = 0
  gap : ∀ j : ℕ, ((j:ℝ)+2)*cut j+1 ≤ cut (j+1)
  late : ∀ j, j ≤ pick j
  inside : ∀ j, ∀ i ≤ j, Icc (a i (pick j)) (b i (pick j)) ⊆ Ico (cut j) (cut (j+1))

lemma calendar (ha : ∀ i, Tendsto (a i) atTop atTop) (b : ℕ → ℕ → ℝ) :
    Nonempty (Calendar a b) := by
  have step (j : ℕ) (s : ℝ) : ∃ (m : ℕ) (u : ℝ), j ≤ m ∧ ((j:ℝ)+2)*s+1 ≤ u ∧
      ∀ i ≤ j, Icc (a i m) (b i m) ⊆ Ico s u := by
    have h : ∀ᶠ n in atTop, ∀ i ∈ Iic j, s ≤ a i n :=
      (eventually_all_finite (finite_Iic j)).mpr fun i _ =>
        (ha i).eventually (eventually_ge_atTop s)
    obtain ⟨m,hm,hl⟩ := ((eventually_ge_atTop j).and h).exists
    have h' : ∀ᶠ u in atTop, ∀ i ∈ Iic j, b i m < (u:ℝ) :=
      (eventually_all_finite (finite_Iic j)).mpr fun i _ => eventually_gt_atTop _
    obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop (((j:ℝ)+2)*s+1)).and h').exists
    exact ⟨m,u,hm,hu,fun i hi _ ht => ⟨(hl i hi).trans ht.1,ht.2.trans_lt (hu' i hi)⟩⟩
  choose m u hm hu hi using step
  let c : ℕ → ℝ := Nat.rec 0 u
  exact ⟨⟨c,fun j => m j (c j),rfl,fun j => hu j _,fun j => hm j _,fun j => hi j _⟩⟩

namespace Calendar

variable (c : Calendar a b)

lemma nonneg (j : ℕ) : 0 ≤ c.cut j := by
  induction j with
  | zero => rw [c.zero]
  | succ j ih => exact le_trans (by positivity) (c.gap j)

lemma separate (j : ℕ) : c.cut j + 1 ≤ c.cut (j+1) := by
  have ht := c.nonneg j
  linarith only [c.gap j,ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ht]

lemma increasing : StrictMono c.cut := strictMono_nat_of_lt_succ fun i =>
  (lt_add_one _).trans_le (c.separate i)

lemma progress (i : ℕ) : (i:ℝ) ≤ c.cut i := by
  induction i with
  | zero => simp [c.zero]
  | succ i ih => rw [Nat.cast_succ]; exact (add_le_add ih le_rfl).trans (c.separate i)

lemma diverge : Tendsto c.cut atTop atTop :=
  tendsto_atTop_mono c.progress tendsto_natCast_atTop_atTop

def stage (t : ℝ) :=
  Classical.choose (c.diverge.exists_le_lt_succ (show c.cut 0 ≤ max 0 t by
    rw [c.zero]; exact le_max_left _ _))

lemma stage_spec (ht : 0 ≤ t) : t ∈ Ico (c.cut (c.stage t)) (c.cut (c.stage t+1)) := by
  have h := (Classical.choose_spec (c.diverge.exists_le_lt_succ
    (show c.cut 0 ≤ max 0 t by rw [c.zero]; exact le_max_left _ _))).2
  change c.cut (c.stage t) ≤ max 0 t ∧ max 0 t < c.cut (c.stage t+1) at h
  rwa [max_eq_right ht] at h

lemma unique_stage {j : ℕ} (ht : t ∈ Ico (c.cut j) (c.cut (j+1))) : c.stage t = j := by
  have hs := c.stage_spec ((c.nonneg _).trans ht.1)
  exact le_antisymm (Nat.le_of_lt_succ (c.increasing.lt_iff_lt.mp (hs.1.trans_lt ht.2)))
    (Nat.le_of_lt_succ (c.increasing.lt_iff_lt.mp (ht.1.trans_lt hs.2)))

lemma stages : Tendsto c.stage atTop atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [eventually_ge_atTop (c.cut j)] with t ht
  exact Nat.le_of_lt_succ (c.increasing.lt_iff_lt.mp
    (ht.trans_lt (c.stage_spec ((c.nonneg _).trans ht)).2))

end Calendar

def visits (f : ℝ → X) (x : X) (a b : ℕ → ℕ → ℝ) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∀ i ≤ n,
    ∀ t ∈ Icc (a i (φ n)) (b i (φ n)), (n:ℝ) ≤ t ∧ dist (f t) x < ε

lemma slow_calendar (c : Calendar a b)
    (hw : ∀ ε > 0, ∀ᶠ n in atTop, dist (w n) (w (n+1)) < ε) : slow (w ∘ c.stage) := by
  intro ε he
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((hw ε he).and
    (fine ε⁻¹ zero_lt_one he))
  filter_upwards [c.stages.eventually (eventually_gt_atTop m),eventually_ge_atTop 0]
    with T hj hT
  intro t ht
  obtain ⟨j,hj'⟩ := Nat.exists_eq_succ_of_ne_zero (show c.stage T ≠ 0 by omega)
  have hc := c.stage_spec hT
  rw [hj'] at hc
  obtain ⟨hd,hb,_⟩ := hm j (by omega)
  have hsl : c.cut j ≤ t := by
    have hl : ε⁻¹ * c.cut j ≤ T := by
      refine le_trans ?_ ((c.gap j).trans hc.1)
      have hs : ε⁻¹ ≤ (j:ℝ)+2 := hb.trans (by unfold scale; linarith)
      exact (mul_le_mul_of_nonneg_right hs (c.nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
    exact ((inv_mul_le_iff₀ he).mp hl).trans ht.1
  have hs := c.stage_spec ((c.nonneg _).trans hsl)
  have hl := c.increasing.lt_iff_lt.mp (hsl.trans_lt hs.2)
  have hu := c.increasing.lt_iff_lt.mp (hs.1.trans_lt (ht.2.trans_lt hc.2))
  simp only [Function.comp_apply,hj']
  rcases (show c.stage t = j ∨ c.stage t = j+1 by omega) with h|h
  · rw [h]; exact hd
  · rw [h,dist_self]; exact he

lemma calendar_visits (c : Calendar a b) {x : X} {j : ℕ → ℕ}
    (hj : ∀ n, n ≤ j n) (ht : Tendsto (w ∘ j) atTop (𝓝 x)) :
    visits (w ∘ c.stage) x a b := by
  obtain ⟨φ,hφ,hφ'⟩ := strictMono_subseq_of_id_le (u := c.pick ∘ j)
    (fun n => (hj n).trans (c.late _))
  refine ⟨_,hφ',fun ε he => ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (Metric.tendsto_nhds.mp ht _ he)] with n hn
  intro i hi t h
  have hu := c.inside (j (φ n)) i (hi.trans ((hφ.id_le _).trans (hj _))) h
  refine ⟨(c.progress n).trans ((c.increasing.monotone ((hφ.id_le _).trans (hj _))).trans hu.1),?_⟩
  rw [Function.comp_apply,c.unique_stage hu]
  exact hn

end ThreeBody.SitnikovSize.Twin.Flex

import ThreeBody.SitnikovSize.TrackThresholdSlow
import ThreeBody.SitnikovSize.RareFlightRectangle

/-!
For the sparse tail we use only finite levels of the inverse return
modulus. At each level the digit set is finite with a level-dependent
bound. Uniform continuity will be enough for the length obstruction.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareFlight
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking TrackThreshold FineTrack

variable {S : System} {R W : ℝ} {g : ℝ → ℝ}

lemma schedule (hg : Tendsto g atTop atTop) :
    ∃ (B : Family 1) (J : ℕ → ℕ), ∀ x, TrackThreshold.Sparse g B.C (sequence B J x) := by
  obtain ⟨B⟩ := family (A := 1) le_rfl
  have hh (n : ℕ) : ∃ j : ℕ, n ≤ j ∧ ∀ T : ℝ, (j:ℝ) ≤ T → ((n:ℝ)+3)^2 ≤ g T := by
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hg.eventually (eventually_ge_atTop (((n:ℝ)+3)^2)))
    obtain ⟨j,hj⟩ := exists_nat_ge T
    exact ⟨n+j,Nat.le_add_right _ _,fun t ht => hT t
      (hj.trans ((show (j:ℝ) ≤ ↑(n+j:ℕ) from by exact_mod_cast Nat.le_add_left _ _).trans ht))⟩
  choose L hl ht using hh
  let J (n : ℕ) := if Even n then 0 else L n
  refine ⟨B,J,fun x => ⟨?_,?_⟩⟩
  · intro n hn
    have hu := B.upper (J n) (TrackThreshold.state B J x n)
    change sequence B J x n + 1 ≤ B.C * (J n + 1) at hu
    simpa only [show J n = 0 from ite_eq_left hn,zero_add,mul_one] using hu
  · intro n hn
    have hu : J n ≤ sequence B J x n := B.lower _ _
    rw [show J n = L n from ite_eq_right hn] at hu
    exact ⟨(hl n).trans hu,fun T hT => ht n T ((show (L n:ℝ) ≤ sequence B J x n
      from by exact_mod_cast hu).trans hT)⟩

lemma inverse_level (w : Window S R W) (B : Family 1) (J : ℕ → ℕ) (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ {p q : Start} {x y : UnitI},
      Tracks S R W p (sequence B J x) → Tracks S R W q (sequence B J y) →
      truncated p q ≤ η →
        truncated (S.land^[n] p) (S.land^[n] q) ≤ δ ∧
        2^n * gap x y ≤ gap (TrackThreshold.state B J x n) (TrackThreshold.state B J y n) := by
  induction n generalizing δ with
  | zero =>
    exact ⟨δ,hδ,fun _ _ he => ⟨he,by simp [TrackThreshold.state]⟩⟩
  | succ n ih =>
    let M := factor w.A (B.C*(J n+1))
    have hm : 0 < M := zero_lt_one.trans_le (factor_ge w.A_ge _)
    have hbound (x : UnitI) : factor w.A (sequence B J x n) ≤ M :=
      factor_mono w.A_ge (Nat.le_of_succ_le (B.upper _ _))
    let r := min (1/2) δ
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨η,hη,hh⟩ := ih (lt_min (by norm_num : (0:ℝ) < 1/2) (div_pos hr hm))
    refine ⟨η,hη,?_⟩
    intro p q x y hp hq hu
    obtain ⟨hd,hg⟩ := hh hp hq hu
    have ht := (w.step _ _ _ _ (hp n) (hq n)).trans
      ((mul_le_mul_of_nonneg_right (max_le (hbound x) (hbound y))
        (truncated_nonneg _ _)).trans ((le_div_iff₀' hm).mp (hd.trans (min_le_right _ _))))
    have he : sequence B J x n = sequence B J y n := by
      by_contra hn
      rcases distinct_windows w.separated w.W_nonneg (hp n) (hq n) hn with h|h
      · exact absurd (h.trans (hd.trans (min_le_left _ _))) (by norm_num)
      · exact absurd (h.trans (ht.trans (min_le_left _ _))) (by norm_num)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine ⟨ht.trans (min_le_right _ _),?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2)).trans
      ((B.letter (J n)).stretch _ _ he)

lemma uniform_decode {X ι : Type*} [MetricSpace X]
    (w : Window S R W) (B : Family 1) (J : ℕ → ℕ)
    (f : ι → X) (p : ι → UnitI) (q : ι → Start)
    (htr : ∀ i, Tracks S R W (q i) (sequence B J (p i)))
    {A : ℝ} (hA : 0 < A) (hlip : ∀ i j, truncated (q i) (q j) ≤ A * dist (f i) (f j)) :
    Fine f p 0 := by
  intro ε hε
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ) < 2)
  obtain ⟨η,hη,hh⟩ := inverse_level w B J n zero_lt_one
  refine ⟨η/A,by positivity,?_⟩
  intro i j hij
  have he := (hh (htr i) (htr j) ((hlip i j).trans ((le_div_iff₀' hA).mp hij))).2
  rw [Real.rpow_zero,mul_one]
  exact le_of_mul_le_mul_left ((he.trans (gap_le _ _)).trans
    ((div_lt_iff₀ hε).mp hn).le) (by positivity : 0 < (2:ℝ)^n)

end ThreeBody.SitnikovSize.RareFlight

import ThreeBody.SitnikovSize.TwinBaire

/-!
A dense walk with vanishing steps exists in every nonempty connected
separable metric space. A path between prescribed points is unnecessary.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

def leg (ε : ℝ) (x y : X) :=
  ∃ (n : ℕ) (u : ℕ → X), 0 < n ∧ u 0 = x ∧ u n = y ∧
    ∀ i < n, dist (u i) (u (i+1)) < ε

lemma leg.extend {ε : ℝ} {x y z : X} (h : leg ε x y) (hd : dist y z < ε) :
    leg ε x z := by
  obtain ⟨n,u,hn,h₀,h₁,hu⟩ := h
  refine ⟨n+1,fun i => if i ≤ n then u i else z,by omega,by simpa,by simp,?_⟩
  intro i hi
  by_cases he : i = n
  · subst i
    simpa [h₁] using hd
  · simp only [ite_eq_left (show i ≤ n by omega),ite_eq_left (show i+1 ≤ n by omega)]
    exact hu i (by omega)

lemma leg_of_connected [ConnectedSpace X] {ε : ℝ} (he : 0 < ε) (x y : X) : leg ε x y := by
  let U := {z | leg ε x z}
  have hx : x ∈ U := ⟨1,fun _ => x,by decide,rfl,rfl,fun _ _ => by simpa⟩
  have hc : IsClopen U := by
    constructor
    · refine isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun z hz => ⟨ε,he,?_⟩)
      exact fun q hq h => hz (leg.extend h (Metric.mem_ball.mp hq))
    · refine Metric.isOpen_iff.mpr fun z hz => ⟨ε,he,?_⟩
      exact fun q hq => leg.extend hz (by rw [dist_comm]; exact Metric.mem_ball.mp hq)
  exact show y ∈ U by rw [hc.eq_univ ⟨x,hx⟩]; trivial

lemma tolerance_small {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, tolerance n < ε := by
  filter_upwards [fine 0 zero_lt_one he] with n hn
  linarith only [hn.2.2,he]

lemma waypoints [Nonempty X] [TopologicalSpace.SeparableSpace X] :
    ∃ v : ℕ → X, ∀ x : X, ∃ j : ℕ → ℕ, (∀ n, n ≤ j n) ∧ Tendsto (v ∘ j) atTop (𝓝 x) := by
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq X
  refine ⟨fun n => z (Nat.unpair n).1,fun x => ?_⟩
  have approx (n : ℕ) : ∃ i, dist (z i) x < tolerance n := by
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp (hz x) _ (tolerance_pos n)
    exact ⟨i,by rw [dist_comm]; exact hi⟩
  choose i hi using approx
  refine ⟨fun n => Nat.pair (i n) n,fun n => Nat.right_le_pair _ _,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [tolerance_small he] with n hn
  simpa only [Function.comp_apply,Nat.unpair_pair] using (hi n).trans hn

def origin (l : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => origin l n + l n

lemma stitching {v : ℕ → X} {l : ℕ → ℕ} {u : ℕ → ℕ → X}
    (hl : ∀ n, 0 < l n) (h₀ : ∀ n, u n 0 = v n) (h₁ : ∀ n, u n (l n) = v (n+1))
    (hu : ∀ n, ∀ i < l n, dist (u n i) (u n (i+1)) < tolerance n) :
    ∃ w : ℕ → X, (∀ n, w (origin l n) = v n) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, dist (w n) (w (n+1)) < ε := by
  let f := origin l
  have hm : StrictMono f := strictMono_nat_of_lt_succ fun i => Nat.lt_add_of_pos_right (hl i)
  choose j _ hj hk using fun n => hm.tendsto_atTop.exists_le_lt_succ
    (show f 0 ≤ n from Nat.zero_le _)
  let w n := u (j n) (n - f (j n))
  have entry (n : ℕ) : w (f n) = v n := by
    have he : j (f n) = n := le_antisymm (hm.le_iff_le.mp (hj _))
      (Nat.le_of_lt_succ (hm.lt_iff_lt.mp (hk _)))
    simp only [w,he,Nat.sub_self,h₀]
  refine ⟨w,entry,fun ε he => ?_⟩
  obtain ⟨m,hε⟩ := eventually_atTop.mp (tolerance_small he)
  filter_upwards [eventually_ge_atTop (f m)] with n hn
  have hjn : m ≤ j n := Nat.le_of_lt_succ (hm.lt_iff_lt.mp (hn.trans_lt (hk _)))
  have ha := hj n
  have hb : n < f (j n) + l (j n) := hk n
  have ht := (hu (j n) (n - f (j n)) (by omega)).trans (hε _ hjn)
  have heq : w (n+1) = u (j n) (n - f (j n) + 1) := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (hk n)) with h|h
    · have hq : j (n+1) = j n := le_antisymm
        (Nat.le_of_lt_succ (hm.lt_iff_lt.mp ((hj _).trans_lt h)))
        (Nat.le_of_lt_succ (hm.lt_iff_lt.mp ((ha.trans (Nat.le_succ n)).trans_lt (hk _))))
      simp only [w,hq,show n + 1 - f (j n) = n - f (j n) + 1 by omega]
    · have hd : n+1 = f (j n) + l (j n) := h
      rw [show n - f (j n) + 1 = l (j n) by omega,h₁,show n + 1 = f (j n + 1) from h,entry]
  rw [heq]
  exact ht

theorem slow_walk [ConnectedSpace X] [TopologicalSpace.SeparableSpace X] :
    ∃ w : ℕ → X, (∀ ε > 0, ∀ᶠ n in atTop, dist (w n) (w (n+1)) < ε) ∧
      ∀ x : X, ∃ j : ℕ → ℕ, (∀ n, n ≤ j n) ∧ Tendsto (w ∘ j) atTop (𝓝 x) := by
  obtain ⟨v,hv⟩ := waypoints (X := X)
  choose l u hl h₀ h₁ hu using fun i => leg_of_connected (tolerance_pos i) (v i) (v (i+1))
  obtain ⟨w,hw,hh⟩ := stitching hl h₀ h₁ hu
  have hm : StrictMono (origin l) := strictMono_nat_of_lt_succ fun i =>
    Nat.lt_add_of_pos_right (hl i)
  refine ⟨w,hh,fun x => ?_⟩
  obtain ⟨j,hj,ht⟩ := hv x
  exact ⟨origin l ∘ j,fun n => (hj n).trans (hm.id_le _),by
    simpa only [Function.comp_def,hw] using ht⟩

end ThreeBody.SitnikovSize.Twin.Flex

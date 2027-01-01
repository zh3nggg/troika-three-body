import ThreeBody.SitnikovSize.SegmentAdjust

/-!
Retain the absolute timing precision in the two-sided zero theorem.
On the closure of the realized trajectories every infinite word read
by the weaker, duration-only relation still has this precision.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {S : System} {R W : ℝ} {p q : Start} {u : ℕ → ℕ} {n : ℕ}

def Pinned (S : System) (R W : ℝ) (p : Start) (u : ℕ → ℕ) :=
  Tracks S R W p u ∧ ∀ n, |arrival S p n-R*(stamp u n:ℝ)| ≤ W

lemma pin_years (g : S.Gates) {K : ℕ} {a : ℕ → ℤ} {b : ℤ}
    (ha : ∀ n, a (n+1) = a n + (K : ℤ) * (u n + 1))
    (h : ∀ n, Returns S.Z (S.land^[n] p) ∧ (S.land^[n] p).1.1 ∈ g.year (a n + b)) :
    Pinned S (2 * π * K) (g.β - g.α) p u := by
  refine ⟨tracks_years g ha h,fun n => ?_⟩
  have he : a n = a 0+(K:ℤ)*stamp u n := by
    induction n with
    | zero => simp [stamp]
    | succ n ih =>
      rw [ha,ih,stamp]
      push_cast
      ring
  have h₀ := (h 0).2
  have h₁ := (h n).2
  rw [Function.iterate_zero_apply] at h₀
  rw [he] at h₁
  unfold Gates.year at h₀ h₁
  obtain ⟨h₀,h₀'⟩ := h₀
  obtain ⟨h₁,h₁'⟩ := h₁
  push_cast at h₀ h₀' h₁ h₁'
  unfold arrival
  exact abs_le.mpr ⟨by linarith only [h₀',h₁],by linarith only [h₀,h₁']⟩

lemma both_pinned (g : S.Gates) (H : S.Symmetric) {k K : ℕ} (hk : k ≤ K)
    (hK : ∀ a : ℤ → ℤ, (∀ n, a n + k ≤ a (n + 1)) →
      ∃ x : ℤ → Start, ∀ n, Returns S.Z (x n) ∧ S.land (x n) = x (n + 1) ∧
        (x n).1.1 ∈ g.year (a n)) (u v : ℕ → ℕ) :
    ∃ p : Start, p.1.1 ∈ Icc g.α g.β ∧
      Pinned S (2 * π * K) (g.β - g.α) p u ∧
      Pinned S (2 * π * K) (g.β - g.α) (rev p) v := by
  obtain ⟨a, ha0, ha, ha'⟩ := years K u
  obtain ⟨b, hb0, hb, hb'⟩ := years K v
  obtain ⟨m, hm, hma, hmb⟩ := Gates.exists_glued ha0 hb0 ha hb
  obtain ⟨x, hx⟩ := hK m fun n => by have := hm n; omega
  have h1 : ∀ n : ℕ, S.land^[n] (x 0) = x n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, (hx n).2.1]
      push_cast
      rfl
  refine ⟨x 0, ?_, pin_years g (b := 0) ha' (fun n => ?_),
    pin_years g (b := -g.j) hb' (fun n => ?_)⟩
  · have h0 := hma 0
    simp [ha0] at h0
    simpa [Gates.year, h0] using (hx 0).2.2
  · rw [h1, add_zero, ← hma]
    exact ⟨(hx n).1, (hx n).2.2⟩
  · obtain ⟨h2, h3, h4⟩ := g.backwards H hx n
    rw [h2]
    rw [hmb, neg_neg] at h4
    exact ⟨h3, h4⟩

lemma prefix_stable (w : Window S R W) (hp : Tracks S R W p u)
    {v : ℕ → ℕ → ℕ} {f : ℕ → Start} (ht : Tendsto f atTop (𝓝 p))
    (hf : ∀ i, Tracks S R W (f i) (v i)) (n : ℕ) :
    ∀ᶠ i in atTop, stamp (v i) n = stamp u n := by
  have hc (j : ℕ) : ∀ᶠ i in atTop, truncated (S.land^[j] (f i)) (S.land^[j] p) < 1 := by
    have hu := (continuousAt_iterate_land (S := S) (p := p) (n := j)
      (fun i _ => (hp i).1)).tendsto.comp ht
    filter_upwards [Metric.tendsto_nhds.mp hu 1 zero_lt_one] with i hi
    exact min_lt_of_right_lt hi
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [ih,hc n,hc (n+1)] with i hi ha hb
    have he : v i n = u n := by
      by_contra hn
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at hb
      exact (distinct_windows w.separated w.W_nonneg (hf i n) (hp n) hn).elim
        ha.not_ge hb.not_ge
    rw [stamp,stamp,hi,he]

lemma pinned_limit (w : Window S R W) (hp : Tracks S R W p u)
    {v : ℕ → ℕ → ℕ} {f : ℕ → Start} (ht : Tendsto f atTop (𝓝 p))
    (hf : ∀ i, Pinned S R W (f i) (v i)) : Pinned S R W p u := by
  refine ⟨hp,fun n => ?_⟩
  have hu := (continuousAt_iterate_land (S := S) (p := p) (n := n)
    (fun i _ => (hp i).1)).tendsto.comp ht
  have hd : Continuous (fun p : Start => p.1.1) := by fun_prop
  have hv : Tendsto (fun i => arrival S (f i) n) atTop (𝓝 (arrival S p n)) :=
    (hd.continuousAt.tendsto.comp hu).sub (hd.continuousAt.tendsto.comp ht)
  refine le_of_tendsto (hv.sub_const _).abs ?_
  filter_upwards [prefix_stable w hp ht (fun i => (hf i).1) n] with i hi
  simpa only [hi] using (hf i).2 n

end ThreeBody.SitnikovSize.Twin.Segment

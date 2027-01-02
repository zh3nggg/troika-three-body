import ThreeBody.StarVelocity.Sig
import ThreeBody.StarVelocity.Exist
/-! Continuation of a relation from the real line to the upper half plane, through one gap. -/
open Real Set Filter Topology
namespace ThreeBody.StarVelocity

noncomputable def L (n T : ℝ) (k : ℤ) (z : ℂ) : ℂ := n * (z - T) - (2 * π * k : ℝ)
lemma L_re (n T : ℝ) (k : ℤ) (z : ℂ) : (L n T k z).re = n * (z.re - T) - 2 * π * k := by simp [L]
lemma L_im (n T : ℝ) (k : ℤ) (z : ℂ) : (L n T k z).im = n * z.im := by
  rw [L, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul]; simp
lemma L_real (n T : ℝ) (k : ℤ) (t : ℝ) : L n T k t = ((n * (t - T) - 2 * π * k : ℝ) : ℂ) := by simp [L]
lemma L_an (n T : ℝ) (k : ℤ) (z : ℂ) : AnalyticAt ℂ (L n T k) z := by unfold L; fun_prop

/-- the term of one planet -/
noncomputable def W (a b : ℝ) (z : ℂ) : ℂ := a * Complex.cos z + b * Complex.sin z
lemma W_an (a b : ℝ) (z : ℂ) : AnalyticAt ℂ (W a b) z := by unfold W; fun_prop

theorem surj {e : ℝ} (h0 : 0 < e) (h1 : e < 1) : Surj e := fun _ hM => K_surj h0 h1 hM

lemma planet {n e T a b : ℝ} {E : ℝ → ℝ} (hn : 0 < n) (h0 : 0 < e) (h1 : e < 1)
    (hE : ∀ t, E t - e * sin (E t) = n * (t - T)) (x : ℝ) (k : ℤ)
    (hk : 0 < n * (x - T) - 2 * π * k ∧ n * (x - T) - 2 * π * k < 2 * π) :
    ∃ p : ℂ → ℂ, AnalyticAt ℂ p x ∧ (∀ᶠ t : ℝ in 𝓝 x, p t = W a b (E t)) ∧
      ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → p z = W a b (Eh e (L n T k z)) := by
  have hE' : ∀ m, (E (T + (m + 2 * π * k) / n) - 2 * π * k) -
      e * sin (E (T + (m + 2 * π * k) / n) - 2 * π * k) = m := fun m => by
    have h2 := hE (T + (m + 2 * π * k) / n)
    have h3 : n * (T + (m + 2 * π * k) / n - T) = m + 2 * π * k := by field_simp; ring
    rw [h3] at h2
    have h4 : 2 * π * (k : ℝ) = k * (2 * π) := by ring
    rw [h4] at h2 ⊢
    rw [sin_sub_int_mul_two_pi]
    linarith
  obtain ⟨ψ, p1, p2, p3⟩ := real_branch h0 h1 hE' (n * (x - T) - 2 * π * k)
  have hL : Tendsto (L n T k) (𝓝 (x : ℂ)) (𝓝 ((n * (x - T) - 2 * π * k : ℝ) : ℂ)) := by
    rw [← L_real]; exact (L_an _ _ _ _).continuousAt
  refine ⟨fun z => W a b (ψ (L n T k z)), ?_, ?_, ?_⟩
  · have q : AnalyticAt ℂ (fun z => ψ (L n T k z)) x :=
      AnalyticAt.comp_of_eq p1 (L_an _ _ _ _) (L_real _ _ _ _)
    exact (W_an _ _ _).comp_of_eq q rfl
  · have ht : Tendsto (fun t : ℝ => n * (t - T) - 2 * π * k) (𝓝 x) (𝓝 (n * (x - T) - 2 * π * k)) := by
      apply Continuous.tendsto; fun_prop
    filter_upwards [ht.eventually p2] with t q
    have h3 : T + (n * (t - T) - 2 * π * k + 2 * π * k) / n = t := by field_simp; ring
    have h4 : 2 * π * (k : ℝ) = k * (2 * π) := by ring
    rw [L_real, q, h3, W, W, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, h4, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  · filter_upwards [hL.eventually (p3 hk.1 hk.2)] with z q hz
    rw [q (by rw [L_im]; exact mul_pos hn hz)]

section
variable {ι : Type*} {s : Finset ι} {n e T α β : ι → ℝ} {E : ι → ℝ → ℝ} {G : ℂ → ℂ}

lemma transfer {p φ : ι → ℂ → ℂ} {g : ι → ℝ → ℂ} (hG : Differentiable ℂ G) (x : ℝ)
    (p1 : ∀ i ∈ s, AnalyticAt ℂ (p i) x) (p2 : ∀ i ∈ s, ∀ᶠ t : ℝ in 𝓝 x, p i t = g i t)
    (p3 : ∀ i ∈ s, ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → p i z = φ i z) (h : ∀ t : ℝ, ∑ i ∈ s, g i t = G t) :
    ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → ∑ i ∈ s, φ i z = G z := by
  have hP : AnalyticAt ℂ (fun z => ∑ i ∈ s, p i z - G z) x :=
    (Finset.analyticAt_fun_sum _ p1).sub (hG.analyticAt _)
  have hr : ∀ᶠ t : ℝ in 𝓝 x, ∑ i ∈ s, p i t - G t = 0 := by
    filter_upwards [(Filter.eventually_all_finset s).2 p2] with t ht
    rw [Finset.sum_congr rfl ht, h t, sub_self]
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have hf : ∃ᶠ z in 𝓝[≠] (x : ℂ), ∑ i ∈ s, p i z - G z = 0 :=
    ht.frequently (hr.filter_mono nhdsWithin_le_nhds).frequently
  filter_upwards [hP.frequently_zero_iff_eventually_zero.1 hf, (Filter.eventually_all_finset s).2 p3] with z q1 q2 hz
  rw [← sub_eq_zero, ← q1, Finset.sum_congr rfl fun i hi => (q2 i hi hz)]

lemma local_rel (hn : ∀ i ∈ s, 0 < n i) (h0 : ∀ i ∈ s, 0 < e i) (h1 : ∀ i ∈ s, e i < 1)
    (hE : ∀ i ∈ s, ∀ t, E i t - e i * sin (E i t) = n i * (t - T i)) (hG : Differentiable ℂ G)
    (h : ∀ t : ℝ, ∑ i ∈ s, W (α i) (β i) (E i t) = G t) (x : ℝ) (k : ι → ℤ)
    (hk : ∀ i ∈ s, 0 < n i * (x - T i) - 2 * π * k i ∧ n i * (x - T i) - 2 * π * k i < 2 * π) :
    ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → ∑ i ∈ s, W (α i) (β i) (Eh (e i) (L (n i) (T i) (k i) z)) = G z := by
  have hb : ∀ i, ∃ p : ℂ → ℂ, i ∈ s → AnalyticAt ℂ p x ∧ (∀ᶠ t : ℝ in 𝓝 x, p t = W (α i) (β i) (E i t)) ∧
      ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → p z = W (α i) (β i) (Eh (e i) (L (n i) (T i) (k i) z)) := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨p, hp⟩ := planet (a := α i) (b := β i) (hn i hi) (h0 i hi) (h1 i hi) (hE i hi) x (k i) (hk i hi)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose p hp using hb
  exact transfer (φ := fun i z => W (α i) (β i) (Eh (e i) (L (n i) (T i) (k i) z)))
    (g := fun i t => W (α i) (β i) (E i t)) hG x (fun i hi => (hp i hi).1) (fun i hi => (hp i hi).2.1)
    (fun i hi => (hp i hi).2.2) h

lemma upper_rel (hn : ∀ i ∈ s, 0 < n i) (h0 : ∀ i ∈ s, 0 < e i) (h1 : ∀ i ∈ s, e i < 1)
    (hE : ∀ i ∈ s, ∀ t, E i t - e i * sin (E i t) = n i * (t - T i)) (hG : Differentiable ℂ G)
    (h : ∀ t : ℝ, ∑ i ∈ s, W (α i) (β i) (E i t) = G t) (x : ℝ) (k : ι → ℤ)
    (hk : ∀ i ∈ s, 0 < n i * (x - T i) - 2 * π * k i ∧ n i * (x - T i) - 2 * π * k i < 2 * π)
    {H : ℝ} (hH0 : 0 < H) (hH : ∀ i ∈ s, sig (e i) ≤ n i * H) (z : ℂ) (hz : H < z.im) :
    ∑ i ∈ s, W (α i) (β i) (Eh (e i) (L (n i) (T i) (k i) z)) = G z := by
  have hd : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, 0 < n i * (y - T i) - 2 * π * k i ∧ n i * (y - T i) - 2 * π * k i < 2 * π := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have ht : Tendsto (fun t : ℝ => n i * (t - T i) - 2 * π * k i) (𝓝 x) (𝓝 (n i * (x - T i) - 2 * π * k i)) := by
      apply Continuous.tendsto; fun_prop
    exact (ht.eventually (lt_mem_nhds (hk i hi).1)).and (ht.eventually (gt_mem_nhds (hk i hi).2))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 hd
  set A : Set ℂ := {z | 0 < z.im} ∩ ({z | x - δ < z.re} ∩ {z | z.re < x + δ})
  set B : Set ℂ := {z | H < z.im}
  have cA : Convex ℝ A := (convex_halfSpace_im_gt 0).inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))
  have cB : Convex ℝ B := convex_halfSpace_im_gt H
  have hU : IsPreconnected (A ∪ B) := by
    refine IsPreconnected.union (⟨x, H + 1⟩ : ℂ) ?_ ?_ cA.isPreconnected cB.isPreconnected
    · exact ⟨by show (0 : ℝ) < H + 1; linarith, by show x - δ < x; linarith, by show x < x + δ; linarith⟩
    · show H < H + 1; linarith
  have hD : ∀ w ∈ A ∪ B, ∀ i ∈ s, L (n i) (T i) (k i) w ∈ D (e i) := by
    rintro w (hw | hw) i hi
    · have h2 := hd (y := w.re) (by rw [Real.dist_eq, abs_lt]; have g1 : x - δ < w.re := hw.2.1; have g2 : w.re < x + δ := hw.2.2; constructor <;> linarith) i hi
      refine ⟨by rw [L_im]; exact mul_pos (hn i hi) hw.1, Or.inl ?_⟩
      rw [L_re]; exact ⟨h2.1.ne', h2.2.ne⟩
    · have hw' : H < w.im := hw
      refine ⟨by rw [L_im]; exact mul_pos (hn i hi) (hH0.trans hw'), Or.inr ?_⟩
      rw [L_im]
      exact (hH i hi).trans_lt (mul_lt_mul_of_pos_left hw' (hn i hi))
  have hF : AnalyticOnNhd ℂ (fun z => ∑ i ∈ s, W (α i) (β i) (Eh (e i) (L (n i) (T i) (k i) z)) - G z) (A ∪ B) := by
    intro w hw
    refine (Finset.analyticAt_fun_sum _ fun i hi => ?_).sub (hG.analyticAt _)
    exact (W_an _ _ _).comp_of_eq ((Eh_analytic (h0 i hi) (h1 i hi) (surj (h0 i hi) (h1 i hi))
      (hD w hw i hi)).comp_of_eq (L_an _ _ _ _) rfl) rfl
  obtain ⟨ρ, hρ, hl⟩ := Metric.eventually_nhds_iff.1 (local_rel hn h0 h1 hE hG h x k hk)
  set y := min (ρ / 2) 1
  have hy : 0 < y := lt_min (by linarith) one_pos
  have hyρ : y < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hz0 : (⟨x, y⟩ : ℂ) ∈ A ∪ B :=
    Or.inl ⟨hy, by show x - δ < x; linarith, by show x < x + δ; linarith⟩
  have hball : ∀ᶠ w in 𝓝 (⟨x, y⟩ : ℂ), dist w (x : ℂ) < ρ ∧ 0 < w.im := by
    have o1 : IsOpen {w : ℂ | dist w (x : ℂ) < ρ} := isOpen_lt (by fun_prop) continuous_const
    have o2 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    refine (o1.inter o2).mem_nhds ⟨?_, hy⟩
    show dist (⟨x, y⟩ : ℂ) (x : ℂ) < ρ
    have : (⟨x, y⟩ : ℂ) - x = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [dist_eq_norm, this]
    simpa [abs_of_pos hy] using hyρ
  have := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz0
    (by filter_upwards [hball] with w hw; simp [hl hw.1 hw.2]) (Or.inr hz : z ∈ A ∪ B)
  exact sub_eq_zero.1 this

end
end ThreeBody.StarVelocity

import ThreeBody.SitnikovSize.CountTrackScale

/-!
Inverse images of half-step target values prescribe the clock. Small
flights on the negative side then occur in pairs with the preceding
long flight as far as the asymptotic count is concerned.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory RareDigit

structure Grid (F : Request) (u : Bool) (A s : ℝ) where
  K : ℕ
  r : ℕ → ℝ
  start : ∀ n, 1 ≤ r n
  hit : ∀ n, F (r n) = K-half u + stride u*n
  cost : ∀ n i, i < 2*size (r (n+1)) → factor A i ^ s ≤ (size (r n):ℝ)

variable {F : Request} {u : Bool} {A s : ℝ}

theorem grid_late (hA : 1 ≤ A) (hs : 0 < s) (hu : s < margin F u) :
    ∀ᶠ K : ℕ in atTop, ∃ G : Grid F u A s, G.K = K := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((width_cost hA hs hu).and (eventually_ge_atTop (1:ℝ)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (F R + half u))] with K hK
  have hc := zero_lt_one.trans_le (stride_bounds u).1
  have hh (n : ℕ) : F R ≤ (K:ℝ)-half u+stride u*n := by
    linarith only [hK,mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)]
  choose r hr ht using fun n => F.hit (hh n)
  refine ⟨⟨K,r,fun n => (hR _ (hr n)).2,ht,?_⟩,rfl⟩
  intro n i hi
  have he : F (r (n+1))-F (r n) = stride u := by rw [ht,ht,Nat.cast_succ]; ring
  have hl := F.strict.lt_iff_lt.mp (sub_pos.mp (he.symm ▸ hc : 0 < F (r (n+1))-F (r n)))
  have hb : r (n+1)-r n ≤ stride u/F.low :=
    (le_div_iff₀' F.pos).mpr ((F.slope hl.le).1.trans_eq he)
  exact (hR _ (hr n)).1 hb hi

theorem grid (hA : 1 ≤ A) (hs : 0 < s) (hu : s < margin F u) : Nonempty (Grid F u A s) := by
  obtain ⟨_,G,_⟩ := (grid_late hA hs hu).exists
  exact ⟨G⟩

namespace Grid
variable (G : Grid F u A s)

lemma strict : StrictMono G.r := by
  intro n m h
  apply F.strict.lt_iff_lt.mp
  rw [G.hit,G.hit]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (by exact_mod_cast h)
    (zero_lt_one.trans_le (stride_bounds u).1)) _

lemma grows (n : ℕ) : (n:ℝ) ≤ F.high*G.r n := by
  have hh := (F.slope (G.strict.monotone (Nat.zero_le n))).2
  rw [G.hit,G.hit,Nat.cast_zero,mul_zero] at hh
  have hu := mul_nonneg F.high_pos.le (zero_le_one.trans (G.start 0))
  linarith only [hh,hu,le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) n) (stride_bounds u).1]

lemma large : Tendsto G.r atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (F.high*b))] with n hn
  exact le_of_mul_le_mul_left (hn.trans (G.grows n)) F.high_pos

def width (n : ℕ) :=
  if level u (n+1) = level u n then size (G.r 0) else size (G.r (level u (n+1)))

lemma width_ge (n : ℕ) : 2 ≤ G.width n := by unfold width; split <;> exact size_ge _

lemma slot_eq (k : ℕ) : G.width (slot u k) = size (G.r (k+1)) := by
  have h₀ : level u (slot u k) = k := by cases u <;> simp [level,slot]; omega
  have h₁ : level u (slot u k+1) = k+1 := by cases u <;> simp [level,slot]; omega
  simp [width,h₀,h₁]

lemma width_even (G : Grid F true A s) (k : ℕ) : G.width (2*k) = size (G.r 0) := by
  have h : level true (2*k+1) = level true (2*k) := by simp [level]; omega
  simp [width,h]

lemma bounded (k n : ℕ) (hn : n ≤ slot u k) : G.width n ≤ size (G.r (k+1)) := by
  have h : level u (n+1) ≤ k+1 := by cases u <;> simp [level,slot] at hn ⊢ <;> omega
  unfold width
  split
  · exact size_mono (G.strict.monotone (Nat.zero_le _))
  · exact size_mono (G.strict.monotone h)

lemma costs {n i : ℕ} (hi : i < 2*G.width n) :
    factor A i ^ s ≤ (size (G.r (level u n)):ℝ) ∧
    factor A i ^ s * (size (G.r (level u (n+1))):ℝ) ≤
      (size (G.r (level u n)):ℝ) * (G.width n:ℝ) := by
  by_cases hn : level u (n+1) = level u n
  · rw [width,ite_eq_left hn] at hi ⊢
    rw [hn]
    have h₀ := size_mono (G.strict.monotone (Nat.zero_le (0+1)))
    have hh := G.cost 0 i (hi.trans_le (Nat.mul_le_mul_left _ h₀))
    have hg : (size (G.r 0):ℝ) ≤ size (G.r (level u n)) :=
      by exact_mod_cast size_mono (G.strict.monotone (Nat.zero_le _))
    exact ⟨hh.trans hg,by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hh (by positivity)⟩
  · have hh := (level_step u n).resolve_left hn
    rw [width,ite_eq_right hn] at hi ⊢
    rw [hh] at hi
    have hu := G.cost (level u n) i hi
    exact ⟨hu,mul_le_mul_of_nonneg_right hu (by positivity)⟩

end Grid
end ThreeBody.SitnikovSize.CountTrack

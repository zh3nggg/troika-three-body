import ThreeBody.SitnikovSize.CrossEntry

/-!
Large first excursions on the bounded side of a fixed-date velocity frontier.

The frontier is taken *in the one-dimensional space of speeds at one
specified crossing date*. The height cap begins at the first return.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open scoped ENNReal
namespace ThreeBody.SitnikovSize.Cross

variable {S : System} {R W t v C : ℝ} {q : Start}

def boundedSpeeds (S : System) (t : ℝ) : Set ℝ :=
  {v | ∃ hv : 0 < v, ∃ B, ∀ r ≥ 0, |S.Z (start t v hv) r| ≤ B}

/-- A prescribed large first excursion, followed immediately by a fixed
height cap, with no delay after the first return. -/
def excursions (S : System) (t A C : ℝ) : Set ℝ :=
  {v | ∃ hv : 0 < v,
    let q := start t v hv
    Returns S.Z q ∧ (∃ r ∈ Ioo 0 (returnTime S.Z q), A < S.Z q r) ∧
    ∀ r ≥ returnTime S.Z q, |S.Z q r| ≤ C}

/-- The entire flight is dominated by ballistic motion with the uniform
returning-speed bound. -/
lemma capped {M : ℝ} (hr : ∀ i, Returns S.Z (S.land^[i] q))
    (hm : ∀ i, returnTime S.Z (S.land^[i] q) ≤ M) :
    ∀ r ≥ 0, |S.Z q r| ≤ (1 / √S.m + 1) * M := by
  intro r h₀
  obtain ⟨i,_,hl,hu⟩ := exists_flight hr 0 (t := r) (by simpa using h₀)
  rw [iterate_date (hr i)] at hu
  let s := r - ((S.land^[i] q).1.1 - q.1.1)
  have hs : 0 ≤ s := sub_nonneg.mpr hl
  have ht : s < returnTime S.Z (S.land^[i] q) := by unfold s; linarith
  have h := abs_Z_after_iterate (n := i) (fun j _ => hr j) s
  rw [show (S.land^[i] q).1.1 - q.1.1 + s = r by unfold s; ring] at h
  have hp := (S.launch.spec (hr i)).2.2.1
  have hpos : 0 ≤ S.Z (S.land^[i] q) s := by
    rcases hs.eq_or_lt with he|he
    · rw [← he,Z_zero]
    · exact (hp s ⟨he,ht⟩).le
  rw [h,abs_of_nonneg hpos]
  exact (height_le_line hs (fun u hu => hp u ⟨hu.1,hu.2.trans ht⟩)).trans
    (mul_le_mul (speed_le_of_returns (hr i)) (ht.le.trans (hm i)) hs (by positivity))

lemma frontiers (hb : v ∈ boundedSpeeds S t) (ho : v ∈ closure (velocities S t)) :
    v ∈ frontier (boundedSpeeds S t) ∩ frontier (velocities S t) := by
  have h : boundedSpeeds S t ⊆ (velocities S t)ᶜ := by
    rintro u ⟨hu,B,hB⟩ ⟨hu',ho'⟩
    obtain ⟨r,hr,h⟩ := ho'.1 B 0
    exact h.not_ge (hB r hr)
  have h' : velocities S t ⊆ (boundedSpeeds S t)ᶜ := fun _ hx hy => h hy hx
  rw [frontier_eq_closure_inter_closure,frontier_eq_closure_inter_closure]
  exact ⟨⟨subset_closure hb,closure_mono h' ho⟩,
    ho,subset_closure (h hb)⟩

def speedSet (S : System) (t A C : ℝ) : Set ℝ :=
  boundedSpeeds S t ∩ (frontier (boundedSpeeds S t) ∩ frontier (velocities S t)) ∩
    excursions S t A C

def sturm (S : System) (A : ℝ) := π * √((A ^ 2 + S.M) * √(A ^ 2 + S.M))

lemma speedSet_of_tracks {A : ℝ} {u : ℕ → ℕ} {N : ℕ}
    (he : q.1.1 = t) (hc : q.1.2 ∈ closure (velocities S t))
    (hr : Returns S.Z q) (hl : sturm S A < returnTime S.Z q)
    (ht : Tracks S R W (S.land q) u) (hu : ∀ n, u n < N) (hR : 0 < R) :
    q.1.2 ∈ speedSet S t A ((1 / √S.m + 1) * (W + R * ((N:ℝ) + 1))) := by
  have high : ∃ r ∈ Ioo 0 (returnTime S.Z q), A < S.Z q r := by
    by_contra! h
    exact hl.not_ge (returnTime_le_of_bounded hr h)
  let M := W + R * ((N:ℝ) + 1)
  have hm (n) : returnTime S.Z (S.land^[n] (S.land q)) ≤ M := by
    have hu' : (u n : ℝ) < N := by exact_mod_cast hu n
    unfold M
    linarith [(abs_le.mp (ht n).2).2, mul_lt_mul_of_pos_left hu' hR]
  have hq (n) : Returns S.Z (S.land^[n] q) := by
    cases n with
    | zero => exact hr
    | succ i => rw [Function.iterate_succ_apply]; exact (ht i).1
  have hb : q ∈ boundedLaunches S := by
    refine bounded_of_flight_bound hq (C := M) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Function.iterate_succ_apply]
    exact hm i
  have eq : start t q.1.2 q.2 = q := Subtype.ext (Prod.ext he.symm rfl)
  have hb' : q.1.2 ∈ boundedSpeeds S t := ⟨q.2, by rw [eq]; exact hb.2⟩
  refine ⟨⟨hb',frontiers hb' hc⟩,q.2,?_⟩
  rw [eq]
  refine ⟨hr,high,fun r h => ?_⟩
  have hz := (Z_after hr (r - returnTime S.Z q)).1
  rw [add_sub_cancel] at hz
  rw [hz,abs_neg]
  exact capped (fun i => (ht i).1) hm _ (sub_nonneg.mpr h)

/-- The inverse Hölder exponent and the post-return ceiling can both be fixed
before the date, speed-window width, and desired first height are chosen. -/
theorem bounded_slice (g : S.Gates) (H : S.Symmetric) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∃ C > 0, ∀ t ε : ℝ, 0 < ε → ∀ A : ℝ,
      ENNReal.ofReal s ≤ dimH (speedSet S t A C ∩ Ioo (S.speed t-ε) (S.speed t)) := by
  obtain ⟨R,hR⟩ := window_exists H (sub_nonneg.mpr g.lt.le)
  obtain ⟨K,hK⟩ := exists_nat_gt (max R (g.threshold+(g.β-g.α)) / (2*π))
  rw [div_lt_iff₀ two_pi_pos] at hK
  obtain ⟨V⟩ := hR (2*π*K) (by linarith [le_max_left R (g.threshold+(g.β-g.α))])
  obtain ⟨s,hs,N,D,hD,u,hu,decode⟩ := finite_decoder V
  have hs₀ : 0 < s := by linarith [hs.1]
  have hk : g.threshold+(g.β-g.α) < 2*π*K := by
    linarith [le_max_right R (g.threshold+(g.β-g.α))]
  let C := (1 / √S.m + 1) * (g.β-g.α + 2*π*K * ((N:ℝ) + 1))
  have hC : 0 < C := by
    have := S.m_pos
    have := V.R_pos
    have := sub_pos.mpr g.lt
    unfold C
    positivity
  refine ⟨s,hs,C,hC,fun t ε hε A => ?_⟩
  obtain ⟨T,_,L,hL,hmod⟩ := landing_modulus H
  obtain ⟨M,hM,h⟩ := fixed_entry g H hk V.R_pos (orbit_at S t) hε (max T (sturm S A + 1))
  rw [orbit_date] at h
  choose f he hI hc hr hl hm ht using fun x => h (u x)
  have hB := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hL (cost_ge hM))
  have hT (i) := (le_max_left _ _).trans (hl i)
  refine dimension_interval hs₀ (show 0 < D * (L * cost M)^s by positivity)
    (fun x => (f x).1.2) (fun x => ⟨?_,hI x⟩) ?_
  · exact speedSet_of_tracks (he x) (hc x) (hr x)
      (by linarith [hl x, le_max_right T (sturm S A + 1)]) (ht x) (hu x) V.R_pos
  · intro x y
    have hi := decode x y _ _ (ht x) (ht y)
    have h₁ := hmod _ _ (hr x) (hr y) (hT x) (hT y) M (hm x) (hm y)
    have hd : dist (f x) (f y) = dist (f x).1.2 (f y).1.2 := by
      change dist (f x).1 (f y).1 = _
      rw [Prod.dist_eq,he,he,dist_self,max_eq_right dist_nonneg]
    have h₂ : truncated (S.land (f x)) (S.land (f y)) ≤ dist (f x) (f y) * (L * cost M) :=
      h₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)
    have hb := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) h₂ hs₀.le) hD.le
    rw [Real.mul_rpow dist_nonneg hB.le,hd] at hb
    exact hi.trans (hb.trans_eq (by ring))

theorem kepler_bounded_slice {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∃ C > 0, ∀ t ε : ℝ, 0 < ε → ∀ A : ℝ,
      ENNReal.ofReal s ≤ dimH (speedSet K.system t A C ∩
        Ioo (K.system.speed t-ε) (K.system.speed t)) := by
  obtain ⟨g,_⟩ := K.exists_gates
  exact bounded_slice g K.symmetric

end ThreeBody.SitnikovSize.Cross

import ThreeBody.SitnikovSize.KernelNorm

/-!
One binary target attains the largest possible asymptotic error.
A cylinder on which one tail always fits would allow every binary
target to be interpolated on a still later tail.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

variable {w : ℕ → Row} {q : ℝ} {N : ℕ}

def good (w : ℕ → Row) (q : ℝ) (N : ℕ) :=
  {b : ℕ → Bool | dual (tail w N) (tail (digit b) N) q}

lemma good_closed (w : ℕ → Row) (q : ℝ) (N : ℕ) : IsClosed (good w q N) := by
  have hc (i) : Continuous (fun b => tail (digit b) N i) :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1:ℝ) else 0)).comp
      (continuous_apply (N+i))
  simp only [good,dual,ofPred_forall]
  refine isClosed_iInter fun T => isClosed_iInter fun l => ?_
  exact isClosed_le (continuous_finsetSum _ (fun n _ => continuous_const.mul (hc n)))
    continuous_const

lemma good_interior (hq : 0 ≤ q) (h : (interior (good w q N)).Nonempty) : worst w ≤ q := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨I,U,hU,hs⟩ := isOpen_pi_iff.mp isOpen_interior x hx
  let M := N+I.sup id+1
  refine worst_le ⟨hq,M,(lowerBound_iff hq).mpr fun b => ?_⟩
  let y (k : ℕ) := if k < M then x k else b (k-M)
  have hy : y ∈ good w q N := by
    refine interior_subset (hs ?_)
    intro k hk
    have hl : k ≤ I.sup id := Finset.le_sup (f := id) hk
    have he : k < M := by unfold M; omega
    simpa only [y,ite_eq_left he] using (hU k hk).2
  obtain ⟨f,hf,ha⟩ := (dual_iff hq).mp hy
  refine ⟨f,hf,fun n => ?_⟩
  have he : N+(M-N+n) = M+n := by unfold M; omega
  have h' := ha (M-N+n)
  simpa only [tail,he,digit,y,ite_eq_right (not_lt.mpr (Nat.le_add_right M n)),
    Nat.add_sub_cancel_left] using h'

theorem worst_residual (w : ℕ → Row) :
    ∀ᶠ b in residual (ℕ → Bool), optimum w (digit b) = worst w := by
  rcases (worst_mem w).1.eq_or_lt with he|hw
  · exact Eventually.of_forall fun b =>
      (optimum_le_worst w (digit_legal b)).antisymm
        (he.symm.le.trans ((digit_legal b).optimum_mem w).1)
  let q (j : ℕ) := max 0 (worst w-1/(j+1:ℝ))
  have hq (j) : q j < worst w := max_lt hw (sub_lt_self _ (by positivity))
  have hh : ∀ᶠ b in residual (ℕ → Bool), ∀ j N, b ∉ good w (q j) N := by
    refine eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun N => ?_
    have he : interior (good w (q j) N) = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h => (hq j).not_ge (good_interior (le_max_left _ _) h))
    obtain ⟨ho,hd⟩ := isClosed_isNowhereDense_iff_compl.mp
      ⟨good_closed w (q j) N,(good_closed _ _ _).isNowhereDense_iff.mpr he⟩
    exact residual_of_dense_open ho hd
  filter_upwards [hh] with b hb
  refine (optimum_le_worst w (digit_legal b)).antisymm (le_of_not_gt fun h => ?_)
  have hd := sub_pos.mpr h
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(worst w-optimum w (digit b)))
  have he : 1/(j+1:ℝ) < worst w-optimum w (digit b) := by
    exact (div_lt_iff₀' (by positivity : 0 < (j+1:ℝ))).mpr
      ((div_lt_iff₀ hd).mp (hj.trans (by linarith : (j:ℝ) < j+1)))
  have hu : optimum w (digit b) < q j := lt_max_of_lt_right (by linarith only [he])
  obtain ⟨_,⟨N,rfl⟩,hN⟩ := exists_lt_of_csInf_lt (range_nonempty _) hu
  have hf := (price_iff ((digit_legal b).after N) (le_max_left _ _ : 0 ≤ q j)).mp hN.le
  exact hb j N hf.dual

theorem worst_binary (w : ℕ → Row) : ∃ b, optimum w (digit b) = worst w := by
  have hd : Dense {b : ℕ → Bool | optimum w (digit b) = worst w} :=
    dense_of_mem_residual (worst_residual w)
  exact hd.nonempty

end ThreeBody.SitnikovSize.Twin.Kernel

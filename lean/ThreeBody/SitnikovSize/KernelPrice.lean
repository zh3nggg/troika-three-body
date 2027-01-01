import ThreeBody.SitnikovSize.KernelDual

/-!
Numerical optimum over all finite linear certificates, followed by
a tail infimum. A constant half signal gives the universal upper bound.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

def legalTarget (c : ℕ → ℝ) := ∀ n, c n ∈ Icc (0:ℝ) 1

def values (w : ℕ → Row) (c : ℕ → ℝ) :=
  insert (0:ℝ) {v | ∃ (T : Finset ℕ) (l : ℕ → ℝ), 0 < ∑ n ∈ T, |l n| ∧
    v = ((∑ n ∈ T, l n*c n) - supportCost w T l) / ∑ n ∈ T, |l n|}

def price (w : ℕ → Row) (c : ℕ → ℝ) := sSup (values w c)
def tail {α : Type*} (w : ℕ → α) (N n : ℕ) := w (N+n)
def optimum (w : ℕ → Row) (c : ℕ → ℝ) :=
  sInf (range (fun N => price (tail w N) (tail c N)))

variable {w : ℕ → Row} {c : ℕ → ℝ} {q ε : ℝ} {N : ℕ}

lemma dual.upper (h : dual w c q) (hq : 0 ≤ q) :
    ∀ v ∈ values w c, v ≤ q := by
  rintro v (rfl|⟨T,l,hl,rfl⟩)
  · exact hq
  · rw [div_le_iff₀ hl]
    linarith only [h T l]

lemma legalTarget.half (hc : legalTarget c) (w : ℕ → Row) : feasible w c (1/2) := by
  refine ⟨fun _ => 1/2,fun _ => by norm_num,fun n => ?_⟩
  rw [Row.eval_const,abs_le]
  exact ⟨by linarith only [(hc n).2],by linarith only [(hc n).1]⟩

lemma legalTarget.bdd (hc : legalTarget c) (w : ℕ → Row) : BddAbove (values w c) :=
  ⟨1/2,fun _ hv => (hc.half w).dual.upper (by norm_num) _ hv⟩

lemma legalTarget.price_mem (hc : legalTarget c) (w : ℕ → Row) :
    price w c ∈ Icc (0:ℝ) (1/2) :=
  ⟨le_csSup (hc.bdd w) (Or.inl rfl),
    csSup_le ⟨0,Or.inl rfl⟩ (fun _ hv => (hc.half w).dual.upper (by norm_num) _ hv)⟩

theorem price_iff (hc : legalTarget c) (hq : 0 ≤ q) : price w c ≤ q ↔ feasible w c q := by
  rw [← dual_iff hq]
  constructor
  · intro h T l
    rcases lt_or_ge 0 (∑ n ∈ T, |l n|) with hp|hp
    · have hh : ((∑ n ∈ T, l n*c n) - supportCost w T l) / (∑ n ∈ T, |l n|) ≤ q :=
        (le_csSup (hc.bdd w) (Or.inr ⟨T,l,hp,rfl⟩)).trans h
      rw [div_le_iff₀ hp] at hh
      linarith only [hh]
    · have he := hp.antisymm (Finset.sum_nonneg fun n _ => abs_nonneg (l n))
      have hh := (hc.half w).dual T l
      rw [he,mul_zero] at hh ⊢
      exact hh
  · intro h
    exact csSup_le ⟨0,Or.inl rfl⟩ (fun _ hv => h.upper hq _ hv)

lemma legalTarget.after (hc : legalTarget c) (N : ℕ) : legalTarget (tail c N) :=
  fun _ => hc _

lemma legalTarget.optimum_le (hc : legalTarget c) (w : ℕ → Row) (N : ℕ) :
    optimum w c ≤ price (tail w N) (tail c N) := by
  refine csInf_le ⟨0,?_⟩ (mem_range_self N)
  rintro _ ⟨j,rfl⟩
  exact ((hc.after j).price_mem _).1

lemma legalTarget.optimum_mem (hc : legalTarget c) (w : ℕ → Row) :
    optimum w c ∈ Icc (0:ℝ) (1/2) := by
  refine ⟨le_csInf (range_nonempty _) ?_,(hc.optimum_le w 0).trans ((hc.after 0).price_mem _).2⟩
  rintro _ ⟨j,rfl⟩
  exact ((hc.after j).price_mem _).1

theorem legalTarget.close (hc : legalTarget c) (w : ℕ → Row) (he : 0 < ε) :
    ∃ (N : ℕ) (f : ℤ → ℝ), unitSignal f ∧ ∀ n ≥ N, |(w n).eval f-c n| ≤ optimum w c+ε := by
  have hh : sInf (range (fun N => price (tail w N) (tail c N))) < optimum w c+ε :=
    lt_add_of_pos_right _ he
  obtain ⟨_,⟨N,rfl⟩,hN⟩ := exists_lt_of_csInf_lt (range_nonempty _) hh
  obtain ⟨f,hf,ha⟩ := (price_iff (hc.after N) (add_nonneg (hc.optimum_mem w).1 he.le)).mp hN.le
  refine ⟨N,f,hf,fun n hn => ?_⟩
  simpa only [Kernel.tail,Nat.add_sub_of_le hn] using ha (n-N)

theorem legalTarget.lower (hc : legalTarget c) (hq : 0 ≤ q)
    (h : ∀ ε > 0, ∃ f, unitSignal f ∧ ∀ᶠ n in atTop, |(w n).eval f-c n| ≤ q+ε) :
    optimum w c ≤ q := by
  by_contra! hq'
  have he := half_pos (sub_pos.mpr hq')
  obtain ⟨f,hf,ha⟩ := h _ he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  have hh := (hc.optimum_le w N).trans ((price_iff (hc.after N)
    (add_nonneg hq he.le)).mpr ⟨f,hf,fun n => hN (N+n) (Nat.le_add_right _ _)⟩)
  linarith only [hq',hh]

end ThreeBody.SitnikovSize.Twin.Kernel

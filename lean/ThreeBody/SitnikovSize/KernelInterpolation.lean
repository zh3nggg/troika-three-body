import ThreeBody.SitnikovSize.KernelLabels
import ThreeBody.SitnikovSize.KernelWorst
import ThreeBody.SitnikovSize.KernelTheorem

/-!
Physical interpolation of independent row targets is possible exactly
when asymptotically all the mass can be assigned to disjoint sets.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

variable {w : ℕ → Row} {c : ℕ → ℝ} {S : System} {s : ℝ} {Y : ℝ → Set Start}

lemma disjointMass.fit (hw : disjointMass w) (hc : legalTarget c) :
    ∃ f, unitSignal f ∧ fitsLimit w c 0 f := by
  classical
  obtain ⟨A,ha,hA⟩ := hw
  let f (k : ℤ) := if h : ∃ n, k ∈ A n then c h.choose else 0
  have hf : unitSignal f := by
    intro k
    unfold f
    split
    · exact hc _
    · exact ⟨le_rfl,zero_le_one⟩
  have he (n : ℕ) (k : ℤ) : |f k-c n| ≤ bad (A n) k := by
    by_cases hk : k ∈ A n
    · have h : ∃ m, k ∈ A m := ⟨n,hk⟩
      have hh : h.choose = n := by
        by_contra hn
        exact disjoint_left.mp (ha _ _ hn) h.choose_spec hk
      rw [show f k = c n by unfold f; rw [dite_eq_left h,hh],sub_self,abs_zero]
      exact (bad_range _ _).1
    · rw [bad,ite_eq_right hk]
      exact abs_le.mpr ⟨by linarith only [(hf k).1,(hc n).2],by linarith only [(hf k).2,(hc n).1]⟩
  refine ⟨f,hf,fun ε he' => ?_⟩
  filter_upwards [hA ε he'] with n hn
  rw [zero_add]
  apply le_trans _ hn
  conv_lhs => rhs; rw [← (w n).eval_const (c n)]
  rw [← Row.eval_sub,Row.eval,Row.eval]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_of_nonneg ((w n).pos k)]
  exact mul_le_mul_of_nonneg_left (he n k) ((w n).pos k)

theorem disjointMass.zero (hw : disjointMass w) (hc : legalTarget c) : optimum w c = 0 := by
  obtain ⟨f,hf,h⟩ := hw.fit hc
  exact (hc.lower le_rfl fun ε he => ⟨f,hf,h ε he⟩).antisymm (hc.optimum_mem w).1

theorem disjoint_iff : disjointMass w ↔ worst w = 0 := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := worst_binary w
    exact hb.symm.trans (h.zero (digit_legal b))
  · exact zero_labels

def independent (S : System) (s : ℝ) (Y : ℝ → Set Start) (w : ℕ → Row) :=
  ∀ c, legalTarget c → ∃ C, abundant S Y s C ∧ ∀ j, records S (C j) w c 0

def weakIndependent (S : System) (w : ℕ → Row) :=
  ∀ b, ∃ d x H V i, 0 < H ∧ 0 < V ∧ fitsLimit w (digit b) 0 (fun k => signal S d x 1 H V (k+i))

theorem weakIndependent.disjoint (h : weakIndependent S w) : disjointMass w := by
  obtain ⟨b,hb⟩ := worst_binary w
  obtain ⟨d,x,H,V,i,_,_,hf⟩ := h b
  have hh := single_bound (digit_legal b) d x H V i le_rfl hf
  exact disjoint_iff.mpr ((hb.symm.le.trans hh).antisymm (worst_mem w).1)

theorem independent.weak (h : independent S s Y w) (hs : 0 < s) : weakIndependent S w := by
  intro b
  obtain ⟨C,hC,h⟩ := h _ (digit_legal b)
  have hn : (C 0).Nonempty := by
    have hh := (hC.1 0).2.2.1
    by_contra hb
    rw [not_nonempty_iff_eq_empty.mp hb,dimH_empty] at hh
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*s)).not_ge hh
  obtain ⟨p,hp⟩ := hn
  exact ⟨0,S.stateAt 0 p,1,1,0,zero_lt_one,zero_lt_one,fun _ he =>
    (h 0 0 1 zero_lt_one 1 zero_lt_one 0 _ he).mono fun n hn => (hn p hp).1⟩

theorem disjointMass.independent (hd : disjointMass w) (h : exactLaw S s Y) (hw : reiter w) :
    independent S s Y w := by
  intro c hc
  have hh := (h w hw c hc).2.1
  rwa [hd.zero hc] at hh

def interpolation (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ w, reiter w → (independent S s Y w ↔ disjointMass w) ∧
    (weakIndependent S w ↔ disjointMass w)

lemma exactLaw.interpolation (h : exactLaw S s Y) (hs : 0 < s) :
    interpolation S s Y := by
  intro w hw
  exact ⟨⟨fun hi => (hi.weak hs).disjoint,fun hd => hd.independent h hw⟩,
    ⟨weakIndependent.disjoint,fun hd => (hd.independent h hw).weak hs⟩⟩

theorem kepler_interpolation {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ∃ s Y, geometry K.system (Icc (-(π/2)) (π/2)) s Y ∧
      criterion K.system s Y ∧ exactLaw K.system s Y ∧ interpolation K.system s Y := by
  obtain ⟨s,Y,hg,hu,hl⟩ := kepler_kernels K
  exact ⟨s,Y,hg,hu,hl,hl.interpolation (by linarith only [hg.1.1])⟩

end ThreeBody.SitnikovSize.Twin.Kernel

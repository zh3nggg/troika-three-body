import ThreeBody.SitnikovSize.KernelCriterion
import ThreeBody.SitnikovSize.KernelAttain

/-!
Arbitrary prescribed readings on a Reiter sequence. The exact physical
tolerance is the tail optimum of finite linear certificates. The lower
bound uses a single sector of a single orbit at one fixed date.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

variable {S : System} {s q : ℝ} {Y : ℝ → Set Start} {Z : Set Start}
  {w : ℕ → Row} {f : ℤ → ℝ} {c : ℕ → ℝ}

def records (S : System) (Z : Set Start) (w : ℕ → Row) (c : ℕ → ℝ) (q : ℝ) :=
  ∀ d : ℝ, ∀ H > 0, ∀ V > 0, ∀ i : ℤ, ∀ ε > 0,
    ∀ᶠ n in atTop, ∀ p ∈ Z,
      |(w n).eval (fun k => signal S d (S.stateAt d p) 1 H V (k+i))-c n| ≤ q+ε ∧
      |(w n).eval (fun k => signal S d (S.stateAt d p) (-1) H V (k+i))-(1-c n)| ≤ q+ε

theorem single_bound (hc : legalTarget c) (d : ℝ) (x : ℝ × ℝ) (H V : ℝ) (i : ℤ)
    (hq : 0 ≤ q) (h : fitsLimit w c q (fun k => signal S d x 1 H V (k+i))) :
    optimum w c ≤ q :=
  hc.lower hq fun _ he => ⟨_,fun _ => cell_unit _ _,h _ he⟩

lemma reading_bound {t a : ℝ} (u : Row) (f g : ℤ → ℝ) (i : ℤ) (hg : unitSignal g)
    (ht : |u.eval f-t| ≤ q+a) (ha : |reads u g f 0| ≤ a) (hi : |(i:ℝ)| * u.tv ≤ a) :
    |u.eval (fun k => g (k+i))-t| ≤ q+3*a := by
  simp only [reads,add_zero] at ha
  have hh := (u.shift hg i).trans hi
  rw [abs_le] at ht ha hh ⊢
  constructor <;> linarith only [ht.1,ht.2,ha.1,ha.2,hh.1,hh.2]

lemma tracks.records (h : tracks S Z w f) (hw : reiter w) (hc : fitsLimit w c q f) :
    records S Z w c q := by
  intro d H hH V hV i ε he
  let a := ε/3
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [hc a ha,hw (a/(|(i:ℝ)|+1)) (by positivity),h d H hH V hV 0 a ha]
    with n hn hi h₀
  have hh : |(i:ℝ)| * (w n).tv ≤ a := by
    rw [le_div_iff₀' (by positivity : 0 < |(i:ℝ)|+1)] at hi
    linarith only [hi,(w n).tv_nonneg]
  have hc' : |(w n).eval (fun k => 1-f k)-(1-c n)| ≤ q+a := by
    rw [Row.eval_sub,Row.eval_const,sub_sub_sub_cancel_left,abs_sub_comm]
    exact hn
  intro p hp
  obtain ⟨hu,hl⟩ := h₀ p hp
  rw [show q+ε = q+3*a by unfold a; ring]
  exact ⟨reading_bound _ _ _ i (cell_unit _) hn hu hh,reading_bound _ _ _ i (cell_unit _) hc' hl hh⟩

def exactLaw (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ w, reiter w → ∀ c, legalTarget c →
    optimum w c ∈ Icc 0 (1/2) ∧
    (∃ C, abundant S Y s C ∧ ∀ j, records S (C j) w c (optimum w c)) ∧
    ∀ d x H V i, ∀ q ≥ 0, fitsLimit w c q (fun k => signal S d x 1 H V (k+i)) → optimum w c ≤ q

theorem criterion.exact (h : criterion S s Y) : exactLaw S s Y := by
  intro w hw c hc
  obtain ⟨f,hf,ha⟩ := attained hc hw.escape
  obtain ⟨C,hC,h⟩ := (h w).1.mp hw f hf
  exact ⟨hc.optimum_mem _,⟨C,hC,fun j => (h j).records hw ha⟩,
    fun d x H V i _ hq => single_bound hc d x H V i hq⟩

theorem kepler_kernels {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ∃ s Y, geometry K.system (Icc (-(π/2)) (π/2)) s Y ∧
      criterion K.system s Y ∧ exactLaw K.system s Y := by
  obtain ⟨s,Y,hg,hu⟩ := kepler_criterion K
  exact ⟨s,Y,hg,hu,hu.exact⟩

end ThreeBody.SitnikovSize.Twin.Kernel

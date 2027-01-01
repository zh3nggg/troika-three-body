import ThreeBody.SitnikovSize.KernelRows
import Mathlib.Analysis.LocallyConvex.Separation

/-!
A finite description of the linear observations on an entire sequence.
Continuity for the product topology forces finite coordinate dependence.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

lemma finite_form (L : StrongDual ℝ (ℕ → ℝ)) :
    ∃ (T : Finset ℕ) (l : ℕ → ℝ), ∀ f, L f = ∑ n ∈ T, l n * f n := by
  let U := L ⁻¹' Ioo (-1:ℝ) 1
  have ho : IsOpen U := isOpen_Ioo.preimage L.continuous
  obtain ⟨T,D,hD,hs⟩ := isOpen_pi_iff.mp ho 0 (by simp [U])
  have zero (f : ℕ → ℝ) (hf : ∀ n ∈ T, f n = 0) : L f = 0 := by
    by_contra hn
    have hu : (L f)⁻¹ • f ∈ U := by
      apply hs
      intro i hi
      simpa only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul,hf i hi,mul_zero] using (hD i hi).2
    have hh : L ((L f)⁻¹ • f) < 1 := hu.2
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn] at hh
    exact lt_irrefl _ hh
  let e (i j : ℕ) : ℝ := if j = i then 1 else 0
  refine ⟨T,fun i => L (e i),fun f => ?_⟩
  have hz : L (f-∑ i ∈ T, (f i) • e i) = 0 := by
    apply zero
    intro n hn
    simp [Finset.sum_apply,e,hn]
  rw [map_sub,map_sum] at hz
  rw [sub_eq_zero.mp hz]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

abbrev Plan := (ℤ → ℝ) × (ℕ → ℝ)

def box (q : ℝ) : Set Plan :=
  Icc ((fun _ => 0),(fun _ => -q)) ((fun _ => 1),(fun _ => q))

def project (w : ℕ → Row) : Plan →ₗ[ℝ] (ℕ → ℝ) where
  toFun p n := (w n).eval p.1 + p.2 n
  map_add' p r := by
    funext n
    change (w n).eval (fun k => p.1 k+r.1 k) + (p.2 n+r.2 n) = _+_
    rw [Row.eval_add]
    ring
  map_smul' c p := by
    funext n
    change (w n).eval (fun k => c*p.1 k) + c*p.2 n = c*_
    rw [Row.eval_mul,mul_add]

lemma project_cont (w : ℕ → Row) : Continuous (project w) := by
  refine continuous_pi fun n => ?_
  change Continuous fun p : Plan => (∑ k ∈ (w n).J, (w n).w k * p.1 k)+p.2 n
  exact (continuous_finsetSum _ (fun k _ =>
    continuous_const.mul ((continuous_apply k).comp continuous_fst))).add
      ((continuous_apply n).comp continuous_snd)

def feasible (w : ℕ → Row) (c : ℕ → ℝ) (q : ℝ) :=
  ∃ f, unitSignal f ∧ ∀ n, |(w n).eval f-c n| ≤ q

lemma membership {w : ℕ → Row} {c : ℕ → ℝ} {q : ℝ} :
    c ∈ project w '' box q ↔ feasible w c q := by
  constructor
  · rintro ⟨⟨f,e⟩,⟨⟨hf,he⟩,hg,hu⟩,rfl⟩
    refine ⟨f,fun k => ⟨hf k,hg k⟩,fun n => ?_⟩
    change |(w n).eval f-((w n).eval f+e n)| ≤ _
    rw [sub_add_cancel_left,abs_neg]
    exact abs_le.mpr ⟨he n,hu n⟩
  · rintro ⟨f,hf,h⟩
    have hd (n) := abs_le.mp ((abs_sub_comm _ _).le.trans (h n))
    refine ⟨(f,fun n => c n-(w n).eval f),⟨⟨fun k => (hf k).1,fun n => (hd n).1⟩,
      fun k => (hf k).2,fun n => (hd n).2⟩,?_⟩
    funext n
    change (w n).eval f + (c n-(w n).eval f) = c n
    ring

theorem certificate {w : ℕ → Row} {c : ℕ → ℝ} {q : ℝ} (h : ¬feasible w c q) :
    ∃ (T : Finset ℕ) (l : ℕ → ℝ), ∀ p ∈ box q,
      ∑ n ∈ T, l n*((w n).eval p.1+p.2 n) < ∑ n ∈ T, l n*c n := by
  have hb : Convex ℝ (box q) := by
    intro p hp r hr a b ha hb he
    have hu (k) : a*p.1 k+b*r.1 k ∈ Icc (0:ℝ) 1 :=
      convex_Icc _ _ ⟨hp.1.1 k,hp.2.1 k⟩ ⟨hr.1.1 k,hr.2.1 k⟩ ha hb he
    have hv (n) : a*p.2 n+b*r.2 n ∈ Icc (-q) q :=
      convex_Icc _ _ ⟨hp.1.2 n,hp.2.2 n⟩ ⟨hr.1.2 n,hr.2.2 n⟩ ha hb he
    exact ⟨⟨fun k => (hu k).1,fun n => (hv n).1⟩,fun k => (hu k).2,fun n => (hv n).2⟩
  have hc : Convex ℝ (project w '' box q) := hb.linear_image _
  have hk : IsCompact (project w '' box q) := isCompact_Icc.image (project_cont _)
  obtain ⟨L,u,hu,hl⟩ := geometric_hahn_banach_closed_point hc hk.isClosed
    (mt membership.mp h)
  obtain ⟨T,l,he⟩ := finite_form L
  refine ⟨T,l,fun p hp => ?_⟩
  have hh := (hu _ (mem_image_of_mem _ hp)).trans hl
  rwa [he,he] at hh

end ThreeBody.SitnikovSize.Twin.Kernel

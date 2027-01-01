import ThreeBody.SitnikovSize.SegmentAbundant

/-!
Sharp error for genuine moving intervals, with the largest of the
two fraction errors and the same cutoff over every fixed compact piece.
The lower bound applies to each single physical motion.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {S : System} {s q d H V L : ℝ} {D : Schedule} {F : Count}
  {Y : ℝ → Set Start} {Z : Set Start} {x : ℝ × ℝ}

def fraction (S : System) (d : ℝ) (x : ℝ × ℝ) (σ H V : ℝ) (p : Request) :=
  volume.real (Ioc p.a p.b ∩ {t | H < σ*(S.state d x t).1 ∧ |(S.state d x t).2| < V}) /
    p.length

def within (S : System) (d : ℝ) (x : ℝ × ℝ) (H V : ℝ) (D : Schedule) (L q : ℝ) :=
  ∀ p ∈ D, L ≤ p.length →
    |fraction S d x 1 H V p-p.target| ≤ q ∧
    |fraction S d x (-1) H V p-(1-p.target)| ≤ q

def realized (S : System) (Z : Set Start) (D : Schedule) (q : ℝ) :=
  ∀ d : ℝ, ∀ H > 0, ∀ V > 0, ∀ ε > 0, ∃ L,
    ∀ p ∈ Z, within S d (S.stateAt d p) H V D L (q+ε)

lemma fraction_bound (S : System) (d : ℝ) (x : ℝ × ℝ) (σ H V : ℝ) (p : Request)
    (hl : 0 < p.length) (r q : ℝ) :
    |fraction S d x σ H V p-r| ≤ q ↔
      |physical S d x σ H V p.b-physical S d x σ H V p.a-p.length*r| ≤ q*p.length := by
  rw [fraction,div_sub' hl.ne',abs_div,abs_of_pos hl,div_le_iff₀ hl,
    physical.interval _ _ _ _ _ _ (show p.a ≤ p.b from sub_nonneg.mp hl.le)]

theorem orbit_bound (hv : valid D) (hq : 0 ≤ q)
    (hw : ∀ ε > 0, ∃ L, within S d x H V D L (q+ε)) : radius D ≤ q := by
  apply hv.lower hq
  intro ε he
  obtain ⟨L,hL⟩ := hw ε he
  exact ⟨L,physical S d x 1 H V,fun p hp hl =>
    (fraction_bound _ _ _ _ _ _ _ (hv _ hp).1 _ _).mp (hL _ hp hl).1⟩

lemma faithfully.realized (h : faithfully S Z D F) (hv : valid D) (hf : achieves D q F) :
    realized S Z D q := by
  intro d H hH V hV ε he
  obtain ⟨ha,hb⟩ := h d H hH V hV
  obtain ⟨L,hL⟩ := ha.attains hf _ he
  obtain ⟨M,hM⟩ := hb _ (half_pos he)
  obtain ⟨N,hN⟩ := hf _ (half_pos he)
  refine ⟨max L (max M N),fun p hp r hr hl => ?_⟩
  let z : Z := ⟨p,hp⟩
  obtain ⟨hl,hm,hn⟩ := (show L ≤ r.length ∧ M ≤ r.length ∧ N ≤ r.length by
    simpa only [max_le_iff] using hl)
  have hpos := (hv _ hr).1
  rw [fraction_bound _ _ _ _ _ _ _ hpos,fraction_bound _ _ _ _ _ _ _ hpos]
  refine ⟨hL z r hr hl,?_⟩
  have hh := abs_le.mp (hM r hr hm z)
  have hh' := abs_le.mp (hN r hr hn)
  simp only [error,Count.other,onPlane,z,Request.amount,Request.length] at hh hh' ⊢
  exact abs_le.mpr ⟨by linarith only [hh.1,hh'.2],by linarith only [hh.2,hh'.1]⟩

def sharp (S : System) (s : ℝ) (Y : ℝ → Set Start) :=
  ∀ D, valid D → proper D →
    radius D ∈ Icc 0 (1/2) ∧
    (∃ C, abundant S Y s C ∧ ∀ j, realized S (C j) D (radius D)) ∧
    ∀ d x H V, ∀ q ≥ 0, (∀ ε > 0, ∃ L, within S d x H V D L (q+ε)) → radius D ≤ q

theorem movable.sharp (hm : movable S s Y) : sharp S s Y := by
  intro D hv hd
  obtain ⟨F,hF⟩ := hd.optimal hv
  obtain ⟨C,hC,h⟩ := hm D hv hd F
  exact ⟨hv.radius_mem,⟨C,hC,fun j => (h j).realized hv hF⟩,
    fun _ _ _ _ _ hq => orbit_bound hv hq⟩

theorem kepler_segments {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ∃ s Y, geometry K.system (Icc (-(π/2)) (π/2)) s Y ∧
      movable K.system s Y ∧ sharp K.system s Y := by
  obtain ⟨s,Y,hg,hm⟩ := kepler_movable K
  exact ⟨s,Y,hg,hm,hm.sharp⟩

end ThreeBody.SitnikovSize.Twin.Segment

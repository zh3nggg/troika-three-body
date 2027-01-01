import ThreeBody.SitnikovSize.SegmentSplice

/-!
Sharp occupation targets on moving intervals of arbitrary lengths.
Properness means that all requests of bounded length take place within
a bounded time interval. No uniform relation between the two bounds
is specified.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {a b : ℕ → ℕ → ℝ} {D : Schedule} {j : ℕ} {x y : ℝ}

def Request.reach (p : Request) := max |p.a| |p.b|

def proper (D : Schedule) :=
  ∀ L : ℝ, ∃ U : ℝ, ∀ p ∈ D, U ≤ p.reach → L ≤ p.length

def achieves (D : Schedule) (q : ℝ) (A : Count) :=
  ∀ ε > 0, ∃ L, approximates D L (q+ε) A

lemma Request.reach_nonneg (p : Request) : 0 ≤ p.reach :=
  le_max_of_le_left (abs_nonneg _)

lemma Request.length_bound (p : Request) : p.length ≤ 2*p.reach := by
  have ha := (neg_le_abs p.a).trans (show |p.a| ≤ p.reach from le_max_left _ _)
  have hb := (le_abs_self p.b).trans (show |p.b| ≤ p.reach from le_max_right _ _)
  unfold Request.length
  linarith

variable (c : Calendar a b) (B : ℕ → Count)

def joined (x : ℝ) := assembled c B (c.stage |x|) x

lemma joined_eq (h : |x| < c.cut (j+1)) : joined c B x = assembled c B j x := by
  have hj : c.stage |x| ≤ j := Nat.le_of_lt_succ (c.increasing.lt_iff_lt.mp
    ((c.stage_spec (abs_nonneg _)).1.trans_lt h))
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hu := (c.stage_spec (abs_nonneg x)).2.trans_le (c.increasing.monotone
      (Nat.succ_le_succ hj))
    rw [assembled,Count.splice_inside _ _ _ hu.le]
    exact ih hu

def glued : Count where
  val t := joined c B t
  zero := (assembled c B _).zero
  increment x y h := by
    have hu := (c.stage_spec (show 0 ≤ max |x| |y| from le_max_of_le_left (abs_nonneg x))).2
    rw [joined_eq c B ((le_max_left _ _).trans_lt hu),
      joined_eq c B ((le_max_right _ _).trans_lt hu)]
    exact (assembled c B _).increment _ _ h

def calibrated (c : Calendar a b) (f : FitsAtInfinity D) :=
  ∀ j : ℕ, ∀ i ≤ j+1, ∀ p ∈ D, c.cut (j+1) ≤ p.reach → f.cutoff i ≤ p.length

lemma proper.calibrate (h : proper D) (f : FitsAtInfinity D) :
    ∃ (a b : ℕ → ℕ → ℝ) (c : Calendar a b), calibrated c f := by
  choose U hU using fun i => h (f.cutoff i)
  let a := fun (_ n : ℕ) => (n:ℝ)
  let b := fun (i n : ℕ) => max (n:ℝ) (max (U 0) (U (i+1)))
  obtain ⟨c⟩ := calendar (a := a) (fun _ => tendsto_natCast_atTop_atTop) b
  refine ⟨a,b,c,fun j i hi p hp hu => hU i p hp ?_⟩
  have hb (m : ℕ) (hm : m ≤ j) : max (U 0) (U (m+1)) ≤ p.reach := by
    have hs := c.inside j m hm (show b m (c.pick j) ∈ Icc (a m (c.pick j)) (b m (c.pick j))
      from ⟨le_max_left _ _,le_rfl⟩)
    exact (le_max_right _ _).trans (hs.2.le.trans hu)
  cases i with
  | zero => exact (le_max_left _ _).trans (hb j le_rfl)
  | succ i => exact (le_max_right _ _).trans (hb i (by omega))

theorem calibrated.achieves {f : FitsAtInfinity D} (h : calibrated c f) (hv : valid D) :
    achieves D (radius D) (glued c f.B) := by
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (4/ε)
  rw [div_lt_iff₀ he] at hn
  refine ⟨2*c.cut (n+1),fun p hp hl => ?_⟩
  have ht := c.stage_spec p.reach_nonneg
  have hj : n+1 ≤ c.stage p.reach := Nat.le_of_lt_succ (c.increasing.lt_iff_lt.mp
    (lt_of_le_of_lt (by linarith only [hl,p.length_bound] : c.cut (n+1) ≤ p.reach) ht.2))
  obtain ⟨j,hj'⟩ := Nat.exists_eq_succ_of_ne_zero (show c.stage p.reach ≠ 0 by omega)
  rw [hj'] at hj ht
  have hu := f.estimate p hp (j+1) (fun i hi => h j i hi p hp ht.1)
  have hlen := (hv _ hp).1
  have hxy : p.a ≤ p.b := sub_nonneg.mp hlen.le
  have hw := assembled_close c f.B j hxy ht.1
  have hn' : (n:ℝ) ≤ j := by exact_mod_cast (show n ≤ j by omega)
  have hδ : 1/((j+1:ℕ)+2:ℝ) ≤ 1/(j+1:ℝ) := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    rw [Nat.cast_succ]; linarith
  have he' : 4/(j+1:ℝ) ≤ ε := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [hn,mul_le_mul_of_nonneg_right hn' he.le,he])
  have ha := mul_le_mul_of_nonneg_right hδ hlen.le
  have hb := mul_le_mul_of_nonneg_right he' hlen.le
  rw [show 4/(j+1:ℝ)*p.length = 1/(j+1:ℝ)*p.length+3*p.length/(j+1:ℝ) by ring] at hb
  change |joined c f.B p.b-joined c f.B p.a-p.amount| ≤ _
  rw [joined_eq c f.B ((show |p.b| ≤ p.reach from le_max_right _ _).trans_lt ht.2),
    joined_eq c f.B ((show |p.a| ≤ p.reach from le_max_left _ _).trans_lt ht.2)]
  rw [show p.b-p.a = p.length from rfl] at hw
  have hw' := abs_le.mp hw
  exact abs_le.mpr ⟨by linarith only [hw'.1,(abs_le.mp hu).1,ha,hb],
    by linarith only [hw'.2,(abs_le.mp hu).2,ha,hb]⟩

theorem proper.optimal (h : proper D) (hv : valid D) :
    ∃ A : Count, achieves D (radius D) A := by
  obtain ⟨f⟩ := hv.fits
  obtain ⟨a,b,c,hc⟩ := h.calibrate f
  exact ⟨_,calibrated.achieves c hc hv⟩

theorem achieves.lower {q : ℝ} {A : Count} (h : achieves D q A)
    (hv : valid D) (hq : 0 ≤ q) : radius D ≤ q :=
  hv.lower hq fun ε he => by
    obtain ⟨L,hL⟩ := h ε he
    exact ⟨L,A,hL⟩

end ThreeBody.SitnikovSize.Twin.Segment

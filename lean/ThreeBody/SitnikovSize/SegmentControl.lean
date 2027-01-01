import ThreeBody.SitnikovSize.SegmentClock

/-!
Pass from complete blocks to all the prescribed intervals, including
ones that cross the observation date. Error thresholds are common to
all members of a family.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {D : Schedule} {R ε : ℝ} {h N k : ℕ} {g : Grid R h N}
  {ι : Type*} {A : ι → Count} {F : Count}

def Count.other (A : Count) : Count where
  val t := t-A t
  zero := by simp [A.zero]
  increment a b h := by
    have hh := A.increment _ _ h
    constructor <;> linarith only [hh.1,hh.2]

def Count.back (A : Count) : Count where
  val t := -A (-t)
  zero := by simp [A.zero]
  increment a b h := by
    have hh := A.increment _ _ (neg_le_neg h)
    constructor <;> linarith only [hh.1,hh.2]

def error (A F : Count) (t : ℝ) := A t-F t

lemma error_bound (A F : Count) {x y : ℝ} (h : x ≤ y) :
    |error A F y-error A F x| ≤ y-x := by
  have ha := A.increment _ _ h
  have hf := F.increment _ _ h
  unfold error
  exact abs_le.mpr ⟨by linarith only [ha.1,hf.2],by linarith only [ha.2,hf.1]⟩

def accurate (g : Grid R h N) (A : ι → Count) (F : Count) :=
  ∀ ε > 0, ∀ᶠ i in atTop, ∀ z,
    |error (A z) F (g.time (i+1))-error (A z) F (g.time i)| ≤ ε*(g.time (i+1)-g.time i)

lemma accurate.telescopes (ha : accurate g A F) (he : 0 < ε) :
    ∃ B, ∀ z, ∀ i j, i ≤ j →
      |error (A z) F (g.time j)-error (A z) F (g.time i)| ≤ B+ε*(g.time j-g.time i) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ha _ he)
  refine ⟨g.time n,fun z i j hij => ?_⟩
  induction j, hij using Nat.le_induction with
  | base => simpa using g.time_nonneg n
  | succ j hij ih =>
    rcases lt_or_ge j n with hu|hu
    · have h₀ := g.time_mono.monotone (Nat.le_succ_of_le hij)
      refine (error_bound _ _ h₀).trans (le_add_of_le_of_nonneg ?_
        (mul_nonneg he.le (sub_nonneg.mpr h₀)))
      exact (sub_le_self _ (g.time_nonneg _)).trans (g.time_mono.monotone (show j+1 ≤ n from hu))
    · apply (abs_sub_le _ (error (A z) F (g.time j)) _).trans
      have hj := hn j (by omega) z
      linarith only [hj,ih]

lemma Grid.bracket (g : Grid R h N) {t : ℝ} (ht : 0 ≤ t) :
    ∃ i, g.time i ≤ t ∧ t < g.time (i+1) := by
  obtain ⟨i,_,hs⟩ := g.diverges.exists_le_lt_succ (g.time_zero.le.trans ht)
  exact ⟨i,hs⟩

lemma accurate.pieces (ha : accurate g A F) (hg : g.adequate D) (he : 0 < ε) :
    ∃ L, ∀ p ∈ D, L ≤ p.length → ∀ z, ∀ x y, 0 ≤ x → x ≤ y → y ≤ p.reach →
    y-x ≤ p.length → |error (A z) F y-error (A z) F x| ≤ ε*p.length := by
  let δ := min (ε/5) 1
  have hd : 0 < δ := lt_min (by positivity) zero_lt_one
  obtain ⟨B,hB⟩ := ha.telescopes hd
  obtain ⟨L,hL⟩ := hg _ hd
  refine ⟨max L (B/δ),fun p hp hl z x y hx hxy hy hw => ?_⟩
  obtain ⟨hl,hb⟩ := max_le_iff.mp hl
  rw [div_le_iff₀' hd] at hb
  obtain ⟨i,hi,hi'⟩ := g.bracket hx
  obtain ⟨j,hj,hj'⟩ := g.bracket (hx.trans hxy)
  have hij := Nat.le_of_lt_succ (g.time_mono.lt_iff_lt.mp (hi.trans_lt (hxy.trans_lt hj')))
  have h₁ := hL p hp hl i (hi.trans (hxy.trans hy))
  have h₂ := hL p hp hl j (hj.trans hy)
  have h₃ : δ*(g.time j-g.time i) ≤ δ*p.length + δ*p.length := by
    have h₄ : g.time j-g.time i ≤ p.length+(x-g.time i) :=
      by linarith only [hj,hw]
    have h₅ : δ*(x-g.time i) ≤ x-g.time i :=
      mul_le_of_le_one_left (sub_nonneg.mpr hi) (min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_left h₄ hd.le,h₅,h₁,hi']
  apply (abs_sub_le _ (error (A z) F (g.time j)) _).trans
  apply (add_le_add le_rfl (abs_sub_le _ (error (A z) F (g.time i)) _)).trans
  rw [abs_sub_comm (error (A z) F (g.time i)) (error (A z) F x)]
  have he' : 5*δ ≤ ε := by linarith only [show δ ≤ ε/5 from min_le_left _ _]
  have hw₀ : 0 ≤ p.length := (sub_nonneg.mpr hxy).trans hw
  linarith only [hB z i j hij,error_bound (A z) F hi,error_bound (A z) F hj,
    hb,h₁,h₂,h₃,hi',hj',mul_le_mul_of_nonneg_right he' hw₀]

def shadows (D : Schedule) (A : ι → Count) (F : Count) :=
  ∀ ε > 0, ∃ L, ∀ p ∈ D, L ≤ p.length → ∀ z,
    |error (A z) F p.b-error (A z) F p.a| ≤ ε*p.length

lemma error_back (A F : Count) (t : ℝ) :
    error A.back F.back (-t) = -error A F t := by
  change -A (- -t)- -F (- -t) = -(A t-F t)
  rw [neg_neg]
  ring

theorem accurate.shadows (hf : accurate g A F) (hb : accurate g (fun z => (A z).back) F.back)
    (hg : g.adequate D) (hv : valid D) : shadows D A F := by
  intro ε he
  obtain ⟨L,hL⟩ := hf.pieces hg (half_pos he)
  obtain ⟨M,hM⟩ := hb.pieces hg (half_pos he)
  refine ⟨max L M,fun p hp hl z => ?_⟩
  have hlen := (hv _ hp).1
  have hab : p.a ≤ p.b := sub_nonneg.mp hlen.le
  have ha : -p.a ≤ p.reach := (neg_le_abs _).trans (le_max_left _ _)
  have hc : p.b ≤ p.reach := (le_abs_self _).trans (le_max_right _ _)
  have hu : ε/2*p.length ≤ ε*p.length :=
    mul_le_mul_of_nonneg_right (by linarith only [he]) hlen.le
  obtain ⟨hl,hm⟩ := max_le_iff.mp hl
  rcases le_total 0 p.a with h|h
  · exact (hL p hp hl z _ _ h hab hc le_rfl).trans hu
  rcases le_total p.b 0 with h'|h'
  · have hb' := hM p hp hm z (-p.b) (-p.a) (by linarith) (neg_le_neg hab) ha
      (by unfold Request.length; linarith)
    rw [error_back,error_back,neg_sub_neg] at hb'
    exact hb'.trans hu
  have h₁ := hL p hp hl z 0 p.b le_rfl h' hc (by unfold Request.length; linarith)
  have h₂ := hM p hp hm z (-0) (-p.a) (by simp) (neg_le_neg h) ha
    (by unfold Request.length; linarith)
  rw [error_back,error_back,neg_sub_neg] at h₂
  exact (abs_sub_le _ (error (A z) F 0) _).trans
    (by linarith only [h₁,h₂])

theorem shadows.attains (hs : shadows D A F) {q : ℝ} (hf : achieves D q F) :
    ∀ ε > 0, ∃ L, ∀ z, approximates D L (q+ε) (A z) := by
  intro ε he
  obtain ⟨L,hL⟩ := hs _ (half_pos he)
  obtain ⟨M,hM⟩ := hf _ (half_pos he)
  refine ⟨max L M,fun z p hp hl => ?_⟩
  obtain ⟨hl,hm⟩ := max_le_iff.mp hl
  have hh := abs_le.mp (hL p hp hl z)
  have hh' := abs_le.mp (hM p hp hm)
  unfold error at hh
  exact abs_le.mpr ⟨by linarith only [hh.1,hh'.1],by linarith only [hh.2,hh'.2]⟩

end ThreeBody.SitnikovSize.Twin.Segment

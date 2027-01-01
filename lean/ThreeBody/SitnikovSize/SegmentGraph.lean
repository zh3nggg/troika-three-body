import ThreeBody.SitnikovSize.HistoryRule

/-!
Difference constraints for actual observation intervals on the real axis.
A route records two quantities, its base cost and the total length of
the requested intervals traversed in either direction.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

structure Request where
  a : ℝ
  b : ℝ
  target : ℝ

def Request.length (p : Request) := p.b-p.a
def Request.amount (p : Request) := p.length*p.target

abbrev Schedule := Set Request

def valid (D : Schedule) := ∀ p ∈ D, 0 < p.length ∧ p.target ∈ Icc (0:ℝ) 1

structure Count where
  val : ℝ → ℝ
  zero : val 0 = 0
  increment : ∀ x y, x ≤ y → val y-val x ∈ Icc 0 (y-x)

instance : CoeFun Count (fun _ => ℝ → ℝ) := ⟨Count.val⟩

def approximates (D : Schedule) (L q : ℝ) (A : Count) :=
  ∀ p ∈ D, L ≤ p.length → |A p.b - A p.a - p.amount| ≤ q*p.length

inductive Route (D : Schedule) (L x : ℝ) : ℝ → ℝ → ℝ → Prop where
  | start : Route D L x x 0 0
  | free {y c w} (r : Route D L x y c w) (z : ℝ) :
      Route D L x z (c+max 0 (z-y)) w
  | right {p : Request} {c w} (r : Route D L x p.a c w) (hp : p ∈ D) (hl : L ≤ p.length) :
      Route D L x p.b (c+p.amount) (w+p.length)
  | left {p : Request} {c w} (r : Route D L x p.b c w) (hp : p ∈ D) (hl : L ≤ p.length) :
      Route D L x p.a (c-p.amount) (w+p.length)

def consistent (D : Schedule) (L q : ℝ) :=
  ∀ x c w, Route D L x x c w → 0 ≤ c+q*w

variable {D : Schedule} {L q x y c w : ℝ} {A : Count}

lemma Count.direct (A : Count) (x y : ℝ) : A y-A x ≤ max 0 (y-x) := by
  rcases le_total x y with h|h
  · exact (A.increment _ _ h).2.trans (le_max_right _ _)
  · exact (sub_nonpos.mpr (sub_nonneg.mp (A.increment _ _ h).1)).trans (le_max_left _ _)

lemma Route.nonneg (r : Route D L x y c w) (hv : valid D) : 0 ≤ w := by
  induction r with
  | start => rfl
  | free _ _ ih => exact ih
  | right _ hp _ ih => exact add_nonneg ih (hv _ hp).1.le
  | left _ hp _ ih => exact add_nonneg ih (hv _ hp).1.le

lemma Route.bound (r : Route D L x y c w) (h : approximates D L q A) :
    A y-A x ≤ c+q*w := by
  induction r with
  | start => simp
  | @free y c w r z ih => linarith only [ih,A.direct y z]
  | right _ hp hl ih => linarith only [ih,(abs_le.mp (h _ hp hl)).2]
  | left _ hp hl ih => linarith only [ih,(abs_le.mp (h _ hp hl)).1]

lemma approximates.consistent (h : approximates D L q A) : consistent D L q := by
  intro t c w r
  simpa only [sub_self] using r.bound h

def arrivals (D : Schedule) (L q y : ℝ) :=
  {z | ∃ c w, Route D L 0 y c w ∧ z = c+q*w}

def potential (D : Schedule) (L q y : ℝ) := sInf (arrivals D L q y)

lemma reached (D : Schedule) (L q y : ℝ) : (arrivals D L q y).Nonempty :=
  ⟨_,_,_,Route.free Route.start y,rfl⟩

lemma consistent.bdd (h : consistent D L q) (y : ℝ) :
    ∀ z ∈ arrivals D L q y, -max 0 (0-y) ≤ z := by
  rintro z ⟨c,w,r,rfl⟩
  linarith only [h _ _ _ (r.free 0)]

lemma consistent.potential_le (h : consistent D L q) (r : Route D L 0 y c w) :
    potential D L q y ≤ c+q*w :=
  csInf_le ⟨_,fun _ hz => h.bdd _ _ hz⟩ ⟨c,w,r,rfl⟩

lemma consistent.potential_zero (h : consistent D L q) : potential D L q 0 = 0 := by
  apply le_antisymm
  · simpa using h.potential_le Route.start
  · apply le_csInf (reached _ _ _ _)
    rintro z ⟨c,w,r,rfl⟩
    exact h _ _ _ r

lemma consistent.step (h : consistent D L q) (x y : ℝ) :
    potential D L q y - potential D L q x ≤ max 0 (y-x) := by
  rw [sub_le_comm]
  apply le_csInf (reached _ _ _ _)
  rintro z ⟨c,w,r,rfl⟩
  linarith only [h.potential_le (r.free y)]

def consistent.count (h : consistent D L q) : Count where
  val := potential D L q
  zero := h.potential_zero
  increment := by
    intro x y hxy
    have hu := h.step x y
    have hl := h.step y x
    rw [max_eq_left (sub_nonpos.mpr hxy)] at hl
    rw [max_eq_right (sub_nonneg.mpr hxy)] at hu
    exact ⟨by linarith only [hl],hu⟩

lemma consistent.fit (h : consistent D L q) : approximates D L q h.count := by
  intro p hp hl
  change |potential D L q p.b - potential D L q p.a - p.amount| ≤ q*p.length
  have right : potential D L q p.b-(p.amount+q*p.length) ≤ potential D L q p.a := by
    apply le_csInf (reached _ _ _ _)
    rintro z ⟨c,w,r,rfl⟩
    linarith only [h.potential_le (r.right hp hl)]
  have left : potential D L q p.a-(-p.amount+q*p.length) ≤ potential D L q p.b := by
    apply le_csInf (reached _ _ _ _)
    rintro z ⟨c,w,r,rfl⟩
    linarith only [h.potential_le (r.left hp hl)]
  exact abs_le.mpr ⟨by linarith only [left],by linarith only [right]⟩

theorem cycles_iff :
    consistent D L q ↔ ∃ A : Count, approximates D L q A :=
  ⟨fun h => ⟨h.count,h.fit⟩,by rintro ⟨A,h⟩; exact h.consistent⟩

end ThreeBody.SitnikovSize.Twin.Segment

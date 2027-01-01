import ThreeBody.SitnikovSize.SegmentCycles

/-!
Average the successive fits. Adjacent averages have close increments
on *every* interval, even when both endpoint times are very large.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {D : Schedule} {L q x y : ℝ} {A : Count}

def Count.blend (A B : Count) (j : ℕ) : Count where
  val t := (((j:ℝ)+1)*A t+B t)/(j+2:ℝ)
  zero := by simp [A.zero,B.zero]
  increment a b h := by
    have hu := A.increment _ _ h
    have hv := B.increment _ _ h
    have h₀ : (0:ℝ) ≤ j+1 := by positivity
    have h₁ : (0:ℝ) < j+2 := by positivity
    rw [← sub_div]
    exact ⟨div_nonneg (by linarith only [mul_nonneg h₀ hu.1,hv.1]) h₁.le,
      (div_le_iff₀ h₁).mpr (by linarith only [mul_le_mul_of_nonneg_left hu.2 h₀,hv.2])⟩

def mean (B : ℕ → Count) : ℕ → Count
  | 0 => B 0
  | j+1 => (mean B j).blend (B (j+1)) j

lemma mean_step (B : ℕ → Count) (j : ℕ) (h : x ≤ y) :
    |(mean B j y-mean B j x)-(mean B (j+1) y-mean B (j+1) x)| ≤ (y-x)/(j+2:ℝ) := by
  let A := mean B j
  let C := B (j+1)
  have he : |(mean B j y-mean B j x)-(mean B (j+1) y-mean B (j+1) x)| =
      |(A y-A x)-(C y-C x)|/(j+2:ℝ) := by
    have ht : (0:ℝ) < j+2 := by positivity
    change |(A y-A x)-((((j:ℝ)+1)*A y+C y)/(j+2)-(((j:ℝ)+1)*A x+C x)/(j+2))| = _
    rw [show (A y-A x)-((((j:ℝ)+1)*A y+C y)/(j+2)-(((j:ℝ)+1)*A x+C x)/(j+2)) =
      ((A y-A x)-(C y-C x))/(j+2) by field_simp; ring,abs_div,abs_of_pos ht]
  rw [he]
  have ha := A.increment _ _ h
  have hc := C.increment _ _ h
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [ha.1,hc.2],
    by linarith only [ha.2,hc.1]⟩) (by positivity)

def margin (j : ℕ) := 1/((j+1:ℝ)*(j+2:ℝ))

lemma margin_pos (j : ℕ) : 0 < margin j := by unfold margin; positivity

lemma margin_step (j : ℕ) : ((j:ℝ)+1)*(1/(j+2:ℝ)) + margin (j+1) =
    ((j:ℝ)+2)*(1/(j+1+2:ℝ)) := by
  unfold margin
  rw [Nat.cast_succ]
  field_simp
  ring

lemma blend_bound (A B : Count) (j : ℕ) (p : Request)
    (hu : |A p.b - A p.a - p.amount| ≤ (q+1/(j+2:ℝ))*p.length)
    (hv : |B p.b - B p.a - p.amount| ≤ (q+margin (j+1))*p.length) :
    |(A.blend B j) p.b - (A.blend B j) p.a - p.amount| ≤ (q+1/(j+1+2:ℝ))*p.length := by
  have he := congrArg (· * p.length) (margin_step j)
  have h₀ : (0:ℝ) ≤ j+1 := by positivity
  have h₁ : (0:ℝ) < j+2 := by positivity
  change |(((j:ℝ)+1)*A p.b+B p.b)/(j+2)-(((j:ℝ)+1)*A p.a+B p.a)/(j+2)-p.amount| ≤ _
  rw [← sub_div,div_sub' h₁.ne',abs_div,abs_of_pos h₁,div_le_iff₀ h₁]
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left hu₁ h₀,hv₁,he],
    by linarith only [mul_le_mul_of_nonneg_left hu₂ h₀,hv₂,he]⟩

structure FitsAtInfinity (D : Schedule) where
  B : ℕ → Count
  cutoff : ℕ → ℝ
  fit : ∀ i, approximates D (cutoff i) (radius D+margin i) (B i)

lemma valid.fits (hv : valid D) : Nonempty (FitsAtInfinity D) := by
  choose L B hf using fun i => hv.close (margin_pos i)
  exact ⟨B,L,hf⟩

lemma FitsAtInfinity.estimate (f : FitsAtInfinity D) (p : Request) (hp : p ∈ D)
    (j : ℕ) (h : ∀ i ≤ j, f.cutoff i ≤ p.length) :
    |mean f.B j p.b-mean f.B j p.a-p.amount| ≤ (radius D+1/(j+2:ℝ))*p.length := by
  induction j with
  | zero => simpa [mean,margin] using f.fit 0 p hp (h _ le_rfl)
  | succ j ih =>
    rw [Nat.cast_succ]
    exact blend_bound _ _ j p (ih fun i hi => h i (Nat.le_succ_of_le hi)) (f.fit _ p hp (h _ le_rfl))

end ThreeBody.SitnikovSize.Twin.Segment

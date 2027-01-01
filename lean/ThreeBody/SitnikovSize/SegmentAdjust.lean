import ThreeBody.SitnikovSize.SegmentPressure

/-!
Clock correction at the last flight of each block. Subtract the largest
even number not exceeding the accumulated excess in units of R.
The excess left at a checkpoint is zero or one. Parity retains the
binary choice and every adjusted digit is no larger than the original.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {R : ℝ} {h N k i : ℕ} {u v r : ℕ → ℕ}

def stamp (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => stamp u i+u i+1

namespace Grid
variable (g : Grid R h N)

def reduce (i t d : ℕ) :=
  let k := g.blockOf i
  if i = g.pair k+1 then d - 2*((t+d+1-g.years (k+1))/2) else d

def elapsed (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => elapsed u i + g.reduce i (elapsed u i) (u i)+1

def adjust (u : ℕ → ℕ) (i : ℕ) := g.reduce i (g.elapsed u i) (u i)

lemma stamp_adjust (u : ℕ → ℕ) (i : ℕ) : stamp (g.adjust u) i = g.elapsed u i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [stamp,ih]; rfl

lemma adjust_le (u : ℕ → ℕ) (i : ℕ) : g.adjust u i ≤ u i := by
  simp only [adjust,reduce]
  split <;> omega

lemma adjust_fixed (u : ℕ → ℕ) (lo : g.beginAt k ≤ i) (hi : i ≤ g.pair k) :
    g.adjust u i = u i := by
  simp only [adjust,reduce,g.block_eq lo (by rw [g.beginAt_succ]; omega),
    ite_eq_right (by omega : ¬ i = g.pair k+1)]

lemma adjust_last (u : ℕ → ℕ) (k : ℕ) :
    g.adjust u (g.pair k+1) = u (g.pair k+1) -
      2*((stamp (g.adjust u) (g.pair k+1)+u (g.pair k+1)+1-g.years (k+1))/2) := by
  have := g.beginAt_le k
  rw [g.stamp_adjust,adjust,reduce]
  simp only [g.block_eq (k := k) (i := g.pair k+1) (by omega) (by rw [g.beginAt_succ]; omega),ite_true]

lemma ordinary_stamp (hn : g.nominal r u) (k : ℕ) :
    stamp (g.adjust u) (g.pair k) ∈ Icc (stamp (g.adjust u) (g.beginAt k))
      (stamp (g.adjust u) (g.beginAt k)+ordinary h (g.level k)*N) := by
  have aux (n : ℕ) (h₀ : n ≤ ordinary h (g.level k)) :
      stamp (g.adjust u) (g.beginAt k+n) ∈ Icc (stamp (g.adjust u) (g.beginAt k))
        (stamp (g.adjust u) (g.beginAt k)+n*N) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ := ih (by omega)
      have h₂ : g.beginAt k+n < g.pair k := by unfold pair; omega
      have h₃ := hn (g.beginAt k+n)
      rw [g.plain_digits (Nat.le_add_right _ _) h₂] at h₃
      change u (g.beginAt k+n) < N at h₃
      rw [← Nat.add_assoc,stamp,Nat.succ_mul,g.adjust_fixed _ (Nat.le_add_right _ _) h₂.le]
      obtain ⟨hl,hu⟩ := h₁
      constructor <;> omega
  exact aux _ le_rfl

def atMark (u : ℕ → ℕ) (k : ℕ) :=
  stamp (g.adjust u) (g.beginAt k) ∈ Icc (g.years k) (g.years k+1)

lemma adjust_step (hr : g.legal r) (hn : g.nominal r u) (k : ℕ) (hm : g.atMark u k) :
    g.atMark u (k+1) ∧ g.level k^2-r k ≤ g.adjust u (g.pair k+1) ∧
      ∃ d, g.adjust u (g.pair k+1) + 2*d = u (g.pair k+1) := by
  obtain ⟨hta,htb⟩ := hm
  obtain ⟨hoa,hob⟩ := g.ordinary_stamp hn k
  have h₁ := hn (g.pair k)
  have h₂ := hn (g.pair k+1)
  rw [g.first_digits] at h₁
  rw [g.second_digits] at h₂
  obtain ⟨ha,hb⟩ := h₁
  obtain ⟨hc,hd⟩ := h₂
  have he := hr k
  have hf := g.plain_cost k
  have hi : stamp (g.adjust u) (g.pair k+1) =
      stamp (g.adjust u) (g.pair k)+u (g.pair k)+1 := by
    rw [stamp,g.adjust_fixed _ (g.beginAt_le k) le_rfl]
  let d := (stamp (g.adjust u) (g.pair k+1)+u (g.pair k+1)+1-g.years (k+1))/2
  have ht : g.years (k+1) = g.years k+(g.level k^2+allowance N (g.level k)) := rfl
  have hk : 2*d ≤ allowance N (g.level k) := by unfold d; omega
  have hj : g.adjust u (g.pair k+1) = u (g.pair k+1)-2*d := g.adjust_last u k
  refine ⟨?_,by omega,d,by omega⟩
  unfold atMark
  rw [g.beginAt_succ,stamp]
  unfold d at *
  constructor <;> omega

lemma adjusted_marks (hr : g.legal r) (hn : g.nominal r u) (k : ℕ) :
    g.atMark u k := by
  induction k with
  | zero => exact ⟨le_rfl,Nat.zero_le _⟩
  | succ k ih => exact (g.adjust_step hr hn k ih).1

lemma adjusted_pulses (hr : g.legal r) (hn : g.nominal r u) (k : ℕ) :
    r k ≤ g.adjust u (g.pair k) ∧ g.level k^2-r k ≤ g.adjust u (g.pair k+1) := by
  have ha := hn (g.pair k)
  rw [g.first_digits] at ha
  exact ⟨ha.1.trans_eq (g.adjust_fixed _ (g.beginAt_le k) le_rfl).symm,
    (g.adjust_step hr hn k (g.adjusted_marks hr hn k)).2.1⟩

theorem adjusts_injectively (hr : g.legal r) (hu : g.nominal r u) (hv : g.nominal r v)
    (i : ℕ) (he : g.adjust u i = g.adjust v i) : u i = v i := by
  obtain ⟨k,lo,hi⟩ := g.address i
  rw [g.beginAt_succ] at hi
  by_cases h : i ≤ g.pair k
  · rwa [g.adjust_fixed _ lo h,g.adjust_fixed _ lo h] at he
  rw [show i = g.pair k+1 by omega] at he ⊢
  obtain ⟨a,ha⟩ := (g.adjust_step hr hu k (g.adjusted_marks hr hu k)).2.2
  obtain ⟨b,hb⟩ := (g.adjust_step hr hv k (g.adjusted_marks hr hv k)).2.2
  have hx := hu (g.pair k+1)
  have hy := hv (g.pair k+1)
  rw [g.second_digits] at hx hy
  obtain ⟨hl,hr⟩ := hx
  obtain ⟨hl',hr'⟩ := hy
  omega

end Grid
end ThreeBody.SitnikovSize.Twin.Segment

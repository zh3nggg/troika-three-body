import ThreeBody.SitnikovSize.SegmentFamily
import ThreeBody.SitnikovSize.SegmentTargets

/-!
Occupation in the two opposite sectors during one complete physical
block of the grid. A fixed observation translation, prefix and pair of
cutoffs only contribute to the constant loss.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {S : System} {R W H V U : ℝ} {h N j k i : ℕ} {u : ℕ → ℕ} {p : Start}
  {F : Count} {ι : Type*}

namespace Grid
variable (g : Grid R h N)

lemma full_flight (ht : g.onTime S W u j (g.target F) p) (hV : 0 < V)
    (k i : ℕ) (hl : 2*j+g.beginAt k ≤ i) (hu : i+1 ≤ 2*j+g.beginAt (k+1))
    {σ : ℝ} (hs : (-1:ℝ)^i = σ) (H : ℝ) :
    returnTime S.Z (S.land^[i] p)-2*discard S H V-2*tolerance R W u j ≤
      occupation (sector S p σ H V) (g.time (k+1))-occupation (sector S p σ H V) (g.time k) := by
  let E := sector S p σ H V
  have hr := fun i => (ht.1 i).1
  have ha := (occ_shrink E (g.time k) (arrival S p (2*j+g.beginAt k)))
  rw [abs_sub_comm] at ha
  have hb := occ_shrink E (arrival S p (2*j+g.beginAt (k+1))) (g.time (k+1))
  have hc := occupied_flight hV hr i hs H
  have h₁ := occ_mono E (arrival_mono hr hl)
  have h₂ := occ_mono E (arrival_mono hr hu)
  change occupation E _ + _ ≤ occupation E _ at hc
  change _ ≤ occupation E _-occupation E _
  linarith only [ha,hb,hc,h₁,h₂,(ht.2 k).1,(ht.2 (k+1)).1]

def loss (S : System) (R W H V U : ℝ) (u : ℕ → ℕ) (j : ℕ) :=
  W+2*discard S H V+2*tolerance R W u j+4*U

lemma read_block (ht : g.onTime S W u j (g.target F) p) (hV : 0 < V) (H : ℝ)
    (A B : Count) {a : ℝ} (ha : |a| ≤ U)
    (hA : ∀ t ≥ 0, |A t-occupation (sector S p 1 H V) t| ≤ 2*|a|)
    (hB : ∀ t ≥ 0, |B t-occupation (sector S p (-1) H V) t| ≤ 2*|a|) (k : ℕ) :
    F (g.time (k+1))-F (g.time k)-(g.waste k+loss S R W H V U u j) ≤
      A (g.time (k+1))-A (g.time k) ∧
    F.other (g.time (k+1))-F.other (g.time k)-(g.waste k+loss S R W H V U u j) ≤
      B (g.time (k+1))-B (g.time k) := by
  obtain ⟨hp,hn⟩ := g.target_fit F k
  have he : (-1:ℝ)^(2*j+g.pair k) = 1 :=
    ((even_two_mul j).add (g.pair_even k)).neg_one_pow
  have ho : (-1:ℝ)^(2*j+g.pair k+1) = -1 := by rw [pow_succ,he,one_mul]
  have hl := g.beginAt_le k
  have h := g.beginAt_succ k
  unfold loss
  constructor
  · have hh := g.full_flight ht hV k _ (by omega : 2*j+g.beginAt k ≤ 2*j+g.pair k)
      (by omega) he H
    linarith only [hp,hh,(ht.2 k).2.1,ha,(abs_le.mp (hA _ (g.time_nonneg k))).2,
      (abs_le.mp (hA _ (g.time_nonneg (k+1)))).1]
  · have hh := g.full_flight ht hV k _ (by omega : 2*j+g.beginAt k ≤ 2*j+g.pair k+1)
      (by omega) ho H
    linarith only [hn,hh,(ht.2 k).2.2,ha,(abs_le.mp (hB _ (g.time_nonneg k))).2,
      (abs_le.mp (hB _ (g.time_nonneg (k+1)))).1]

theorem read_tail {P : ι → Start} {a : ι → ℝ} {A B : ι → Count}
    (ht : ∀ z, g.onTime S W u j (g.target F) (P z)) (hV : 0 < V) (H : ℝ)
    (ha : ∀ z, |a z| ≤ U)
    (hA : ∀ z, ∀ t ≥ 0, |A z t-occupation (sector S (P z) 1 H V) t| ≤ 2*|a z|)
    (hB : ∀ z, ∀ t ≥ 0, |B z t-occupation (sector S (P z) (-1) H V) t| ≤ 2*|a z|)
    (hs : ∀ z, ∀ x y, x ≤ y → (A z y-A z x)+(B z y-B z x) ≤ y-x) :
    accurate g A F ∧ accurate g B F.other := by
  have h (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop, ∀ z,
      |error (A z) F (g.time (i+1))-error (A z) F (g.time i)| ≤ ε*(g.time (i+1)-g.time i) ∧
      |error (B z) F.other (g.time (i+1))-error (B z) F.other (g.time i)| ≤
        ε*(g.time (i+1)-g.time i) := by
    filter_upwards [g.small_loss (loss S R W H V U u j) he] with k hk
    intro z
    have hh := g.read_block (ht z) hV H (A z) (B z) (ha z) (hA z) (hB z) k
    have hu := hs z _ _ (g.time_mono.monotone (Nat.le_succ k))
    simp only [error,Count.other] at hh ⊢
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith only [hk,hh.1,hh.2,hu]
  exact ⟨fun ε he => (h ε he).mono fun _ hh z => (hh z).1,
    fun ε he => (h ε he).mono fun _ hh z => (hh z).2⟩

end Grid
end ThreeBody.SitnikovSize.Twin.Segment

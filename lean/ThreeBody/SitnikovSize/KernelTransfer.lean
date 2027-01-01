import ThreeBody.SitnikovSize.KernelBinary
import ThreeBody.SitnikovSize.KernelScales
import ThreeBody.SitnikovSize.KernelSmooth

/-!
From true moving intervals to arbitrary finitely supported probability
weights. The estimates are uniform on each compact piece.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

variable {S : System} {s : ℝ} {Y : ℝ → Set Start} {w : ℕ → Row}
  {F : Count} {ι : Type*} {A : ι → Count} {f g : ℤ → ℝ} {ε : ℝ}

lemma shifted_error (u : Row) (hf : unitSignal f) (hg : unitSignal g) (i : ℤ) :
    |reads u g f i| ≤ |u.eval g-u.eval f| + 2*(|(i:ℝ)| * u.tv) := by
  have ha := u.shift hf i
  have hb := u.shift hg i
  unfold reads
  have h := abs_le.mp (le_refl |u.eval g-u.eval f|)
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,h.1,h.2]

lemma transfer (c : Scales w) (h : shadows c.schedule A F) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, |(w n).eval (cell (A z))-(w n).eval (cell F)| ≤ ε := by
  obtain ⟨L,hL⟩ := h _ (half_pos he)
  filter_upwards [c.large.eventually (eventually_ge_atTop L),
    c.small (ε/4) (by positivity)] with n hn hs
  intro z
  have hi (k : ℤ) (hk : k ∈ (w n).J) :
      |error (A z) F ((k:ℝ)+c.m n)-error (A z) F k| ≤ ε/2*c.m n := by
    have hh := hL (window k (c.m n)) ⟨n,k,hk,rfl⟩ (by rw [window_length]; exact hn) z
    rwa [window_length] at hh
  exact ((w n).compare (A z) F (c.pos n) hi).trans (by linarith only [hs])

lemma translated (hw : reiter w) (c : Scales w) (h : shadows c.schedule A F)
    (i : ℤ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, |reads (w n) (cell (A z)) (cell F) i| ≤ ε := by
  have hp : 0 < 4*(|(i:ℝ)|+1) := by positivity
  filter_upwards [transfer c h (half_pos he),hw (ε/(4*(|(i:ℝ)|+1))) (by positivity)]
    with n hn hs
  intro z
  refine (shifted_error (w n) (cell_unit F) (cell_unit (A z)) i).trans ?_
  rw [le_div_iff₀' hp] at hs
  linarith only [hs,hn z,(w n).tv_nonneg]

def tracks (S : System) (Z : Set Start) (w : ℕ → Row) (f : ℤ → ℝ) :=
  ∀ d : ℝ, ∀ H > 0, ∀ V > 0, ∀ i : ℤ, ∀ ε > 0,
    ∀ᶠ n in atTop, ∀ p ∈ Z, matchesAt S d (S.stateAt d p) H V (w n) f i ε

def universal (S : System) (s : ℝ) (Y : ℝ → Set Start) (w : ℕ → Row) :=
  ∀ f, unitSignal f → ∃ C, abundant S Y s C ∧ ∀ j, tracks S (C j) w f

theorem sufficient (hm : movable S s Y) (hw : reiter w) : universal S s Y w := by
  intro f hf
  obtain ⟨c⟩ := hw.scales
  obtain ⟨F,rfl⟩ := cells_exist hf
  obtain ⟨C,hC,h⟩ := hm _ c.valid c.proper F
  refine ⟨C,hC,fun j d H hH V hV i ε he => ?_⟩
  obtain ⟨ha,hb⟩ := h j d H hH V hV
  filter_upwards [translated hw c ha i he,translated hw c hb i he] with n hn hn'
  rw [cell_other] at hn'
  exact fun p hp => ⟨hn ⟨p,hp⟩,hn' ⟨p,hp⟩⟩

end ThreeBody.SitnikovSize.Twin.Kernel

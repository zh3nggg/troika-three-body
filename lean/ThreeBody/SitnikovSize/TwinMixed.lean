import ThreeBody.SitnikovSize.TwinLimit

/-!
The mixed loci keep one full dimension exponent. The count of crossings
in the finite direction and the limiting proportion in the other direction
are independent, inside a single prescribed patch.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W : ℝ} {p q : Start} {m n : ℕ} {U : Set Start}

variable {s α β : ℝ} {w : Seq} {k : ℕ}

def future (S : System) (α : ℝ) (n : ℕ) : Set Start :=
  {p | p ∈ directed S α ∩ S.oscillatory ∧ rev p ∈ parabolicAt S n}

def past (S : System) (m : ℕ) (β : ℝ) : Set Start :=
  {p | p ∈ parabolicAt S m ∧ rev p ∈ directed S (1-β) ∩ S.oscillatory}

lemma extensions.future (h : extensions S R W U w k) (win : Window S R W) (hs : 0 < s)
    (hα : α ∈ Icc (0:ℝ) 1) (F : Plan (fun i => factor win.A i ^ s) α)
    (hn : k ≤ n) : ENNReal.ofReal s ≤ dimH (U ∩ future S α n) := by
  let a := fun i => (w i).1
  let b := fun i => (w i).2
  let u (x : UnitI) := join a (2*k) (prepend (F.F.code x))
  have he (x : UnitI) : same (fun i => (u x i,b i)) w k := by
    intro i hi
    simp only [u,join,ite_eq_left (by omega : i < 2*k),a,b]
  choose f hf ht hp using fun x => h (u x) b (he x) _ _ (late_none k) (late_some hn)
  obtain ⟨A,hA,h₁⟩ := decode_join win hs F a (2*k)
  refine dimension_interval hs hA f (fun x => ?_) (fun x y => ?_)
  · exact ⟨hf x,coded win (m := k) (u := a) (F := F) (x := x) hα (ht x),(hp x).2⟩
  · have hh := h₁ x y _ _ (ht x) (ht y)
    exact hh.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hA.le)

lemma extensions.past (h : extensions S R W U w k) (win : Window S R W) (hs : 0 < s)
    (hβ : β ∈ Icc (0:ℝ) 1) (G : Plan (fun i => factor win.A i ^ s) (1-β))
    (hm : k ≤ m) : ENNReal.ofReal s ≤ dimH (U ∩ past S m β) := by
  let a := fun i => (w i).1
  let b := fun i => (w i).2
  let u (x : UnitI) := join b (2*k) (prepend (G.F.code x))
  have he (x : UnitI) : same (fun i => (a i,u x i)) w k := by
    intro i hi
    simp only [u,join,ite_eq_left (by omega : i < 2*k),a,b]
  choose f hf hp ht using fun x => h a (u x) (he x) _ _ (late_some hm) (late_none k)
  obtain ⟨A,hA,h₁⟩ := decode_join win hs G b (2*k)
  have hb : 1-β ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hβ.2,sub_le_self _ hβ.1⟩
  refine dimension_interval hs hA f (fun x => ?_) (fun x y => ?_)
  · exact ⟨hf x,(hp x).2,coded win (m := k) (u := b) (F := G) (x := x) hb (ht x)⟩
  · have hh := h₁ x y _ _ (ht x) (ht y)
    rw [truncated_rev] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hA.le)

lemma extensions.carries (h : extensions S R W U w k) :
    ∃ t, carries S R W U t 0 := by
  refine ⟨w,w,k,Nat.zero_le k,fun _ _ => rfl,fun v hv => ?_⟩
  exact h (fun i => (v i).1) (fun i => (v i).2) hv _ _ (late_none k) (late_none k)

def spectrum (S : System) (U : Set Start) (s : ℝ) (k : ℕ) :=
  stops S U k ∧
  (∀ α ∈ Icc (0:ℝ) 1, ∀ n ≥ k, ENNReal.ofReal s ≤ dimH (U ∩ future S α n)) ∧
  (∀ m ≥ k, ∀ β ∈ Icc (0:ℝ) 1, ENNReal.ofReal s ≤ dimH (U ∩ past S m β)) ∧
  ∀ α ∈ Icc (0:ℝ) 1, ∀ β ∈ Icc (0:ℝ) 1,
    ENNReal.ofReal (2*s) ≤ dimH (U ∩ paired S α β)

theorem Carrier.bounds (c : Carrier S) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, spectrum S c.Y s 0 ∧
      ∀ p ∈ c.Y, ∀ U ∈ 𝓝 p, ∃ k, spectrum S (c.Y ∩ U) s k := by
  obtain ⟨s,hs,hplans⟩ := plans c.win.A_ge
  have hs₀ : 0 < s := by linarith only [hs.1]
  have key {U : Set Start} {w : Seq} {k : ℕ}
      (h : extensions S c.R c.W U w k) : spectrum S U s k := by
    refine ⟨h.stops,fun α hα _ hn => ?_,fun _ hm β hβ => ?_,fun α hα β hβ => ?_⟩
    · obtain ⟨F⟩ := hplans α hα
      exact h.future c.win hs₀ hα F hn
    · obtain ⟨G⟩ := hplans (1-β) ⟨sub_nonneg.mpr hβ.2,sub_le_self _ hβ.1⟩
      exact h.past c.win hs₀ hβ G hm
    · obtain ⟨F⟩ := hplans α hα
      obtain ⟨G⟩ := hplans (1-β) ⟨sub_nonneg.mpr hβ.2,sub_le_self _ hβ.1⟩
      rw [two_mul]
      exact patch_dimension c.win hs₀ hα hβ F G h.carries
  refine ⟨s,hs,key c.global,fun p hp U hu => ?_⟩
  obtain ⟨_,k,h⟩ := c.local hp hu
  exact ⟨k,key h⟩

end ThreeBody.SitnikovSize.Twin

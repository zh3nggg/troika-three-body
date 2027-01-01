import ThreeBody.SitnikovSize.DelayBase

/-!
Prescribing one initial pair suffices for arbitrary delay. Either first
flight may itself be replaced by an immediate parabolic escape. A stop at
count zero is allowed even though the formal words share their first digit.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T L s t α β : ℝ} {p q : Start} {m n k : ℕ}
  {Y U V : Set Start}

variable {w : Seq}

def slowPair (S : System) (R W : ℝ) (U : Set Start) (w : Seq) :=
  ∀ (u v : ℕ → ℕ), same (fun i => (u i,v i)) w 1 →
    ∀ a b, ∃ p ∈ U, outcome S R W p u a ∧ outcome S R W (rev p) v b

lemma outcome.delayed {u : ℕ → ℕ} {a : Option ℕ} (h : outcome S R W p u a)
    (ht : T + W < R * ((u 0:ℝ) + 1)) : p ∈ delayed S T := by
  intro hr
  have hf : Fits S R W p (u 0) := by
    cases a with
    | none => exact h 0
    | some m =>
      cases m with
      | zero => exact ((mem_parabolicAt_zero.mp h.2).1 hr).elim
      | succ m => exact h.1 0 (Nat.zero_lt_succ _)
  linarith only [ht,(abs_le.mp hf.2).1]

lemma Carrier.slow (c : Carrier S) (T : ℝ) :
    ∃ w, slowPair S c.R c.W (trim S c.Y T) w := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((T+c.W)/c.R)
  rw [div_lt_iff₀ c.win.R_pos] at hj
  have ht : T+c.W < c.R*((j:ℝ)+1) := by linarith only [hj,c.win.R_pos]
  refine ⟨fun _ => (j,j),fun u v huv a b => ?_⟩
  have hu : u 0 = j := congrArg Prod.fst (huv 0 zero_lt_one)
  have hv : v 0 = j := congrArg Prod.snd (huv 0 zero_lt_one)
  obtain ⟨p,hp,h₁,h₂⟩ := c.global u v (fun i hi => (Nat.not_lt_zero i hi).elim) a b (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _)
  exact ⟨p,subset_closure ⟨hp,h₁.delayed (by rwa [hu]),h₂.delayed (by rwa [hv])⟩,h₁,h₂⟩

lemma slowPair.stops (h : slowPair S R W U w) : stops S U 0 := by
  intro m _ n _
  obtain ⟨p,hp,h₁,h₂⟩ := h (fun i => (w i).1) (fun i => (w i).2) (fun _ _ => rfl)
    (some m) (some n)
  exact ⟨p,hp,h₁.2,h₂.2⟩

lemma slowPair.future (h : slowPair S R W U w) (win : Window S R W) (hs : 0 < s)
    (hα : α ∈ Icc (0:ℝ) 1) (F : Plan (fun i => factor win.A i ^ s) α)
    : ENNReal.ofReal s ≤ dimH (U ∩ future S α n) := by
  let a := fun i => (w i).1
  let b := fun i => (w i).2
  let u (x : UnitI) := join a (2*1) (prepend (F.F.code x))
  have he (x : UnitI) : same (fun i => (u x i,b i)) w 1 := by
    intro i hi
    simp only [u,join,ite_eq_left (by omega : i < 2*1),a,b]
  choose f hf ht hp using fun x => h (u x) b (he x) none (some n)
  obtain ⟨A,hA,h₁⟩ := decode_join win hs F a (2*1)
  refine dimension_interval hs hA f (fun x => ?_) (fun x y => ?_)
  · exact ⟨hf x,coded win (m := 1) (u := a) (F := F) (x := x) hα (ht x),(hp x).2⟩
  · have hh := h₁ x y _ _ (ht x) (ht y)
    exact hh.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hA.le)

lemma slowPair.past (h : slowPair S R W U w) (win : Window S R W) (hs : 0 < s)
    (hβ : β ∈ Icc (0:ℝ) 1) (G : Plan (fun i => factor win.A i ^ s) (1-β))
    : ENNReal.ofReal s ≤ dimH (U ∩ past S m β) := by
  let a := fun i => (w i).1
  let b := fun i => (w i).2
  let u (x : UnitI) := join b (2*1) (prepend (G.F.code x))
  have he (x : UnitI) : same (fun i => (a i,u x i)) w 1 := by
    intro i hi
    simp only [u,join,ite_eq_left (by omega : i < 2*1),a,b]
  choose f hf hp ht using fun x => h a (u x) (he x) (some m) none
  obtain ⟨A,hA,h₁⟩ := decode_join win hs G b (2*1)
  have hb : 1-β ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hβ.2,sub_le_self _ hβ.1⟩
  refine dimension_interval hs hA f (fun x => ?_) (fun x y => ?_)
  · exact ⟨hf x,(hp x).2,coded win (m := 1) (u := b) (F := G) (x := x) hb (ht x)⟩
  · have hh := h₁ x y _ _ (ht x) (ht y)
    rw [truncated_rev] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (truncated_nonneg _ _) (min_le_right _ _) hs.le) hA.le)

theorem Carrier.delay_bounds (c : Carrier S) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, ∀ T, spectrum S (trim S c.Y T) s 0 ∧
      localSpectrum S (trim S c.Y T) s := by
  obtain ⟨s,hs,hplans⟩ := plans c.win.A_ge
  obtain ⟨t,ht,_,hlocal⟩ := c.bounds
  have hs₀ : 0 < s := by linarith only [hs.1]
  refine ⟨min s t,⟨lt_min hs.1 ht.1,(min_le_left _ _).trans_lt hs.2⟩,fun T => ⟨?_,
    localSpectrum.trim hlocal (min_le_right _ _) T⟩⟩
  obtain ⟨w,h⟩ := c.slow T
  have h₁ : extensions S c.R c.W (trim S c.Y T) w 1 :=
    fun u v huv a b _ _ => h u v huv a b
  refine spectrum.mono ?_ (Subset.refl _) (min_le_left _ _)
  refine ⟨h.stops,fun α hα _ _ => ?_,fun _ _ β hβ => ?_,fun α hα β hβ => ?_⟩
  · obtain ⟨F⟩ := hplans α hα
    exact h.future c.win hs₀ hα F
  · obtain ⟨G⟩ := hplans (1-β) ⟨sub_nonneg.mpr hβ.2,sub_le_self _ hβ.1⟩
    exact h.past c.win hs₀ hβ G
  · obtain ⟨F⟩ := hplans α hα
    obtain ⟨G⟩ := hplans (1-β) ⟨sub_nonneg.mpr hβ.2,sub_le_self _ hβ.1⟩
    rw [two_mul]
    exact patch_dimension c.win hs₀ hα hβ F G h₁.carries

end ThreeBody.SitnikovSize.Twin

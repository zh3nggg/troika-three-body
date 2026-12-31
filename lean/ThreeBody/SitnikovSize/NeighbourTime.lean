import ThreeBody.SitnikovSize.NeighbourPlan
import ThreeBody.SitnikovSize.NeighbourPassage

noncomputable section
namespace ThreeBody.SitnikovSize.Neighbour
open Real MeasureTheory Set

variable {R C D θ : ℝ} {E G : Set ℝ} {t : ℕ → ℝ}

lemma density_blocks (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hθ : θ ∈ Icc (0:ℝ) 1)
    (ht : 0 ≤ t 0)
    (hlo : ∀ k, R*pulse k ≤ t (k+1)-t k)
    (hhi : ∀ k, t (k+1)-t k ≤ R*pulse k+C*((k:ℝ)+1))
    (hd : Disjoint E G) (hE : MeasurableSet E) (hG : MeasurableSet G)
    (he : ∀ k, occupation E (t k) + (θ*R*pulse k-D) ≤ occupation E (t (k+1)))
    (hg : ∀ k, occupation G (t k) + ((1-θ)*R*pulse k-D) ≤ occupation G (t (k+1))) :
    density E θ ∧ density G (1-θ) := by
  let B := t 0 + C + D
  have hb : 0 ≤ B := by unfold B; positivity
  have hm : Monotone t := by
    refine monotone_nat_of_le_succ fun k => sub_nonneg.mp ?_
    exact (mul_pos hR (pulse_pos _)).le.trans (hlo k)
  have hocc (F : Set ℝ) (ρ : ℝ)
      (hf : ∀ k, occupation F (t k) + (ρ*R*pulse k-D) ≤ occupation F (t (k+1)))
      (k : ℕ) : ρ*R*(k:ℝ)^3-B*((k:ℝ)+1)^2 ≤ occupation F (t k) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,zero_add,one_pow,zero_pow (by decide : 3 ≠ 0),mul_zero,mul_one]
      linarith only [hb,occ_nonneg F (t 0)]
    | succ k ih =>
      rw [Nat.cast_succ]
      have h := hf k
      unfold pulse at h
      have hh : D ≤ B := by unfold B; linarith only [ht,hC]
      linarith only [ih,h,hh,mul_nonneg hb (Nat.cast_nonneg (α := ℝ) k),
        hb]
  refine density_pair hR hb hθ hm ?_ ?_ hd hE hG (hocc E θ he) (hocc G (1-θ) hg)
  · intro k
    induction k with
    | zero => simpa using ht
    | succ k ih =>
      rw [Nat.cast_succ]
      have h := hlo k
      unfold pulse at h
      linarith only [ih,h]
  · intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero,zero_add,one_pow,zero_pow (by decide : 3 ≠ 0),mul_zero,mul_one]
      unfold B
      linarith only [hC,hD]
    | succ k ih =>
      rw [Nat.cast_succ]
      have h := hhi k
      unfold pulse at h
      have hh : C ≤ B := by unfold B; linarith only [ht,hD]
      linarith only [ih,h,hh,hb,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg hb (Nat.cast_nonneg (α := ℝ) k)]

open ThreeBody ThreeBody.Sitnikov ThreeBody.Sitnikov.System

variable {S : System} {W : ℝ} {p : Start} {P : ℕ → ℝ} {F : Plan P θ} {x : UnitI}

lemma guided_returns (hp : Returns S.Z p) (tr : Tracks S R W (S.land p) (F.F.code x)) :
    ∀ i, Returns S.Z (S.land^[i] p) := by
  rintro (_|i)
  · exact hp
  · rw [Function.iterate_succ_apply]
    exact (tr i).1

lemma guided_fits (tr : Tracks S R W (S.land p) (F.F.code x)) (i : ℕ) :
    Fits S R W (S.land^[i+1] p) (F.F.code x i) := by
  rw [Function.iterate_succ_apply]
  exact tr i

lemma timed_digit (w : Window S R W) {k j : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hj : j ∈ Icc (base ρ k) (base ρ k+1)) (h : Fits S R W p j) :
    ρ*R*pulse k ≤ returnTime S.Z p ∧ returnTime S.Z p ≤ ρ*R*pulse k+4*R := by
  have ha : (base ρ k:ℝ) ≤ j := by exact_mod_cast hj.1
  have hb : (j:ℝ) ≤ base ρ k+1 := by exact_mod_cast hj.2
  obtain ⟨hl,hu⟩ := base_bounds hρ k
  have hc := mul_le_mul_of_nonneg_left (hl.le.trans ha) w.R_pos.le
  have hd := mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ ρ*pulse k+2 by linarith only [hu,hb])
    w.R_pos.le
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.2
  constructor <;> linarith only [w.separated,w.W_nonneg,h₁,h₂,hc,hd]

/-- End of the initial flight, then the end of each complete block. -/
def checkpoint (S : System) (p : Start) (h k : ℕ) := arrival S p (offset h k+1)

lemma ordinary_time (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) (k : ℕ) :
    arrival S p (lastPair F.h k+1) ≤ checkpoint S p F.h k
      + ordinary F.h k * (R*F.N+W) := by
  have h (n : ℕ) (hn : n ≤ ordinary F.h k) : arrival S p (offset F.h k+n+1) ≤
      checkpoint S p F.h k + n * (R*F.N+W) := by
    induction n with
    | zero => simp [checkpoint]
    | succ n ih =>
      let i := offset F.h k+n
      have hi : i < lastPair F.h k := by unfold i lastPair; omega
      have ha := F.ordinary_bound k i (Nat.le_add_right _ _) hi x
      have hb : (F.F.code x i:ℝ)+1 ≤ F.N := by exact_mod_cast ha
      have hf := (abs_le.mp (guided_fits tr i).2).2
      have hu : returnTime S.Z (S.land^[i+1] p) ≤ R*F.N+W := by
        linarith only [hf,mul_le_mul_of_nonneg_left hb w.R_pos.le]
      change arrival S p (i+1+1) ≤ _
      rw [arrival_step (guided_returns hp tr),Nat.cast_succ]
      have h' : arrival S p (i+1) ≤ _ := ih (by omega)
      linarith only [h',hu]
  exact h _ le_rfl

/-- A fixed linear error bound, uniform over the selected symbolic interval. -/
def overhead (R W : ℝ) (h N : ℕ) := (2*h+8)*(R*N+W)+8*R

lemma block_info (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) (hθ : θ ∈ Icc (0:ℝ) 1)
    (H : ℝ) {V : ℝ} (hV : 0 < V) (k : ℕ) :
    let a := checkpoint S p F.h k
    let a' := checkpoint S p F.h (k+1)
    R*pulse k ≤ a'-a ∧
    a'-a ≤ R*pulse k + overhead R W F.h F.N*((k:ℝ)+1) ∧
    occupation (sector S p 1 H V) a + (θ*R*pulse k-2*discard S H V) ≤
      occupation (sector S p 1 H V) a' ∧
    occupation (sector S p (-1) H V) a + ((1-θ)*R*pulse k-2*discard S H V) ≤
      occupation (sector S p (-1) H V) a' := by
  let i := lastPair F.h k+1
  let a := checkpoint S p F.h k
  let a' := checkpoint S p F.h (k+1)
  have hr := guided_returns hp tr
  have ha : a ≤ arrival S p i := arrival_mono hr (Nat.succ_le_succ (offset_le F.h k))
  have hb : arrival S p i ≤ arrival S p (i+1) := arrival_mono hr (Nat.le_succ i)
  have hc : arrival S p (i+1) ≤ a' := arrival_mono hr (Nat.le_succ (i+1))
  have h₁ := timed_digit w (sub_nonneg.mpr hθ.2) (F.first k x)
    (guided_fits tr (lastPair F.h k))
  have h₂ := timed_digit w hθ.1 (F.second k x) (guided_fits tr i)
  have ht₁ := arrival_step hr i
  have ht₂ : a' = arrival S p (i+1) + returnTime S.Z (S.land^[i+1] p) :=
    arrival_step hr (i+1)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [ha,h₁.1,h₂.1,ht₁,ht₂]
  · have h := ordinary_time w hp tr k
    have hu : (ordinary F.h k:ℝ)*(R*F.N+W)+8*R ≤ overhead R W F.h F.N*((k:ℝ)+1) := by
      have hR := w.R_pos
      have hW := w.W_nonneg
      unfold overhead ordinary
      push_cast
      have he : 0 ≤ R*F.N+W := by positivity
      linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) F.h)
        (mul_nonneg he (Nat.cast_nonneg (α := ℝ) k)),
        mul_nonneg hR.le (Nat.cast_nonneg (α := ℝ) k)]
    linarith only [h,h₁.2,h₂.2,ht₁,ht₂,hu]
  · have hsign : (-1:ℝ)^(i+1) = 1 := by
      unfold i
      rw [pow_succ,pow_succ,(pair_even F.h k).neg_one_pow]
      norm_num
    have h := occupied_flight hV hr (i+1) hsign H
    exact (add_le_add (occ_mono (sector S p 1 H V) (ha.trans hb))
      (sub_le_sub h₂.1 le_rfl)).trans h
  · have hsign : (-1:ℝ)^i = -1 := by
      unfold i
      rw [pow_succ,(pair_even F.h k).neg_one_pow,one_mul]
    have h := occupied_flight hV hr i hsign H
    linarith only [h,h₁.1,occ_mono (sector S p (-1) H V) ha,occ_mono (sector S p (-1) H V) hc]

theorem guided_density (w : Window S R W) (hp : Returns S.Z p)
    (tr : Tracks S R W (S.land p) (F.F.code x)) (hθ : θ ∈ Icc (0:ℝ) 1)
    {H V : ℝ} (hH : 0 < H) (hV : 0 < V) :
    density (sector S p 1 H V) θ ∧ density (sector S p (-1) H V) (1-θ) := by
  have h := block_info w hp tr hθ H hV
  have hC : 0 ≤ overhead R W F.h F.N := by
    have hR := w.R_pos
    have hW := w.W_nonneg
    unfold overhead
    positivity
  exact density_blocks (t := checkpoint S p F.h) w.R_pos hC
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (discard_pos S H V).le) hθ
    (arrival_nonneg (guided_returns hp tr) _)
    (fun k => (h k).1) (fun k => (h k).2.1) (sectors_disjoint S p hH V)
    (sector_measurable _ _ _ _ _) (sector_measurable _ _ _ _ _)
    (fun k => (h k).2.2.1) (fun k => (h k).2.2.2)

end ThreeBody.SitnikovSize.Neighbour

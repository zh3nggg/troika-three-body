import ThreeBody.SitnikovSize.FlexDigits

/-!
Physical bounds for every choice in the allowed finite alphabets. The
calculation uses the block estimates of NeighbourTime with a different
target in every block. No convergence of the targets is required.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {P : ℕ → ℝ}

def follows (S : System) (R W : ℝ) (h N : ℕ) (θ : ℕ → ℝ) (p : Start) :=
  ∀ i, ∃ j ∈ digits h N θ i, Fits S R W (S.land^[i] p) j

lemma follows.step (tr : follows S R W h N θ (S.land p)) (i : ℕ) :
    ∃ j ∈ digits h N θ i, Fits S R W (S.land^[i+1] p) j := by
  rw [Function.iterate_succ_apply]
  exact tr i

lemma follows.returns (tr : follows S R W h N θ (S.land p)) (hp : Returns S.Z p) :
    ∀ i, Returns S.Z (S.land^[i] p) := by
  rintro (_|i)
  · exact hp
  · obtain ⟨_,_,hj⟩ := tr.step i
    exact hj.1

lemma follows.osc (tr : follows S R W h N θ (S.land p)) (hp : Returns S.Z p)
    (hR : 0 < R) (hθ : legal θ) : p ∈ S.oscillatory := by
  choose u hu ht using tr
  refine oscillatory_of_tail (n := 1) ?_ ?_
  · intro j hj
    rw [show j = 0 by omega,Function.iterate_zero_apply]
    exact hp
  · rw [Function.iterate_one]
    refine mem_oscillatory_iff.mpr (tracks_oscillatory (k := u) ht hR ?_)
    intro m l
    obtain ⟨i,hi,hg⟩ := large_digits (h := h) (N := N) hθ m l
    exact ⟨_,hi,hg _ (hu i)⟩

lemma plain_bound (w : Window S R W) (hp : Returns S.Z p)
    (tr : follows S R W h N θ (S.land p)) (k : ℕ) :
    arrival S p (lastPair h k+1) ≤ checkpoint S p h k
      + ordinary h k * (R*N+W) := by
  have hiBound (n : ℕ) (hn : n ≤ ordinary h k) : arrival S p (offset h k+n+1) ≤
      checkpoint S p h k + n * (R*N+W) := by
    induction n with
    | zero => simp [checkpoint]
    | succ n ih =>
      let i := offset h k+n
      have hi : i < lastPair h k := by unfold i lastPair; omega
      obtain ⟨j,hj,hf⟩ := tr.step i
      rw [plain_digits (Nat.le_add_right (offset h k) n) hi] at hj
      have hb : (j:ℝ)+1 ≤ N := by exact_mod_cast (show j < N from hj)
      have hu : returnTime S.Z (S.land^[i+1] p) ≤ R*N+W := by
        linarith only [(abs_le.mp hf.2).2,mul_le_mul_of_nonneg_left hb w.R_pos.le]
      change arrival S p (i+1+1) ≤ _
      rw [arrival_step (tr.returns hp),Nat.cast_succ]
      have h' : arrival S p (i+1) ≤ _ := ih (by omega)
      linarith only [h',hu]
  exact hiBound _ le_rfl

lemma pulse_info (w : Window S R W) (hp : Returns S.Z p)
    (tr : follows S R W h N θ (S.land p)) (hθ : legal θ)
    (H : ℝ) {V : ℝ} (hV : 0 < V) (k : ℕ) :
    let a := checkpoint S p h k
    let a' := checkpoint S p h (k+1)
    R*pulse k ≤ a'-a ∧
    a'-a ≤ R*pulse k + overhead R W h N*((k:ℝ)+1) ∧
    occupation (sector S p 1 H V) a + (θ k*R*pulse k-2*discard S H V) ≤
      occupation (sector S p 1 H V) a' ∧
    occupation (sector S p (-1) H V) a + ((1-θ k)*R*pulse k-2*discard S H V) ≤
      occupation (sector S p (-1) H V) a' := by
  let i := lastPair h k+1
  let a := checkpoint S p h k
  let a' := checkpoint S p h (k+1)
  have hr := tr.returns hp
  have ha : a ≤ arrival S p i := arrival_mono hr (Nat.succ_le_succ (offset_le h k))
  have hb : arrival S p i ≤ arrival S p (i+1) := arrival_mono hr (Nat.le_succ i)
  have hc : arrival S p (i+1) ≤ a' := arrival_mono hr (Nat.le_succ (i+1))
  obtain ⟨j,hj,hj'⟩ := tr.step (lastPair h k)
  obtain ⟨l,hl,hl'⟩ := tr.step i
  rw [first_digits] at hj
  unfold i at hl
  rw [second_digits] at hl
  have h₁ := timed_digit w (sub_nonneg.mpr (hθ k).2) hj hj'
  have h₂ := timed_digit w (hθ k).1 hl hl'
  have ht₁ := arrival_step hr i
  have ht₂ : a' = arrival S p (i+1) + returnTime S.Z (S.land^[i+1] p) :=
    arrival_step hr (i+1)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [ha,h₁.1,h₂.1,ht₁,ht₂]
  · have hplain := plain_bound w hp tr k
    have hu : (ordinary h k:ℝ)*(R*N+W)+8*R ≤ overhead R W h N*((k:ℝ)+1) := by
      have hR := w.R_pos
      have hW := w.W_nonneg
      unfold overhead ordinary
      push_cast
      have he : 0 ≤ R*N+W := by positivity
      linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) h)
        (mul_nonneg he (Nat.cast_nonneg (α := ℝ) k)),
        mul_nonneg hR.le (Nat.cast_nonneg (α := ℝ) k)]
    linarith only [hplain,h₁.2,h₂.2,ht₁,ht₂,hu]
  · have hsign : (-1:ℝ)^(i+1) = 1 := by
      unfold i
      rw [pow_succ,pow_succ,(pair_even h k).neg_one_pow]
      norm_num
    have hocc := occupied_flight hV hr (i+1) hsign H
    exact (add_le_add (occ_mono (sector S p 1 H V) (ha.trans hb))
      (sub_le_sub h₂.1 le_rfl)).trans hocc
  · have hsign : (-1:ℝ)^i = -1 := by
      unfold i
      rw [pow_succ,(pair_even h k).neg_one_pow,one_mul]
    have hocc := occupied_flight hV hr i hsign H
    linarith only [hocc,h₁.1,occ_mono (sector S p (-1) H V) ha,occ_mono (sector S p (-1) H V) hc]

end ThreeBody.SitnikovSize.Twin.Flex

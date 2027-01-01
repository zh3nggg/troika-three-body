import ThreeBody.SitnikovSize.FlexFlights

/-!
Closedness of the relation between the block targets and the physical
launch. A target sequence fixes only finite alphabets, leaving every
ordinary digit and both binary choices at the end of each block free.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {P : ℕ → ℝ}

lemma fits_closed (S : System) (R W : ℝ) (i : ℕ) : IsClosed {p | Fits S R W p i} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f p hf hp
  have hr : Returns S.Z p := returns_of_tendsto hp (C := W + R * ((i:ℝ)+1))
    (Eventually.of_forall fun n => ⟨(hf n).1,sub_le_iff_le_add.mp (abs_le.mp (hf n).2).2⟩)
  have ht := (S.launch.continuousAt_returnTime hr).tendsto.comp hp
  exact ⟨hr,le_of_tendsto (ht.sub_const _).abs (Eventually.of_forall fun n => (hf n).2)⟩

lemma allowed_closed (S : System) (R W : ℝ) {J : Set ℕ} (hj : J.Finite) :
    IsClosed {p | ∃ i ∈ J, Fits S R W p i} := by
  have h := hj.isClosed_biUnion (fun i _ => fits_closed S R W i)
  convert h using 1
  ext p
  simp

lemma follows_limit {f : ℕ → Start}
    (hp : Tendsto f atTop (𝓝 p))
    (hf : ∀ n, follows S R W h N θ (f n)) : follows S R W h N θ p := by
  have key (i : ℕ) (ht : Tendsto (fun n => S.land^[i] (f n)) atTop (𝓝 (S.land^[i] p))) :
      ∃ j ∈ digits h N θ i, Fits S R W (S.land^[i] p) j := by
    refine (allowed_closed S R W (finite_digits h N θ i)).mem_of_tendsto ht ?_
    exact Eventually.of_forall fun n => hf n i
  intro i
  apply key
  induction i with
  | zero => exact hp
  | succ i ih =>
    obtain ⟨_,_,hj⟩ := key i ih
    simp only [Function.iterate_succ',Function.comp_apply]
    exact (continuousAt_land hj.1).tendsto.comp ih

/-- An even prefix of arbitrary flights precedes one entry flight. This keeps the original
orientation in the physical time estimates. -/
def aligned (S : System) (R W : ℝ) (h N : ℕ) (u : ℕ → ℕ) (k : ℕ) (θ : ℕ → ℝ)
    (p : Start) :=
  prefixFits S R W u (2*k+1) p ∧ follows S R W h N θ (S.land^[2*k+1] p)

lemma aligned_limit {f : ℕ → Start}
    (hp : Tendsto f atTop (𝓝 p))
    (hf : ∀ n, aligned S R W h N u k θ (f n)) : aligned S R W h N u k θ p := by
  have hpre : prefixFits S R W u (2*k+1) p := prefix_limit hp (fun n => (hf n).1)
  have ht : p ∈ through S (2*k+1) := fun i hi => (hpre i hi).1
  exact ⟨hpre,follows_limit ((continuousAt_iterate_land ht).tendsto.comp hp)
    (fun n => (hf n).2)⟩

lemma aligned.osc (tr : aligned S R W h N u k θ p) (win : Window S R W)
    (hθ : legal θ) : p ∈ S.oscillatory := by
  obtain ⟨hf,ht⟩ := tr
  rw [Function.iterate_succ_apply'] at ht
  exact oscillatory_of_tail (n := 2*k) (fun i hi => (hf i (by omega)).1)
    (ht.osc (hf _ (Nat.lt_succ_self _)).1 win.R_pos hθ)

lemma aligned_of_schedule {F : Schedule P} (hr : realizes F h N θ) {x : UnitI}
    (tr : Tracks S R W p (join u (2*k+1) (F.code x))) : aligned S R W h N u k θ p := by
  obtain ⟨hf,ht⟩ := split_track tr
  exact ⟨hf,fun i => ⟨_,hr x i,ht i⟩⟩

variable {w : Seq} {z : ℕ → ℝ}

def coupled (S : System) (R W : ℝ) (h N : ℕ) (w : Seq) (k : ℕ) (θ z : ℕ → ℝ)
    (p : Start) :=
  aligned S R W h N (fun i => (w i).1) k θ p ∧
  aligned S R W h N (fun i => (w i).2) k z (rev p)

lemma coupled_limit {f : ℕ → Start}
    (hp : Tendsto f atTop (𝓝 p))
    (hf : ∀ n, coupled S R W h N w k θ z (f n)) : coupled S R W h N w k θ z p :=
  ⟨aligned_limit hp (fun n => (hf n).1),
    aligned_limit (continuous_rev.continuousAt.tendsto.comp hp) (fun n => (hf n).2)⟩

end ThreeBody.SitnikovSize.Twin.Flex

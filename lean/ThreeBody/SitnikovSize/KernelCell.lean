import ThreeBody.SitnikovSize.KernelRows

/-!
Unit cells of the real time axis. Every [0,1]-valued lattice signal
is the sequence of exact increments of a normalized signed count.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

def cell (F : Count) (k : ℤ) := F ((k:ℝ)+1)-F k

lemma cell_unit (F : Count) : unitSignal (cell F) := by
  intro k
  simpa only [cell,add_sub_cancel_left] using
    F.increment k ((k:ℝ)+1) (le_add_of_nonneg_right zero_le_one)

lemma cell_other (F : Count) : cell F.other = fun k => 1-cell F k := by
  funext k
  simp only [cell,Count.other]
  ring

lemma cell_sum (F : Count) (k : ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range m, cell F (k+i) = F ((k:ℝ)+m)-F k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,cell]
    push_cast
    rw [← add_assoc]
    ring

lemma cells_exist {f : ℤ → ℝ} (hf : unitSignal f) : ∃ F, cell F = f := by
  let E := ⋃ k : ℤ, Ioc (k:ℝ) (k+f k)
  have he : MeasurableSet E := MeasurableSet.iUnion fun _ => measurableSet_Ioc
  refine ⟨clocked E he,?_⟩
  funext k
  have hh : Ioc (k:ℝ) (k+1) ∩ E = Ioc (k:ℝ) (k+f k) := by
    ext x
    constructor
    · rintro ⟨⟨hl,hr⟩,hx⟩
      obtain ⟨j,hj,hj'⟩ := mem_iUnion.mp hx
      have ha : j < k+1 := by exact_mod_cast hj.trans_le hr
      have hb : k < j+1 := by
        exact_mod_cast hl.trans_le (hj'.trans (add_le_add_right (hf j).2 _))
      have hjk : j = k := by omega
      exact ⟨hl,by simpa only [hjk] using hj'⟩
    · rintro ⟨hl,hr⟩
      exact ⟨⟨hl,hr.trans (add_le_add_right (hf k).2 _)⟩,mem_iUnion.mpr ⟨k,hl,hr⟩⟩
  simp only [cell,clocked]
  rw [mass_step he (le_add_of_nonneg_right zero_le_one),mass,hh,volume_real_Ioc,
    add_sub_cancel_left,max_eq_left (hf k).1]

def signal (S : System) (d : ℝ) (x : ℝ × ℝ) (σ H V : ℝ) := cell (physical S d x σ H V)

lemma signal_eq (S : System) (d : ℝ) (x : ℝ × ℝ) (σ H V : ℝ) (k : ℤ) :
    signal S d x σ H V k =
      volume.real (Ioc (k:ℝ) (k+1) ∩ {t | H < σ*(S.state d x t).1 ∧ |(S.state d x t).2| < V}) :=
  physical.interval _ _ _ _ _ _ (le_add_of_nonneg_right zero_le_one)

end ThreeBody.SitnikovSize.Twin.Kernel

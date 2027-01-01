import ThreeBody.SitnikovSize.KernelCell
import ThreeBody.SitnikovMeasureStep

/-!
Two adjacent unit cells cannot meet opposite distant slow sectors.
This uses a single state on one date and one fixed pair of cutoffs.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Kernel
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex ThreeBody.SitnikovSize.Twin.Segment
open scoped ENNReal

variable {S : System} {d H V a b : ℝ} {x : ℝ × ℝ}

lemma travel (hv : |(S.state d x a).2| < V) (hab : |b-a| ≤ 2) :
    |(S.state d x b).1-(S.state d x a).1| ≤ (V+2/S.m)*2 := by
  have hh := (S.motion_state (d+a) (S.state d x a)).abs_height_sub_le (b-a)
  rw [← S.state_add,show a+(b-a) = b by ring,S.state_zero] at hh
  have hm := S.m_pos
  refine hh.trans (mul_le_mul (add_le_add hv.le ?_) hab (abs_nonneg _) ?_)
  · exact (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 1/S.m)).trans_eq (by ring)
  · exact add_nonneg (abs_nonneg _ |>.trans hv.le) (by positivity)

lemma no_switch (hH : V+2/S.m ≤ H) (hv : |(S.state d x a).2| < V) (hab : |b-a| ≤ 2)
    (ha : H < (S.state d x a).1) (hb : H < -(S.state d x b).1) : False := by
  linarith only [ha,hb,hH,(abs_le.mp (travel hv hab)).1]

lemma no_overlap (hH : V+2/S.m ≤ H) (i j : ℤ)
    (hij : |(j:ℝ)-i| ≤ 1) :
    signal S d x 1 H V i + signal S d x (-1) H V j ≤ 1 := by
  have hu := (cell_unit (physical S d x 1 H V) i).2
  have hv := (cell_unit (physical S d x (-1) H V) j).2
  change signal S d x 1 H V i ≤ 1 at hu
  change signal S d x (-1) H V j ≤ 1 at hv
  rw [signal_eq] at hu
  rw [signal_eq,signal_eq]
  by_cases hs : (Ioc (i:ℝ) (i+1) ∩
      {t | H < 1*(S.state d x t).1 ∧ |(S.state d x t).2| < V}).Nonempty
  · obtain ⟨a,⟨hai,haj⟩,ha,hv'⟩ := hs
    have hh : Ioc (j:ℝ) (j+1) ∩
        {t | H < (-1:ℝ)*(S.state d x t).1 ∧ |(S.state d x t).2| < V} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro b ⟨⟨hbi,hbj⟩,hb,_⟩
      have h := abs_le.mp hij
      exact no_switch hH hv' (b := b) (abs_le.mpr
        ⟨by linarith only [h.1,haj,hbi],by linarith only [h.2,hai,hbj]⟩)
          (by simpa only [one_mul] using ha) (by simpa only [neg_one_mul] using hb)
    rwa [hh,measureReal_empty,add_zero]
  · rw [not_nonempty_iff_eq_empty.mp hs,measureReal_empty,zero_add]
    exact (signal_eq _ _ _ _ _ _ _).symm.le.trans hv

lemma separated (hH : V+2/S.m ≤ H) (u : Row) (d : ℝ) (x : ℝ × ℝ) :
    u.eval (signal S d x 1 H V) + u.eval (fun k => signal S d x (-1) H V (k+1)) ≤ 1 ∧
    u.eval (signal S d x (-1) H V) + u.eval (fun k => signal S d x 1 H V (k+1)) ≤ 1 := by
  rw [← u.eval_add,← u.eval_add]
  constructor
  · exact (u.eval_mono (g := fun _ => 1) fun k _ => no_overlap hH k (k+1)
      (by push_cast; simp)).trans (u.eval_const 1).le
  · refine (u.eval_mono (g := fun _ => 1) fun k _ => ?_).trans (u.eval_const 1).le
    rw [add_comm]
    exact no_overlap hH (k+1) k (by push_cast; simp)

end ThreeBody.SitnikovSize.Twin.Kernel

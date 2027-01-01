import ThreeBody.SitnikovSize.RareDigitSigned

/-!
Past and future on the same initial state. The backward target changes
sign under the reversal used by the launch section. Each prefix below
has length at most two, independently of both infinite tails.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.RareDigit.Block
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking RareFlight
open scoped ENNReal

def joint (S : System) (a b : ℝ) : Set Start :=
  {p | (launchBias S a p ∧ p ∈ S.oscillatory) ∧
       (launchBias S (-b) (rev p) ∧ rev p ∈ S.oscillatory)}

def both (S : System) (d a b : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ bothPlane S.c d ∧
    ∀ H > 0, ∀ V > 0,
      loss (region S d x 1 a H V) ∧ loss (region S d x (-1) b H V)}

variable {S : System} {s a b : ℝ} {g : S.Gates}

lemma joint_state (h : S.Symmetric) (d a b : ℝ) :
    S.stateAt d '' joint S a b ⊆ both S d a b := by
  rintro _ ⟨p,⟨⟨ha,hf⟩,⟨hb,hr⟩⟩,rfl⟩
  have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
  refine ⟨(mem_bothPlane_of_trace hx).mpr ⟨mem_oscillatory_iff.mp hf,
    past_rev h (mem_oscillatory_iff.mp hr)⟩,?_⟩
  intro H hH V hV
  exact ⟨(ha H hH V hV).translated (forward_region S d p a H V),
    (hb H hH V hV).translated (backward_region h d p b H V)⟩

lemma joint_bound (u : Setup g) (hs : 0 < s) (hs' : s < 3/5)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ENNReal.ofReal (s+s) ≤ dimH (joint S a b) := by
  obtain ⟨F⟩ := plan u.w.A_ge hs hs'
  choose f h₀ h₁ using fun i : UnitI × UnitI =>
    u.realise (word a (F.F.code i.1)) (word (-b) (F.F.code i.2))
  have hb' : -b = 1 ∨ -b = -1 := by rcases hb with rfl|rfl <;> norm_num
  have hc := zero_lt_one.trans_le F.F.constant_ge
  have hf := rpow_pos_of_pos (zero_lt_one.trans_le (factor_ge u.w.A_ge 0)) s
  have hC := mul_pos (mul_pos hc hf) hf
  refine dimension_square hs hs hC hC f (fun i => ?_) (fun i j => ?_) (fun i j => ?_)
  · exact ⟨word_realized u.w F ha (h₀ i),word_realized u.w F hb' (h₁ i)⟩
  · exact word_inverse u.w hs F (h₀ i) (h₀ j)
  · have hh := word_inverse u.w hs F (h₁ i) (h₁ j)
    have he : dist (rev (f i)) (rev (f j)) = dist (f i) (f j) := by
      change dist (rev (f i)).1 (rev (f j)).1 = dist (f i).1 (f j).1
      simp only [rev,Prod.dist_eq,dist_neg_neg]
    rwa [he] at hh

theorem both_threshold (g : S.Gates) (h : S.Symmetric) (d : ℝ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ENNReal.ofReal (6/5) ≤ dimH (both S d a b) := by
  obtain ⟨u⟩ := setup g h
  refine le_trans ?_ ((dimH_stateAt S d _).trans (dimH_mono (joint_state h d a b)))
  rw [← zero_add (6/5:ℝ)]
  apply at_limit le_rfl (by norm_num)
  intro t ht ht'
  rw [show 0+t = t/2+t/2 by ring]
  exact joint_bound u (by positivity) (by linarith) ha hb

end ThreeBody.SitnikovSize.RareDigit.Block

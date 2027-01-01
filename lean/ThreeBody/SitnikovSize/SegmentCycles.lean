import ThreeBody.SitnikovSize.SegmentGraph

/-!
The infimum over cutoffs of the supremum of finite loop obstructions.
The loop test is exact at each cutoff, including its endpoint.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {D : Schedule} {L q K x y c w : ℝ} {A : Count}

def loopValues (D : Schedule) (L : ℝ) :=
  insert (0:ℝ) {v | ∃ x c w, Route D L x x c w ∧ 0 < w ∧ v = -c/w}

def score (D : Schedule) (L : ℝ) := sSup (loopValues D L)

def radius (D : Schedule) := sInf (range (score D))

def halfCount : Count where
  val x := x/2
  zero := by norm_num
  increment x y h := ⟨by linarith, by linarith⟩

lemma valid.half (hv : valid D) (L : ℝ) : approximates D L (1/2) halfCount := by
  intro p hp _
  obtain ⟨hl,ha,hb⟩ := hv _ hp
  have h₀ := mul_nonneg hl.le ha
  have h₁ := mul_le_of_le_one_right hl.le hb
  change |p.b/2-p.a/2-p.length*p.target| ≤ 1/2*p.length
  have h : p.length = p.b-p.a := rfl
  exact abs_le.mpr ⟨by linarith only [h,h₁],by linarith only [h,h₀]⟩

lemma consistent.upper (h : consistent D L q) (hq : 0 ≤ q) :
    ∀ v ∈ loopValues D L, v ≤ q := by
  rintro v (rfl|⟨x,c,w,r,hw,rfl⟩)
  · exact hq
  · rw [div_le_iff₀ hw]
    linarith only [h _ _ _ r]

lemma valid.bdd (hv : valid D) (L : ℝ) : BddAbove (loopValues D L) :=
  ⟨1/2,fun _ hz => (hv.half L).consistent.upper (by norm_num) _ hz⟩

lemma valid.score_nonneg (hv : valid D) (L : ℝ) : 0 ≤ score D L :=
  le_csSup (hv.bdd L) (Or.inl rfl)

theorem score_iff (hv : valid D) (hq : 0 ≤ q) :
    score D L ≤ q ↔ ∃ A : Count, approximates D L q A := by
  rw [← cycles_iff]
  constructor
  · intro h x c w r
    rcases (r.nonneg hv).eq_or_lt with he|hw
    · have h' := (hv.half L).consistent _ _ _ r
      simpa [← he] using h'
    · have h' : -c/w ≤ q := (le_csSup (hv.bdd L) (Or.inr ⟨x,c,w,r,hw,rfl⟩)).trans h
      rw [div_le_iff₀ hw] at h'
      linarith only [h']
  · exact fun h => csSup_le ⟨0,Or.inl rfl⟩ (fun _ hz => h.upper hq _ hz)

lemma valid.radius_le (hv : valid D) (L : ℝ) : radius D ≤ score D L :=
  csInf_le ⟨0,by rintro _ ⟨L,rfl⟩; exact hv.score_nonneg L⟩ (mem_range_self L)

lemma valid.radius_mem (hv : valid D) : radius D ∈ Icc 0 (1/2) := by
  constructor
  · apply le_csInf (range_nonempty _)
    rintro _ ⟨L,rfl⟩
    exact hv.score_nonneg L
  · exact (hv.radius_le 0).trans ((score_iff hv (by norm_num)).mpr ⟨_,hv.half 0⟩)

theorem valid.close (hv : valid D) {ε : ℝ} (he : 0 < ε) :
    ∃ (L : ℝ) (A : Count), approximates D L (radius D+ε) A := by
  have hr : sInf (range (score D)) < radius D+ε := lt_add_of_pos_right _ he
  obtain ⟨_,⟨L,rfl⟩,hL⟩ := exists_lt_of_csInf_lt (range_nonempty _) hr
  exact ⟨L,(score_iff hv (add_nonneg hv.radius_mem.1 he.le)).mp hL.le⟩

theorem valid.lower (hv : valid D) (hq : 0 ≤ q)
    (h : ∀ ε > 0, ∃ (L : ℝ) (A : Count), approximates D L (q+ε) A) :
    radius D ≤ q := by
  by_contra! hq'
  obtain ⟨L,A,hA⟩ := h _ (half_pos (sub_pos.mpr hq'))
  have h' := (hv.radius_le L).trans ((score_iff hv
    (add_nonneg hq (half_pos (sub_pos.mpr hq')).le)).mpr ⟨A,hA⟩)
  linarith only [h',hq']

end ThreeBody.SitnikovSize.Twin.Segment

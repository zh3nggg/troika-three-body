import ThreeBody.SitnikovSize.SegmentCriterion

/-!
Sharp threshold for observing a balanced target on every moving
interval above a nondecreasing minimum length. However slowly this
length diverges, uniform tracking is possible. A bounded minimum
forces the error one half on every forward oscillatory trajectory.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {S : System} {s q d H V L : ℝ} {Y : ℝ → Set Start} {x : ℝ × ℝ}
  {m : ℝ → ℝ}

def halfBand (m : ℝ → ℝ) : Schedule :=
  {p | 0 < p.length ∧ m p.reach ≤ p.length ∧ p.target = 1/2}

lemma half_valid (m : ℝ → ℝ) : valid (halfBand m) :=
  fun p hp => ⟨hp.1,by rw [hp.2.2]; norm_num⟩

lemma half_proper (hm : Tendsto m atTop atTop) : proper (halfBand m) := by
  intro L
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hm.eventually (eventually_ge_atTop L))
  exact ⟨U,fun p hp hl => (hU _ hl).trans hp.2.1⟩

lemma half_radius (m : ℝ → ℝ) : radius (halfBand m) = 0 := by
  have hv := half_valid m
  refine le_antisymm (hv.lower le_rfl ?_) hv.radius_mem.1
  intro ε he
  refine ⟨0,halfCount,fun p hp _ => ?_⟩
  change |p.b/2-p.a/2-p.length*p.target| ≤ _
  rw [hp.2.2,show p.b/2-p.a/2-p.length*(1/2) = 0 by unfold Request.length; ring,abs_zero]
  exact mul_nonneg (by simpa using he.le) hp.1.le

lemma long_sign (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d) (L : ℝ) :
    ∃ a : ℝ, (∀ t ∈ Ioc a (a+L), 0 < (S.state d x t).1) ∨
      (∀ t ∈ Ioc a (a+L), (S.state d x t).1 < 0) := by
  obtain ⟨p,hp⟩ := exists_start_of_Oscillatory hx
  have hr := (mem_Oscillatory_of_trace hp).mp hx
  obtain ⟨i,hi⟩ := (hr.2 (L+1)).exists
  let a := arrival S p i+p.1.1-d
  have h (t : ℝ) (ht : t ∈ Ioc a (a+L)) :
      0 < (-1:ℝ)^i*(S.state d (S.stateAt d p) t).1 := by
    have hh := (S.launch.spec (hr.1 i)).2.2.1 (t-a)
      ⟨sub_pos.mpr ht.1,by linarith only [ht.2,hi]⟩
    rw [shifted_state]
    change 0 < (-1:ℝ)^i*S.Z p (d-p.1.1+t)
    rw [show d-p.1.1+t = (S.land^[i] p).1.1 - p.1.1 + (t-a) by unfold a arrival; ring,
      Z_iterate hr.1,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
    exact hh
  have h' : (∀ t ∈ Ioc a (a+L), 0 < (S.state d (S.stateAt d p) t).1) ∨
      (∀ t ∈ Ioc a (a+L), (S.state d (S.stateAt d p) t).1 < 0) := by
    rcases neg_one_pow_eq_or ℝ i with he|he
    · exact Or.inl (fun t ht => by simpa only [he,one_mul] using h t ht)
    · exact Or.inr (fun t ht => by simpa only [he,neg_one_mul,neg_pos] using h t ht)
  refine ⟨a,?_⟩
  rw [trace,image_singleton] at hp
  rcases hp with hf|hb
  · rw [show x = S.stateAt d p from hf]
    exact h'
  · rw [← show -x = S.stateAt d p from hb] at h'
    simpa only [S.state_neg_state,Prod.fst_neg,neg_pos,neg_lt_zero] using h'.symm

lemma half_necessary (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d)
    (hH : 0 < H) (hm : ∃ B, ∀ t, m t ≤ B)
    (hh : within S d x H V (halfBand m) L q) : 1/2 ≤ q := by
  obtain ⟨B,hB⟩ := hm
  let T := max 1 (max L B)
  obtain ⟨a,ha⟩ := long_sign hx T
  let p : Request := ⟨a,a+T,1/2⟩
  have hl : p.length = T := by change a+T-a = _; ring
  have hp : p ∈ halfBand m := by
    exact ⟨hl.symm ▸ (zero_lt_one.trans_le (le_max_left _ _)),
      (hB _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans_eq hl.symm),rfl⟩
  obtain ⟨hu,hd⟩ := hh p hp (((le_max_left _ _).trans (le_max_right _ _)).trans_eq hl.symm)
  rcases ha with ha|ha
  · have hs : fraction S d x (-1) H V p = 0 := by
      unfold fraction
      rw [show Ioc p.a p.b ∩ {t | H < (-1:ℝ)*(S.state d x t).1 ∧ |(S.state d x t).2| < V} =
        ∅ from eq_empty_of_forall_notMem (fun t ht => by linarith only [ht.2.1,hH,ha t ht.1])]
      simp
    rw [hs] at hd
    change |0-(1-1/2)| ≤ q at hd
    linarith only [(abs_le.mp hd).1]
  · have hs : fraction S d x 1 H V p = 0 := by
      unfold fraction
      rw [show Ioc p.a p.b ∩ {t | H < (1:ℝ)*(S.state d x t).1 ∧ |(S.state d x t).2| < V} =
        ∅ from eq_empty_of_forall_notMem (fun t ht => by linarith only [ht.2.1,hH,ha t ht.1])]
      simp
    rw [hs] at hu
    change |0-1/2| ≤ q at hu
    linarith only [(abs_le.mp hu).1]

lemma bounded_of_failure (hm : Monotone m) (hh : ¬Tendsto m atTop atTop) :
    ∃ B, ∀ t, m t ≤ B := by
  by_contra! h
  exact hh (tendsto_atTop.mpr fun b => by
    obtain ⟨a,ha⟩ := h b
    exact (eventually_ge_atTop a).mono fun _ ht => ha.le.trans (hm ht))

theorem sharp.half_iff (hs : sharp S s Y) (hs₀ : 0 < s) (hm : Monotone m) :
    Tendsto m atTop atTop ↔
      ∃ C, abundant S Y s C ∧ ∀ j, realized S (C j) (halfBand m) 0 := by
  constructor
  · intro hx
    simpa only [half_radius] using (hs _ (half_valid _) (half_proper hx)).2.1
  rintro ⟨C,hC,h⟩
  by_contra hn
  have hd := (hC.1 0).2.2.1
  have hne : (C 0).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,dimH_empty] at hd
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*s)).not_ge hd
  obtain ⟨p,hp⟩ := hne
  have hx := ((hC.1 0).2.2.2 0).1 (mem_image_of_mem _ hp)
  obtain ⟨L,hL⟩ := h 0 0 1 zero_lt_one 1 zero_lt_one (1/4) (by norm_num)
  have hh := half_necessary (mem_bothPlane_iff.mp hx).1 zero_lt_one
    (bounded_of_failure hm hn) (hL p hp)
  norm_num at hh

end ThreeBody.SitnikovSize.Twin.Segment

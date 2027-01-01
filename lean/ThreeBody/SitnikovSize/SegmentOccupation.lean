import ThreeBody.SitnikovSize.SegmentControl

/-!
Physical occupation on an actual moving interval (a,b], allowing
arbitrary signs for both endpoints and a passage through time zero.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

variable {E G : Set ℝ} {a b c t H V : ℝ} {S : System}

def mass (E : Set ℝ) (a b : ℝ) := volume.real (Ioc a b ∩ E)

lemma mass_add (hm : MeasurableSet E) (h : a ≤ b) (h' : b ≤ c) :
    mass E a c = mass E a b + mass E b c := by
  have hd : Disjoint (Ioc a b ∩ E) (Ioc b c ∩ E) :=
    disjoint_left.mpr fun _ hp hq => hq.1.1.not_ge hp.1.2
  unfold mass
  rw [← Ioc_union_Ioc_eq_Ioc h h',union_inter_distrib_right,
    measureReal_union hd (measurableSet_Ioc.inter hm)
      (measure_ne_top_of_subset inter_subset_left (by finiteness))
      (measure_ne_top_of_subset inter_subset_left (by finiteness))]

lemma mass_zero (E : Set ℝ) (h : a ≤ b) : mass E b a = 0 := by
  simp [mass,Ioc_eq_empty_of_le h]

lemma mass_step (hm : MeasurableSet E) (h : a ≤ b) :
    (mass E 0 b-mass E b 0)-(mass E 0 a-mass E a 0) = mass E a b := by
  rcases le_total 0 a with ha|ha
  · rw [mass_zero E ha,mass_zero E (ha.trans h),mass_add hm ha h]
    ring
  rcases le_total b 0 with hb|hb
  · rw [mass_zero E hb,mass_zero E (h.trans hb),mass_add hm h hb]
    ring
  rw [mass_zero E ha,mass_zero E hb,mass_add hm ha hb]
  ring

def clocked (E : Set ℝ) (hm : MeasurableSet E) : Count where
  val t := mass E 0 t-mass E t 0
  zero := sub_self _
  increment a b h := by
    rw [mass_step hm h]
    refine ⟨measureReal_nonneg,?_⟩
    exact (measureReal_mono (μ := volume) (inter_subset_left (s := Ioc a b) (t := E))).trans
      (by rw [volume_real_Ioc,max_eq_left (sub_nonneg.mpr h)])

lemma mass_back (E : Set ℝ) (t : ℝ) :
    mass E (-t) 0 = occupation ((fun u : ℝ => -u) ⁻¹' E) t := by
  let s := Ioc (-t) 0 ∩ E
  have hp : volume ((fun u : ℝ => -u) ⁻¹' s) = volume s := by
    simpa using Real.volume_preimage_mul_left (by norm_num : (-1:ℝ) ≠ 0) s
  have he : (fun u : ℝ => -u) ⁻¹' s = Ico 0 t ∩ ((fun u : ℝ => -u) ⁻¹' E) := by
    ext x
    simp [s,mem_Ico,and_comm]
  change volume.real s = _
  rw [Measure.real,← hp]
  change volume.real ((fun u : ℝ => -u) ⁻¹' s) = _
  rw [he]
  apply measureReal_congr
  exact Ico_ae_eq_Ioc.inter (EventuallyEqSet.rfl)

lemma region_measurable (S : System) (d : ℝ) (x : ℝ × ℝ) (dir sign H V : ℝ) :
    MeasurableSet (region S d x dir sign H V) :=
  ((open_test S d dir sign H V).preimage
    (by fun_prop : Continuous fun t : ℝ => (x,t))).measurableSet

def physical (S : System) (d : ℝ) (x : ℝ × ℝ) (sign H V : ℝ) : Count :=
  clocked (region S d x 1 sign H V) (region_measurable _ _ _ _ _ _ _)

lemma physical.interval (S : System) (d : ℝ) (x : ℝ × ℝ) (sign H V : ℝ) (h : a ≤ b) :
    physical S d x sign H V b-physical S d x sign H V a =
      volume.real (Ioc a b ∩ {t | H < sign*(S.state d x t).1 ∧ |(S.state d x t).2| < V}) := by
  have hx := mass_step (region_measurable S d x 1 sign H V) h
  simp only [mass,region,one_mul] at hx
  simpa only [physical,clocked,mass,region,one_mul] using hx

lemma physical.future (S : System) (d : ℝ) (x : ℝ × ℝ) (sign H V : ℝ) (ht : 0 ≤ t) :
    physical S d x sign H V t = occupation (region S d x 1 sign H V) t := by
  change mass _ 0 t-mass _ t 0 = _
  rw [mass_zero _ ht,sub_zero]
  rfl

lemma physical.past (S : System) (d : ℝ) (x : ℝ × ℝ) (sign H V : ℝ) (ht : 0 ≤ t) :
    (physical S d x sign H V).back t = occupation (region S d x (-1) sign H V) t := by
  change -(mass _ 0 (-t)-mass _ (-t) 0) = _
  rw [mass_zero _ (neg_nonpos.mpr ht),zero_sub,neg_neg,
    mass_back]
  congr 1
  ext u
  simp [region]

lemma physical.pair (S : System) (d : ℝ) (x : ℝ × ℝ) (V : ℝ) (hH : 0 < H)
    (h : a ≤ b) :
    (physical S d x 1 H V b-physical S d x 1 H V a) +
    (physical S d x (-1) H V b-physical S d x (-1) H V a) ≤ b-a := by
  let E := region S d x 1 1 H V
  let G := region S d x 1 (-1) H V
  have hd : Disjoint (Ioc a b ∩ E) (Ioc a b ∩ G) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    linarith only [hH,ht.2.1,ht'.2.1]
  have hu := measureReal_mono (μ := volume)
    (union_subset (inter_subset_left (s := Ioc a b) (t := E)) (inter_subset_left (t := G)))
  rw [measureReal_union hd (measurableSet_Ioc.inter (region_measurable _ _ _ _ _ _ _))
      (measure_ne_top_of_subset inter_subset_left (by finiteness))
      (measure_ne_top_of_subset inter_subset_left (by finiteness)),
    volume_real_Ioc,max_eq_left (sub_nonneg.mpr h)] at hu
  rw [physical.interval _ _ _ _ _ _ h,physical.interval _ _ _ _ _ _ h]
  simpa only [E,G,region,one_mul] using hu

end ThreeBody.SitnikovSize.Twin.Segment

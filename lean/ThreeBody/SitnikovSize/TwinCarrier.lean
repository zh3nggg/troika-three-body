import ThreeBody.SitnikovSize.TwinProfile

/-!
A compact section carrying every pair of future and past itineraries, with
a full cylinder in each relative neighbourhood. The first flights can be
required arbitrarily long. No expansivity or forward continuity of a choice
of trajectories is used.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W : ℝ} {p q : Start} {m n : ℕ} {U : Set Start}

structure Carrier (S : System) where
  R : ℝ
  W : ℝ
  win : Window S R W
  Y : Set Start
  compact : IsCompact Y
  full : ∀ u : Seq, ∃ p ∈ Y, reads S R W p u
  patch : ∀ p ∈ Y, ∀ U ∈ 𝓝 p, ∃ t, carries S R W (Y ∩ U) t 0

lemma Carrier.nonempty (c : Carrier S) : c.Y.Nonempty := by
  obtain ⟨p,hp,_⟩ := c.full (fun _ => (0,0))
  exact ⟨p,hp⟩

theorem carrier (g : S.Gates) (H : S.Symmetric) (T : ℝ) :
    ∃ c : Carrier S, T < c.R - c.W ∧
      ∀ p ∈ c.Y, p.1.1 ∈ Icc g.α g.β ∧ c.W = g.β-g.α := by
  obtain ⟨w,hw,B,hB⟩ := exists_slow H
  obtain ⟨k,hk⟩ := g.prescribed_two_sided H
  obtain ⟨R₀,hR⟩ := window_exists H (sub_nonneg.mpr g.lt.le)
  let W := g.β-g.α
  obtain ⟨M,hM⟩ := exists_nat_gt (max (k:ℝ) (max R₀ (max T B + W)/(2*π)))
  have hkM : k ≤ M := by exact_mod_cast ((le_max_left _ _).trans hM.le)
  have he := (div_lt_iff₀ two_pi_pos).mp ((le_max_right _ _).trans_lt hM)
  obtain ⟨V⟩ := hR (2*π*M) (by linarith only [he,le_max_left R₀ (max T B + W)])
  have hlarge : max T B + W < 2*π*M := by
    linarith only [he,le_max_right R₀ (max T B + W)]
  let K := {p : Start | p.1 ∈ Icc g.α g.β ×ˢ Icc w (1/√S.m+1)}
  have hK : IsCompact K := isCompact_box hw
  have full (u : Seq) : ∃ p ∈ K, reads S (2*π*M) W p u := by
    obtain ⟨p,hp,ha,hb⟩ := both_realise g H hkM hk (fun n => (u n).1) (fun n => (u n).2)
    have h₀ : Fits S (2*π*M) W p (u 0).1 := ha 0
    have hl : w ≤ p.1.2 := by
      by_contra! h
      have hpos : 0 ≤ (2*π*M)*((u 0).1:ℝ) := by positivity
      linarith only [hpos,(hB p h.le).2,(abs_le.mp h₀.2).1,hlarge,le_max_right T B]
    exact ⟨p,⟨hp,hl,speed_le_of_returns h₀.1⟩,ha,hb⟩
  have hfull (u : Seq) : ∃ p ∈ support S (2*π*M) W K, reads S (2*π*M) W p u := by
    have hu : ∃ᶠ n in atTop, carries S (2*π*M) W K u n :=
      (Eventually.of_forall fun n => ⟨u,n,le_rfl,fun _ _ => rfl,fun v _ => full v⟩).frequently
    obtain ⟨p,⟨hp,_⟩,ht⟩ := in_support hK (Subset.refl _) hu
    exact ⟨p,hp,ht⟩
  refine ⟨⟨_,_,V,_,compact_support hK,hfull,fun _ hp _ hu => support_carries hK hp hu⟩,
    ?_,fun _ hp => ⟨hp.1.1,rfl⟩⟩
  change T < 2*π*M - W
  linarith only [hlarge,le_max_left T B]

def localProfiles (S : System) (Y : Set Start) (s : ℝ) :=
  ∀ p ∈ Y, ∀ U ∈ 𝓝 p, ∀ α ∈ Icc (0:ℝ) 1, ∀ β ∈ Icc (0:ℝ) 1,
    ENNReal.ofReal (2*s) ≤ dimH (Y ∩ U ∩ paired S α β)

theorem Carrier.profiles (c : Carrier S) :
    ∃ s ∈ Ioo (3/5:ℝ) 1, localProfiles S c.Y s := by
  obtain ⟨s,hs,hplans⟩ := plans c.win.A_ge
  refine ⟨s,hs,fun p hp U hu α hα β hβ => ?_⟩
  obtain ⟨F⟩ := hplans α hα
  obtain ⟨G⟩ := hplans (1-β) ⟨sub_nonneg.mpr hβ.2,sub_le_self _ hβ.1⟩
  rw [two_mul]
  exact patch_dimension c.win (by linarith only [hs.1] : 0 < s) hα hβ F G (c.patch p hp U hu)

/-- Every patch of the very same compact set in the physical plane supports
every pair of profiles, uniformly in the observation date. -/
def planeProfiles (S : System) (Y : Set Start) (s : ℝ) :=
  ∀ d : ℝ, ∀ U : Set (ℝ × ℝ), IsOpen U → (U ∩ S.stateAt d '' Y).Nonempty →
    ∀ α ∈ Icc (0:ℝ) 1, ∀ β ∈ Icc (0:ℝ) 1,
      ENNReal.ofReal (2*s) ≤ dimH ((S.stateAt d '' Y) ∩ U ∩ twoProfiles S d α β)

theorem plane_profiles (H : S.Symmetric) {Y : Set Start} {s : ℝ}
    (h : localProfiles S Y s) : planeProfiles S Y s := by
  rintro d V ho ⟨_,hv,p,hp,rfl⟩ α hα β hβ
  have hu := (ho.preimage (S.continuous_stateAt d)).mem_nhds hv
  refine (h p hp _ hu α hα β hβ).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
  rintro _ ⟨q,⟨⟨hy,hq⟩,hprof⟩,rfl⟩
  exact ⟨⟨mem_image_of_mem _ hy,hq⟩,paired_in_plane H d α β ⟨q,hprof,rfl⟩⟩

end ThreeBody.SitnikovSize.Twin

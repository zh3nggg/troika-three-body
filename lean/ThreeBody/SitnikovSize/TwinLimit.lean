import ThreeBody.SitnikovSize.TwinCarrier

/-!
Arbitrary prescribed finite stops at either or both ends. The limiting
flight is parabolic because returns with diverging duration exclude both
return and hyperbolic escape at the limit. All earlier flights stay finite.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W : ℝ} {p q : Start} {m n : ℕ} {U : Set Start}

lemma parabolic_limit (hR : 0 < R) {v : ℕ → Start} (hv : Tendsto v atTop (𝓝 p))
    {φ : ℕ → ℕ} (hm : StrictMono φ) (h : ∀ i, Fits S R W (v i) (φ i)) :
    p ∈ parabolicAt S 0 := by
  apply mem_parabolicAt_zero.mpr
  constructor
  · intro hr
    obtain ⟨N,hN⟩ := exists_nat_gt ((returnTime S.Z p + 1 + W)/R)
    rw [div_lt_iff₀ hR] at hN
    obtain ⟨i,hs,hh⟩ := ((hm.tendsto_atTop.eventually (eventually_ge_atTop N)).and
      (hv.eventually (S.launch.eventually_returnTime_lt hr (lt_add_one _)))).exists
    have hcast : (N:ℝ) ≤ φ i := by exact_mod_cast hs
    linarith only [hR,hN,(abs_le.mp (h i).2).1,hh.2,mul_le_mul_of_nonneg_right hcast hR.le]
  · intro he
    obtain ⟨i,hi⟩ := (hv.eventually (isOpen_hyperbolic.mem_nhds he)).exists
    exact hi.1 (h i).1

lemma prefix_limit {u : ℕ → ℕ} {v : ℕ → Start} (hv : Tendsto v atTop (𝓝 p))
    (hf : ∀ i, prefixFits S R W u m (v i)) : prefixFits S R W u m p := by
  induction m with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    have hprev : prefixFits S R W u m p :=
      ih (fun i j hj => hf i j (hj.trans m.lt_succ_self))
    have ht := (continuousAt_iterate_land (S := S) (p := p) (n := m)
      (fun i hi => (hprev i hi).1)).tendsto.comp hv
    have hr : Returns S.Z (S.land^[m] p) := by
      refine returns_of_tendsto ht (C := W + R * ((u m : ℝ) + 1)) ?_
      apply Eventually.of_forall
      intro i
      have hh := hf i m m.lt_succ_self
      exact ⟨hh.1,sub_le_iff_le_add.mp (abs_le.mp hh.2).2⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hl
    · have hrt := (S.launch.continuousAt_returnTime hr).tendsto.comp ht
      exact ⟨hr,le_of_tendsto (hrt.sub_const _).abs
        (Eventually.of_forall fun j => (hf j i i.lt_succ_self).2)⟩
    · exact hprev i hl

/-- At `some m` only the first m digits are read, then the motion escapes.
At `none` the full itinerary is read. -/
def outcome (S : System) (R W : ℝ) (p : Start) (u : ℕ → ℕ) : Option ℕ → Prop
  | none => Tracks S R W p u
  | some m => prefixFits S R W u m p ∧ p ∈ parabolicAt S m

def approx (u : ℕ → ℕ) (j : ℕ) : Option ℕ → ℕ → ℕ
  | none => u
  | some m => join u m (fun _ => j)

lemma outcome_limit (hR : 0 < R) {v : ℕ → Start} (hv : Tendsto v atTop (𝓝 p))
    {φ : ℕ → ℕ} (hm : StrictMono φ) {u : ℕ → ℕ} {a : Option ℕ}
    (h : ∀ i, Tracks S R W (v i) (approx u (φ i) a)) :
    outcome S R W p u a := by
  cases a with
  | none => exact Cross.tracks_limit hv (fun i => Eventually.of_forall fun j => h j i)
  | some m =>
    change ∀ i, Tracks S R W (v i) (join u m (fun _ => φ i)) at h
    have hh (i : ℕ) := split_track (u := u) (v := fun _ => φ i) (m := m) (h i)
    have hf : prefixFits S R W u m p := prefix_limit hv (fun i => (hh i).1)
    have ht : p ∈ through S m := fun i hi => (hf i hi).1
    exact ⟨hf,mem_parabolicAt_iff.mpr ⟨ht,parabolic_limit hR
      ((continuousAt_iterate_land ht).tendsto.comp hv) hm
      (fun i => (hh i).2 0)⟩⟩

def late (k : ℕ) (a : Option ℕ) := ∀ j ∈ a, k ≤ j

lemma approx_prefix {u : ℕ → ℕ} {a : Option ℕ} (h : late m a) {i : ℕ} (hi : i < m)
    (j : ℕ) : approx u j a i = u i := by
  cases a with
  | none => rfl
  | some n => exact ite_eq_left (hi.trans_le (h n rfl))

/-- The two cuts may be infinite or finite, independently. -/
def extensions (S : System) (R W : ℝ) (U : Set Start) (w : Seq) (k : ℕ) :=
  ∀ (u v : ℕ → ℕ), same (fun i => (u i,v i)) w k →
    ∀ a b, late k a → late k b →
      ∃ p ∈ U, outcome S R W p u a ∧ outcome S R W (rev p) v b

lemma close_codes (hR : 0 < R) (hu : IsCompact U) {w : Seq}
    (h : ∀ v, same v w m → ∃ p ∈ U, reads S R W p v) :
    extensions S R W U w m := by
  intro u v huv a b ha hb
  let z (j : ℕ) : Seq := fun i => (approx u j a i,approx v j b i)
  have he (j) : same (z j) w m := by
    intro i hi
    rw [← huv i hi]
    exact Prod.ext (approx_prefix ha hi _) (approx_prefix hb hi _)
  choose f hf ht using fun j => h (z j) (he j)
  obtain ⟨p,hp,φ,hφ,hpφ⟩ := hu.tendsto_subseq hf
  exact ⟨p,hp,outcome_limit hR hpφ hφ (fun i => (ht (φ i)).1),
    outcome_limit hR (continuous_rev.continuousAt.tendsto.comp hpφ) hφ
      (fun i => (ht (φ i)).2)⟩

theorem Carrier.global (c : Carrier S) : extensions S c.R c.W c.Y (fun _ => (0,0)) 0 :=
  close_codes c.win.R_pos c.compact (fun v _ => c.full v)

theorem Carrier.local (c : Carrier S) (hp : p ∈ c.Y) (hu : U ∈ 𝓝 p) :
    ∃ w k, extensions S c.R c.W (c.Y ∩ U) w k := by
  obtain ⟨V,hv,hc,hm⟩ := exists_mem_nhds_isClosed_subset hu
  obtain ⟨_,w,k,_,_,h⟩ := c.patch _ hp _ hv
  refine ⟨w,k,fun u v huv a b ha hb => ?_⟩
  obtain ⟨q,hq,h₁,h₂⟩ := close_codes c.win.R_pos (c.compact.inter_right hc) h
    u v huv a b ha hb
  exact ⟨q,⟨hq.1,hm hq.2⟩,h₁,h₂⟩

lemma late_some {k : ℕ} (hm : k ≤ m) : late k (some m) := by
  intro j hj
  exact (Option.some.inj (show some m = some j from hj)) ▸ hm

lemma late_none (k : ℕ) : late k none := by
  intro j hj
  cases hj

def stops (S : System) (U : Set Start) (k : ℕ) :=
  ∀ m ≥ k, ∀ n ≥ k, ∃ p ∈ U, p ∈ parabolicAt S m ∧ rev p ∈ parabolicAt S n

lemma extensions.stops {w : Seq} {k : ℕ} (h : extensions S R W U w k) :
    stops S U k := by
  intro m hm n hn
  obtain ⟨p,hp,h₁,h₂⟩ := h (fun i => (w i).1) (fun i => (w i).2) (fun _ _ => rfl)
    _ _ (late_some hm) (late_some hn)
  exact ⟨p,hp,h₁.2,h₂.2⟩

end ThreeBody.SitnikovSize.Twin

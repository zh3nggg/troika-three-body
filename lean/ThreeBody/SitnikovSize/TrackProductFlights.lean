import ThreeBody.SitnikovSize.TrackProductError

/-!
Physical time on an arbitrary coded tail. The prefix before digit zero
can consist of any finite number of returns, in either parity.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackProduct
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking TrackCost

structure Tail (S : System) (R W : ℝ) (p : Start) (r : ℕ) (i : ℕ → ℕ) : Prop where
  returns : ∀ j, Returns S.Z (S.land^[j] p)
  code : Tracks S R W (S.land^[r] p) i

def tick (S : System) (p : Start) (r n : ℕ) := arrival S p (n+r)

variable {S : System} {R W H V a b t T D : ℝ} {p : Start} {r : ℕ} {i : ℕ → ℕ}
    {F : Target}

lemma Tail.stamp (h : Tail S R W p r i) (n : ℕ) :
    0 ≤ tick S p r n := arrival_nonneg h.returns _

lemma Tail.mono (h : Tail S R W p r i) :
    Monotone (tick S p r) := fun _ _ h' => arrival_mono h.returns (Nat.add_le_add_right h' _)

lemma Tail.window (h : Tail S R W p r i) (w : Window S R W) (n : ℕ) :
    (i n:ℝ)+1 ≤ tick S p r (n+1)-tick S p r n ∧
    tick S p r (n+1)-tick S p r n ≤ (R+W)*((i n:ℝ)+1) := by
  have hh := duration w h.code n
  rw [arrival_step (fun k => (h.code k).1)] at hh
  rw [tick,tick,Nat.succ_add,arrival_step h.returns,Function.iterate_add_apply]
  constructor <;> linarith only [hh.1,hh.2]

lemma Tail.bracket (h : Tail S R W p r i) (w : Window S R W) (N : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ n ≥ N, tick S p r n ≤ T ∧ T < tick S p r (n+1) := by
  have hl (n : ℕ) : (n:ℝ) ≤ tick S p r n := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using h.stamp 0
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [ih,(h.window w n).1,Nat.cast_nonneg (α := ℝ) (i n)]
  filter_upwards [eventually_ge_atTop (tick S p r N)] with T ht
  have hex : ∃ n : ℕ, T < tick S p r (n+1) := by
    obtain ⟨j,hj⟩ := exists_nat_gt T
    exact ⟨j,hj.trans_le ((hl j).trans (h.mono (Nat.le_succ j)))⟩
  let n := Nat.find hex
  have hu : T < tick S p r (n+1) := Nat.find_spec hex
  have hn : N ≤ n := by
    by_contra! h'
    exact hu.not_ge ((h.mono h').trans ht)
  refine ⟨n,hn,?_,hu⟩
  by_cases hn' : 0 < n
  · have hh : ¬T < tick S p r (n-1+1) := Nat.find_min hex (show n-1 < n from by omega)
    rwa [Nat.sub_add_cancel hn',not_lt] at hh
  · exact (h.mono (show n ≤ N from by omega)).trans ht

lemma Tail.loss (h : Tail S R W p r i) (w : Window S R W) (hV : 0 < V) (n : ℕ) :
    (n:ℝ)*separation S H V ≤
      occupation (sector S p 1 H V ∪ sector S p (-1) H V)ᶜ (tick S p r n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact occ_nonneg _ _
  | succ n ih =>
    have hz : S.Z p (tick S p r n) = 0 := by
      have hh := Z_iterate h.returns (n+r) 0
      simpa only [tick,arrival,add_zero,Z_zero,mul_zero] using hh
    have hu : tick S p r n+separation S H V ≤ tick S p r (n+1) := by
      have hd := min_le_left (1:ℝ) (H/(V+1/S.m))
      unfold separation
      linarith only [hd,(h.window w n).1,Nat.cast_nonneg (α := ℝ) (i n)]
    have hh := occ_step (h.stamp n) (h.mono (Nat.le_succ n)) le_rfl hu
      (fun _ hx => no_sector hV hz hx)
    rw [Nat.cast_succ]
    linarith only [ih,hh]

lemma Tail.one_sign (h : Tail S R W p r i) (hH : 0 < H) (n : ℕ)
    (ht : t ≤ tick S p r (n+1)) :
    occupation (sector S p 1 H V) t ≤ occupation (sector S p 1 H V) (tick S p r n) ∨
    occupation (sector S p (-1) H V) t ≤ occupation (sector S p (-1) H V) (tick S p r n) := by
  by_contra! he
  obtain ⟨x,hx,hx'⟩ := find_event he.1
  obtain ⟨y,hy,hy'⟩ := find_event he.2
  rw [tick,Nat.succ_add] at ht
  obtain ⟨u,hu,hu'⟩ := sign_on_flight h.returns (n := n+r) (t := x)
    ⟨hx'.1,hx'.2.trans ht⟩
  obtain ⟨v,hv,hv'⟩ := sign_on_flight h.returns (n := n+r) (t := y)
    ⟨hy'.1,hy'.2.trans ht⟩
  rcases le_total 0 ((-1:ℝ)^(n+r)) with hn|hn
  · linarith only [hH,hy.1,hv',mul_nonneg hn hv]
  · linarith only [hH,hx.1,hu',mul_nonpos_of_nonpos_of_nonneg hn hu]

lemma Tail.part (h : Tail S R W p r i) (w : Window S R W) (hH : 0 < H)
    (hi : Interior F a b) (hD : 0 < D)
    (hp : 2*peak F (sector S p 1 H V) (sector S p (-1) H V) T+b ≤ a*D)
    (n : ℕ) (hl : tick S p r n ≤ t) (hu : t ≤ tick S p r (n+1)) (ht : t ≤ T) :
    t-tick S p r n ≤ D ∧
    (t-tick S p r n)*Real.log D ≤ D*(Real.log ((i n:ℝ)+1)+(R+W)) := by
  have hh := flight_product hi (h.stamp n) hl ht (h.one_sign (V := V) hH n hu)
  have he := le_of_mul_le_mul_left (hh.trans hp) hi.1.1
  refine ⟨he,piece_log (le_add_of_nonneg_left (Nat.cast_nonneg _)) hD
    (sub_nonneg.mpr hl) he ?_⟩
  exact (sub_le_sub_right hu _).trans (h.window w n).2

end ThreeBody.SitnikovSize.TrackProduct

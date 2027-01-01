import ThreeBody.SitnikovSize.ContinuumCluster
import ThreeBody.SitnikovSize.ContinuumClock
import ThreeBody.SitnikovSize.HistoryFamily

/-!
The target can be chosen entirely in a prescribed connected set. In
particular, bridges between successive visits create no extra limits,
even when the set fails to be path connected.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {f : ℝ → ℝ}

variable {F : ℝ → ℝ × ℝ} {a b : ℕ → ℕ → ℝ} {K : Set (ℝ × ℝ)}

lemma slow_components (h : slow F) :
    slow (fun t => (F t).1) ∧ slow (fun t => (F t).2) := by
  constructor
  · intro ε he
    filter_upwards [h ε he] with T ht
    intro t hh
    have hu := ht t hh
    rw [Prod.dist_eq] at hu
    exact (max_lt_iff.mp hu).1
  · intro ε he
    filter_upwards [h ε he] with T ht
    intro t hh
    have hu := ht t hh
    rw [Prod.dist_eq] at hu
    exact (max_lt_iff.mp hu).2

lemma slow.feasible (h : slow F) (hf : ∀ t, F t ∈ square) : feasible F := by
  obtain ⟨hl,hr⟩ := slow_components h
  exact ⟨hl.admissible (fun t => (hf t).1),hr.admissible (fun t => (hf t).2)⟩

theorem target_of_connected (hK : IsConnected K)
    (ha : ∀ i, Tendsto (a i) atTop atTop) (b : ℕ → ℕ → ℝ) :
    ∃ F : ℝ → ℝ × ℝ, (∀ t, F t ∈ K) ∧ slow F ∧ ∀ x ∈ K, visits F x a b := by
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK
  obtain ⟨w,hw,hv⟩ := slow_walk (X := K)
  obtain ⟨c⟩ := calendar ha b
  refine ⟨fun t => (w (c.stage t)).1,fun t => (w _).2,slow_calendar c hw,?_⟩
  intro x hx
  obtain ⟨j,hj,ht⟩ := hv ⟨x,hx⟩
  exact calendar_visits c hj ht

lemma coherent.near (h : coherent S Y F) (hp : p ∈ Y)
    (d : ℝ) (hH : 0 < H) (hV : 0 < V) (he : 0 < ε) :
    ∀ᶠ T in atTop, dist (pairShare S d (S.stateAt d p) H V T) (F T) < ε := by
  filter_upwards [h d _ hH _ hV _ he] with T ht
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_lt_iff.mpr ⟨(ht p hp).1.1,(ht p hp).2.1⟩

lemma exact_limits {g : ℝ → ℝ × ℝ} (hc : IsClosed K)
    (hf : ∀ t, F t ∈ K) (hv : ∀ x ∈ K, visits F x a b)
    (hab : ∀ i j, a i j ≤ b i j)
    (hg : ∀ ε > 0, ∀ᶠ T in atTop, dist (g T) (F T) < ε) : limits g = K := by
  ext x
  rw [mem_limits]
  constructor
  · intro hx
    rw [← hc.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨T,hT⟩ := eventually_atTop.mp (hg _ (half_pos he))
    obtain ⟨t,ht,hd⟩ := hx _ (half_pos he) T
    rw [dist_comm] at hd
    exact ⟨_,hf t,(dist_triangle _ (g t) _).trans_lt
      (by linarith only [hd,hT t ht])⟩
  · intro hx ε he T
    obtain ⟨φ,_,hφ⟩ := hv x hx
    obtain ⟨U,hU⟩ := eventually_atTop.mp (hg _ (half_pos he))
    obtain ⟨n,hn,ht,hu⟩ := ((hφ _ (half_pos he)).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)))).exists
    let t := a 0 (φ n)
    have hh := hn 0 (Nat.zero_le n) t ⟨le_rfl,hab _ _⟩
    exact ⟨t,ht.trans hh.1,(dist_triangle _ (F t) _).trans_lt
      (by linarith only [hU t (hu.trans hh.1),hh.2])⟩

theorem coherent.limits (hc : IsCompact K)
    (hf : ∀ t, F t ∈ K) (hv : ∀ x ∈ K, visits F x a b)
    (hab : ∀ i j, a i j ≤ b i j) (h : coherent S Y F) (hp : p ∈ Y)
    (d : ℝ) (hH : 0 < H) (hV : 0 < V) :
    limits (pairShare S d (S.stateAt d p) H V) = K :=
  exact_limits hc.isClosed hf hv hab (fun _ he => h.near hp d hH hV he)

end ThreeBody.SitnikovSize.Twin.Flex

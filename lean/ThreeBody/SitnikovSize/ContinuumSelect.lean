import ThreeBody.SitnikovSize.ContinuumLaw

/-!
One physical subsequence for all prescribed calendars and local compact
families. The nth test is uniform in the first n+1 of both, with a growing
range of dates and heights and a decreasing lower speed cutoff.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Flex
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W T s H V α β ε : ℝ} {p q : Start} {m n h N k i : ℕ}
  {Y U : Set Start} {θ : ℕ → ℝ} {u : ℕ → ℕ} {f : ℝ → ℝ}

variable {F : ℝ → ℝ × ℝ} {a b : ℕ → ℕ → ℝ} {C : ℕ → Set Start} {x : ℝ × ℝ}

def synchronizedAt (S : System) (C : ℕ → Set Start) (x : ℕ → ℝ × ℝ) (a b : ℕ → ℕ → ℝ) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, ∀ i ≤ n, ∀ j ≤ n, ∀ p ∈ C j,
    ∀ T ∈ Icc (a i (φ n)) (b i (φ n)), ∀ d : ℝ, |d| ≤ scale n →
    ∀ H > 0, H ≤ scale n → ∀ V ≥ tolerance n,
      reports S d (S.stateAt d p) 1 H V T (x n).1 (tolerance n) ∧
      reports S d (S.stateAt d p) (-1) H V T (x n).2 (tolerance n)

lemma diagonal {P : ℕ → ℕ → Prop} (hp : ∀ n k, ∃ m ≥ k, P n m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, P i (φ i) := by
  choose v hv hv' using hp
  let φ : ℕ → ℕ := Nat.rec (v 0 0) (fun n x => v (n+1) (x+1))
  refine ⟨φ,strictMono_nat_of_lt_succ (fun i => hv (i+1) (φ i+1)),?_⟩
  rintro (_|i)
  · exact hv' 0 0
  · exact hv' (i+1) (φ i+1)

def passes (S : System) (x : ℝ × ℝ) (p : Start) (n : ℕ) (T : ℝ) :=
  ∀ d : ℝ, |d| ≤ scale n → ∀ H > 0, H ≤ scale n → ∀ V ≥ tolerance n,
    reports S d (S.stateAt d p) 1 H V T x.1 (tolerance n) ∧
    reports S d (S.stateAt d p) (-1) H V T x.2 (tolerance n)

lemma coherent.passes (h : coherent S Y F) (n : ℕ) :
    ∀ᶠ T in atTop, ∀ p ∈ Y, ∀ x : ℝ × ℝ, dist (F T) x < tolerance n/4 →
      passes S x p n T := by
  have he := tolerance_pos n
  filter_upwards [h 0 _ (scale_pos n) _ he _ (by positivity : 0 < tolerance n/4),
    eventually_gt_atTop 0,eventually_gt_atTop (2*scale n/(tolerance n/2))] with T ht hT hd
  intro p hp x hx d hd' H hH hH' V hV
  have hl : 2*|d|/(tolerance n/2) < T := lt_of_le_of_lt (by gcongr) hd
  obtain ⟨h₁,h₂⟩ := ht p hp
  rw [dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at hx
  have aux {dir θ : ℝ} (h : reports S 0 (S.stateAt 0 p) dir (scale n) (tolerance n)
      T θ (tolerance n/4)) : tests S 0 (S.stateAt 0 p) dir (scale n) (tolerance n) T θ
      (tolerance n/4) :=
    ⟨by linarith only [(abs_lt.mp h.1).1],by linarith only [(abs_lt.mp h.2).1]⟩
  exact ⟨shift_reports p d (by norm_num) hT he hl
    (tests_close (aux h₁) hH hH' hV hT (by linarith only [hx.1])),
    shift_reports p d (by norm_num) hT he hl
    (tests_close (aux h₂) hH hH' hV hT (by linarith only [hx.2]))⟩

theorem uniform_indices (h : ∀ j, coherent S (C j) F) (x : ℕ → ℝ × ℝ)
    (hx : ∀ n, visits F (x n) a b) : synchronizedAt S C x a b := by
  have good (n k : ℕ) : ∃ m ≥ k, ∀ i ≤ n, ∀ j ≤ n, ∀ p ∈ C j,
      ∀ T ∈ Icc (a i m) (b i m), passes S (x n) p n T := by
    obtain ⟨φ,hφ,hv⟩ := hx n
    have hu : ∀ᶠ T in atTop, ∀ j ∈ Iic n, ∀ p ∈ C j, ∀ y : ℝ × ℝ,
        dist (F T) y < tolerance n/4 → passes S y p n T :=
      (eventually_all_finite (finite_Iic n)).mpr fun j _ => (h j).passes n
    obtain ⟨U,hU⟩ := eventually_atTop.mp hu
    have := tolerance_pos n
    obtain ⟨m,hm,ht,hmn,hmk⟩ := ((hv _ (by positivity : 0 < tolerance n/4)).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)).and
      ((eventually_ge_atTop n).and (eventually_ge_atTop k)))).exists
    refine ⟨φ m,hmk.trans (hφ.id_le _),?_⟩
    intro i hi j hj p hp T hT
    have hh := hm i (hi.trans hmn) T hT
    exact hU _ (ht.trans hh.1) j hj p hp (x n) hh.2
  exact diagonal good

end ThreeBody.SitnikovSize.Twin.Flex

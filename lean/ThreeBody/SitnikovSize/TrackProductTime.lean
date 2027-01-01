import ThreeBody.SitnikovSize.TrackProductFlights

/-!
The product bound holds at every late real observation time. For a
fixed bound on logarithmic digit averages the constant is uniform in
the code, the realization, the finite prefix and the target defect.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.TrackProduct
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour Tracking TrackCost

variable {S : System} {R W H V a b T D L : ℝ} {p : Start} {r : ℕ} {i : ℕ → ℕ}
    {F : Target}

lemma Tail.total (h : Tail S R W p r i) (w : Window S R W) (hH : 0 < H)
    (hi : Interior F a b) (hD : 0 < D)
    (hp : 2*peak F (sector S p 1 H V) (sector S p (-1) H V) T+b ≤ a*D)
    (n : ℕ) (hl : tick S p r n ≤ T) (hu : T ≤ tick S p r (n+1))
    (hL : load (digits i (n+1)) ≤ L*((n:ℝ)+1)) :
    T-tick S p r 0 ≤ D*((n:ℝ)+1) ∧
    (T-tick S p r 0)*Real.log D ≤ D*((L+(R+W))*((n:ℝ)+1)) := by
  have hh (k : ℕ) (hk : k ≤ n) :
      tick S p r k-tick S p r 0 ≤ D*k ∧
      (tick S p r k-tick S p r 0)*Real.log D ≤
        D*(load (digits i k)+(R+W)*k) := by
    induction k with
    | zero => simp [load]
    | succ k ih =>
      have h₁ := ih (Nat.le_of_succ_le hk)
      have h₂ := h.part w hH hi hD hp k (h.mono (Nat.le_succ k)) le_rfl ((h.mono hk).trans hl)
      rw [Nat.cast_succ,load_next]
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have h₁ := hh n le_rfl
  have h₂ := h.part w hH hi hD hp n hl hu le_rfl
  rw [load_next] at hL
  constructor
  · linarith only [h₁.1,h₂.1]
  · linarith only [h₁.2,h₂.2,mul_le_mul_of_nonneg_left hL hD.le]

def Product (F : Target) (E G : Set ℝ) (c a : ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop,
    c*a*(T*LogTrack.ell T) ≤ peak F E G T * occupation (E ∪ G)ᶜ T

theorem Tail.product (h : Tail S R W p r i) (w : Window S R W)
    (hH : 0 < H) (hV : 0 < V) (hL : 0 < L)
    (hc : ∀ᶠ n in atTop, load (digits i n) < L*n)
    (hi : Interior F a b) :
    Product F (sector S p 1 H V) (sector S p (-1) H V)
      (coefficient (separation S H V) L (R+W)) a := by
  let δ := separation S H V
  let E := sector S p 1 H V
  let G := sector S p (-1) H V
  have hδ := separation_pos S hH hV
  have hK := add_pos_of_pos_of_nonneg w.R_pos w.W_nonneg
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  obtain ⟨k,hk⟩ := exists_nat_gt (2*b/δ)
  have hk' : 2*b < (k:ℝ)*δ := (div_lt_iff₀ hδ).mp hk
  filter_upwards [h.bracket w (N+k+1),eventually_ge_atTop (2*tick S p r 0),
    eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
    with T hn h₀ ht ht'
  obtain ⟨n,hn,hl,hu⟩ := hn
  have hm : (n:ℝ)*δ ≤ occupation (E ∪ G)ᶜ T :=
    (h.loss w hV n).trans (occ_mono _ hl)
  have ht0 := zero_le_one.trans ht
  have he : occupation (E ∪ G)ᶜ T ≤ 2*peak F E G T := by
    exact (loss_le F (sectors_disjoint S p hH V) (sector_measurable _ _ _ _ _)
      (sector_measurable _ _ _ _ _) ht0).trans (mul_le_mul_of_nonneg_left
        (le_peak F E G ht0 le_rfl) (by norm_num))
  have hb : b ≤ peak F E G T := by
    have hh : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n from by omega)
    linarith only [hk',mul_le_mul_of_nonneg_right hh (show 0 ≤ δ from hδ.le),hm,he]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from by omega)
  apply product_bound ht ht' (show T ≤ 2*(T-tick S p r 0) by linarith only [h₀]) hK hL
    hδ (min_le_left _ _) hi.1 hb hn' hm he
  intro D hD hp
  apply h.total w hH hi hD hp n hl hu.le
  simpa only [Nat.cast_succ] using (hN (n+1) (by omega)).le

end ThreeBody.SitnikovSize.TrackProduct

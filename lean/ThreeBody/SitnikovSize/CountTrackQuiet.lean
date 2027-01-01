import ThreeBody.SitnikovSize.CountTrackOffset

/-!
A sufficiently late interval whose crossing count is constant lies
in a single flight. Its interior lies in a fixed signed far sector.
The parity convention includes every zero in the physical count.
-/
noncomputable section
namespace ThreeBody.SitnikovSize.CountTrack
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System Neighbour RareFlight

variable {S : System} {d V t : ℝ} {x : ℝ × ℝ} {p : Start}

lemma interior (hr : All S p) (H : ℝ) (hV : 0 < V) (n : ℕ)
    (hl : arrival S p n + discard S H V < t)
    (hu : t ≤ arrival S p (n+1) - discard S H V) :
    t ∈ sector S p ((-1:ℝ)^n) H V := by
  let r := t - arrival S p n
  have he : arrival S p n+r = t := by unfold r; ring
  rw [arrival_step hr] at hu
  obtain ⟨hz,hw⟩ := inside_flight (H := H) hV (hr n) (r := r)
    (by unfold r; linarith only [hl]) (by unfold r; linarith only [hu])
  have hj : S.Z p (arrival S p n+r) = (-1)^n * S.Z (S.land^[n] p) r := Z_iterate hr n r
  change H < (-1:ℝ)^n * S.Z p t ∧ |S.W p t| < V
  rw [← he,hj,velocity_iterate hr,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,
    one_pow,one_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact ⟨hz,hw⟩

lemma quiet (hx : x ∈ ThreeBody.Sitnikov.Oscillatory S.c d) :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ H : ℝ, ∀ V > 0, ∀ᶠ A : ℝ in atTop,
      ∀ B ≥ A, count S d x A = count S d x B →
        Ioc (A+discard S H V) (B-discard S H V) ⊆
          region S d x 1 (a*(-1)^count S d x A) H V := by
  obtain ⟨p,hp,rfl⟩ := positive_launch hx
  obtain ⟨z,hz⟩ := offset hp d
  have hr : All S p := hp.1
  refine ⟨(-1:ℝ)^(-z),by rw [neg_one_zpow_eq_ite]; split <;> simp,?_⟩
  intro H V hV
  let b := p.1.1-d
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hr.bracket 0)
  filter_upwards [eventually_ge_atTop (T+b),eventually_ge_atTop (0:ℝ)] with A hA hA'
  intro B hB hc
  obtain ⟨n,_,hn,hn'⟩ := hT (A-b) (by linarith only [hA])
  obtain ⟨m,_,hm,hm'⟩ := hT (B-b) (by linarith only [hA,hB])
  have ha := hz A n hA' (by change b+_ ≤ _; linarith only [hn])
    (by change _ < b+_; linarith only [hn'])
  have hb := hz B m (hA'.trans hB) (by change b+_ ≤ _; linarith only [hm])
    (by change _ < b+_; linarith only [hm'])
  have hidx : (count S d (S.stateAt d p) A:ℤ) = n+z := by exact_mod_cast ha
  have hnm : m = n := by
    rw [← hc] at hb
    exact_mod_cast (show (m:ℝ) = n by linarith only [ha,hb])
  subst m
  rw [← zpow_natCast,← zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),hidx,
    show -z+((n:ℤ)+z) = n by ring,zpow_natCast]
  intro t ht
  rw [forward_region]
  change A + _ < t ∧ t ≤ B - _ at ht
  have he : d-p.1.1+t = t-b := by unfold b; ring
  rw [he]
  exact interior hr H hV n (by linarith only [ht.1,hn]) (by linarith only [ht.2,hm'])

end ThreeBody.SitnikovSize.CountTrack

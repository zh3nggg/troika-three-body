import ThreeBody.SitnikovSize.TwinMixed
import ThreeBody.SitnikovBoundary.Exits

/-!
Physical phase plane. Positive ends are specified in physical coordinates
in both directions. Reversing a launch reverses the end, but not the speed.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour
open scoped ENNReal

variable {S : System} {R W : ℝ} {p q : Start} {m n : ℕ} {U : Set Start}

variable {d s α β σ τ : ℝ} {k : ℕ}

def terminal (S : System) (d dir σ : ℝ) : Set (ℝ × ℝ) :=
  {x | Tendsto (fun t => σ * (S.state d x (dir*t)).1) atTop atTop ∧
       Tendsto (fun t => (S.state d x (dir*t)).2) atTop (𝓝 0)}

def recurrentProfile (S : System) (d dir θ : ℝ) : Set (ℝ × ℝ) :=
  {x | (∀ R T, ∃ t, T ≤ t ∧ R < |(S.state d x (dir*t)).1|) ∧
       (∀ T, ∃ t, T ≤ t ∧ (S.state d x (dir*t)).1 = 0) ∧
       statistics S d x dir θ}

lemma parity_height (hp : p ∈ parabolicAt S m) :
    Tendsto (fun t => (-1:ℝ)^m * S.Z p t) atTop atTop := by
  rcases Nat.even_or_odd m with h | h
  · simp only [h.neg_one_pow,one_mul]
    exact mem_up_of_even hp.1 h
  · simp only [h.neg_one_pow,neg_one_mul]
    exact tendsto_neg_atBot_atTop.comp (mem_down_of_odd hp.1 h)

lemma future_terminal (d : ℝ) (hp : p ∈ parabolicAt S m) :
    S.stateAt d p ∈ terminal S d 1 ((-1)^m) := by
  have ht := tendsto_atTop_add_const_left _ (d-p.1.1) tendsto_id
  have hw : Tendsto (S.W p) atTop (𝓝 0) := zeroSpeed_of_parabolicAt hp
  simp only [terminal,mem_ofPred_eq,one_mul,shifted_state]
  exact ⟨(parity_height hp).comp ht,hw.comp ht⟩

lemma past_terminal (H : S.Symmetric) (d : ℝ) (hp : rev p ∈ parabolicAt S n) :
    S.stateAt d p ∈ terminal S d (-1) (-((-1)^n)) := by
  have ht := tendsto_atTop_add_const_left _ (p.1.1-d) tendsto_id
  have hw : Tendsto (S.W (rev p)) atTop (𝓝 0) := zeroSpeed_of_parabolicAt hp
  refine ⟨((parity_height hp).comp ht).congr fun t => ?_,(hw.comp ht).congr fun t => ?_⟩
  · simp only [Function.comp_apply,id_eq,shifted_state,(H.Z_rev p _).1,
      show d-p.1.1 + -1*t = -(p.1.1-d+t) by ring,neg_mul_neg]
  · simp only [Function.comp_apply,id_eq,shifted_state,(H.Z_rev p _).2,
      show d-p.1.1 + -1*t = -(p.1.1-d+t) by ring]

lemma future_profile (d : ℝ) (hp : p ∈ directed S α ∩ S.oscillatory) :
    S.stateAt d p ∈ recurrentProfile S d 1 α := by
  have hx : S.stateAt d p ∈ S.trace d {p} := Or.inl ⟨p,rfl,rfl⟩
  have hr := mem_Oscillatory_iff.mp
    ((mem_Oscillatory_of_trace hx).mpr hp.2)
  simp only [recurrentProfile,mem_ofPred_eq,one_mul]
  exact ⟨hr.1,hr.2,forward_statistics hp.1 d⟩

lemma past_profile (H : S.Symmetric) (d : ℝ)
    (hp : rev p ∈ directed S (1-β) ∩ S.oscillatory) :
    S.stateAt d p ∈ recurrentProfile S d (-1) β := by
  have hr := past_rev H (mem_oscillatory_iff.mp hp.2)
  refine ⟨fun R T => ?_,fun T => ?_,backward_statistics H hp.1 d⟩
  · obtain ⟨t,ht,hu⟩ := hr.1 R (T - (d-p.1.1))
    refine ⟨t + (d-p.1.1),by linarith,?_⟩
    rwa [shifted_state,show d-p.1.1 + -1*(t+(d-p.1.1)) = -t by ring]
  · obtain ⟨t,ht,hu⟩ := hr.2 (T - (d-p.1.1))
    refine ⟨t + (d-p.1.1),by linarith,?_⟩
    rwa [shifted_state,show d-p.1.1 + -1*(t+(d-p.1.1)) = -t by ring]

lemma choose_sign (k : ℕ) (hσ : σ ∈ ({1,-1} : Set ℝ)) :
    ∃ m ≥ k, (-1:ℝ)^m = σ := by
  rcases hσ with h|h
  · exact ⟨2*k,by omega,((even_two_mul k).neg_one_pow).trans (Eq.symm h)⟩
  · exact ⟨2*k+1,by omega,(show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow.trans (Eq.symm h)⟩

lemma choose_past (k : ℕ) (hτ : τ ∈ ({1,-1} : Set ℝ)) :
    ∃ n ≥ k, -((-1:ℝ)^n) = τ := by
  have hh : -τ ∈ ({1,-1} : Set ℝ) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hτ ⊢
    rcases hτ with rfl|rfl <;> simp
  obtain ⟨n,hn,he⟩ := choose_sign k hh
  exact ⟨n,hn,by rw [he,neg_neg]⟩

/-- All four choices of signs for double parabolic escape, both mixed families
and the double oscillatory family, in one and the same set of states. -/
def planeSpectrum (S : System) (d : ℝ) (X : Set (ℝ × ℝ)) (s : ℝ) :=
  (∀ σ ∈ ({1,-1} : Set ℝ), ∀ τ ∈ ({1,-1} : Set ℝ),
    (X ∩ terminal S d 1 σ ∩ terminal S d (-1) τ).Nonempty) ∧
  (∀ α ∈ Icc (0:ℝ) 1, ∀ τ ∈ ({1,-1} : Set ℝ),
    ENNReal.ofReal s ≤ dimH (X ∩ recurrentProfile S d 1 α ∩ terminal S d (-1) τ)) ∧
  (∀ σ ∈ ({1,-1} : Set ℝ), ∀ β ∈ Icc (0:ℝ) 1,
    ENNReal.ofReal s ≤ dimH (X ∩ terminal S d 1 σ ∩ recurrentProfile S d (-1) β)) ∧
  ∀ α ∈ Icc (0:ℝ) 1, ∀ β ∈ Icc (0:ℝ) 1,
    ENNReal.ofReal (2*s) ≤ dimH (X ∩ twoProfiles S d α β)

theorem spectrum.physical (h : spectrum S U s k) (H : S.Symmetric)
    {X : Set (ℝ × ℝ)} (hx : ∀ p ∈ U, S.stateAt d p ∈ X) :
    planeSpectrum S d X s := by
  refine ⟨fun σ hσ τ hτ => ?_,fun α hα τ hτ => ?_,fun σ hσ β hβ => ?_,
    fun α hα β hβ => ?_⟩
  · obtain ⟨m,hm,rfl⟩ := choose_sign k hσ
    obtain ⟨n,hn,rfl⟩ := choose_past k hτ
    obtain ⟨p,hp,h₁,h₂⟩ := h.1 m hm n hn
    exact ⟨_,⟨hx _ hp,future_terminal d h₁⟩,past_terminal H d h₂⟩
  · obtain ⟨n,hn,rfl⟩ := choose_past k hτ
    refine (h.2.1 α hα n hn).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
    rintro _ ⟨p,⟨hp,h₁,h₂⟩,rfl⟩
    exact ⟨⟨hx _ hp,future_profile d h₁⟩,past_terminal H d h₂⟩
  · obtain ⟨m,hm,rfl⟩ := choose_sign k hσ
    refine (h.2.2.1 m hm β hβ).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
    rintro _ ⟨p,⟨hp,h₁,h₂⟩,rfl⟩
    exact ⟨⟨hx _ hp,future_terminal d h₁⟩,past_profile H d h₂⟩
  · refine (h.2.2.2 α hα β hβ).trans ((dimH_stateAt S d _).trans (dimH_mono ?_))
    rintro _ ⟨p,⟨hp,hq⟩,rfl⟩
    exact ⟨hx _ hp,paired_in_plane H d α β ⟨p,hq,rfl⟩⟩

end ThreeBody.SitnikovSize.Twin

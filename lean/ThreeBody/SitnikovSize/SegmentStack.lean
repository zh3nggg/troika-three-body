import ThreeBody.SitnikovSize.SegmentCriterion

/-!
Arbitrarily long minimal obstructions. At each scale the m tiles ask
for zero, while their union asks for one tile's worth of time.
The obstruction has normalized value 1/(2m) at every scale.
-/

noncomputable section
namespace ThreeBody.SitnikovSize.Twin.Segment
open Real Set Filter Topology MeasureTheory ThreeBody ThreeBody.Sitnikov
open ThreeBody.Sitnikov.System ThreeBody.Sitnikov.EscapeStrata
open ThreeBody.SitnikovSize.Neighbour ThreeBody.SitnikovSize.Twin.Flex
open scoped ENNReal

namespace Tiles

variable {m n j i : ℕ} {R L : ℝ}

def left (m j : ℕ) (R : ℝ) := ((m:ℝ)+j)*R
def tile (m j : ℕ) (R : ℝ) : Request := ⟨left m j R,left m (j+1) R,0⟩
def whole (m : ℕ) (R : ℝ) : Request := ⟨left m 0 R,left m m R,1/m⟩
def stack (m : ℕ) : Schedule :=
  {p | ∃ n : ℕ, p = whole m (3^n) ∨ ∃ j < m, p = tile m j (3^n)}

lemma left_mono (m : ℕ) (hr : 0 < R) : StrictMono (fun j => left m j R) := by
  intro i j h
  exact mul_lt_mul_of_pos_right (add_lt_add_right (by exact_mod_cast h) _) hr

lemma tile_length (m j : ℕ) (R : ℝ) : (tile m j R).length = R := by
  simp only [Request.length,tile,left,Nat.cast_succ]; ring

lemma whole_length (m : ℕ) (R : ℝ) : (whole m R).length = m*R := by
  simp only [Request.length,whole,left,Nat.cast_zero]; ring

lemma tile_amount (m j : ℕ) (R : ℝ) : (tile m j R).amount = 0 := by
  simp [Request.amount,tile]

lemma whole_amount (hm : 0 < m) (R : ℝ) : (whole m R).amount = R := by
  rw [Request.amount,whole_length]
  change m*R*(1/(m:ℝ)) = R
  field_simp

lemma valid_stack (hm : 0 < m) : valid (stack m) := by
  rintro p ⟨n,rfl|⟨j,hj,rfl⟩⟩
  · rw [whole_length]
    exact ⟨by positivity,show (1:ℝ)/m ∈ Icc 0 1 from
      ⟨by positivity,div_le_self zero_le_one (by exact_mod_cast hm)⟩⟩
  · rw [tile_length]
    exact ⟨by positivity,show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩⟩

lemma proper_stack (hm : 0 < m) : proper (stack m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine fun L => ⟨2*m*L,?_⟩
  rintro p ⟨n,hpn⟩ hl
  have hr : (0:ℝ) < 3^n := by positivity
  have hu : p.reach ≤ 2*m*3^n := by
    have hh : ∀ i ≤ m, |left m i (3^n)| ≤ 2*m*3^n := by
      intro i hi
      unfold left
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith only [show (i:ℝ) ≤ m by exact_mod_cast hi]) hr.le
    rcases hpn with rfl|⟨j,hj,rfl⟩
    · exact max_le (hh 0 (Nat.zero_le _)) (hh m le_rfl)
    · exact max_le (hh j hj.le) (hh (j+1) hj)
  have he : L ≤ 3^n := le_of_mul_le_mul_left (hl.trans hu) (by positivity)
  rcases hpn with rfl|⟨j,hj,rfl⟩
  · rw [whole_length]
    exact he.trans (le_mul_of_one_le_left hr.le hm')
  · rw [tile_length]
    exact he

lemma route_tiles (m n : ℕ) (hn : L ≤ 3^n) (j : ℕ) (hj : j ≤ m) :
    Route (stack m) L (left m 0 (3^n)) (left m j (3^n)) 0 (j*3^n) := by
  induction j with
  | zero => rw [Nat.cast_zero,zero_mul]; exact Route.start
  | succ j ih =>
    have hh := (ih (by omega)).right (p := tile m j (3^n)) ⟨n,Or.inr ⟨j,hj,rfl⟩⟩
      (by rw [tile_length]; exact hn)
    rw [tile_amount,add_zero,tile_length] at hh
    rw [Nat.cast_succ,add_mul,one_mul]
    exact hh

lemma closed_route (hm : 0 < m) (n : ℕ) (hn : L ≤ 3^n) :
    Route (stack m) L (left m 0 (3^n)) (left m 0 (3^n)) (-(3^n)) (2*m*3^n) := by
  have hh := (route_tiles m n hn m le_rfl).left (p := whole m (3^n)) ⟨n,Or.inl rfl⟩
    (by rw [whole_length]; exact hn.trans (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast hm)))
  rw [whole_amount hm,zero_sub,whole_length] at hh
  rw [show 2*(m:ℝ)*3^n = m*3^n + m*3^n by ring]
  exact hh

def uniform (m : ℕ) (hm : 0 < m) : Count where
  val t := t/(2*m:ℝ)
  zero := by simp
  increment x y h := by
    have ht : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [← sub_div]
    exact ⟨div_nonneg (sub_nonneg.mpr h) (by positivity),
      div_le_self (sub_nonneg.mpr h) (by linarith)⟩

lemma upper (hm : 0 < m) (L : ℝ) :
    approximates (stack m) L (1/(2*m)) (uniform m hm) := by
  rintro p hp _
  have hl := (valid_stack hm _ hp).1
  change |p.b/(2*m:ℝ)-p.a/(2*m:ℝ)-p.amount| ≤ _
  rw [← sub_div,show p.b-p.a = p.length from rfl,Request.amount]
  obtain ⟨n,rfl|⟨j,hj,rfl⟩⟩ := hp
  · rw [show (whole m (3^n)).target = 1/(m:ℝ) from rfl]
    rw [show (whole m (3^n)).length/(2*m:ℝ)-(whole m (3^n)).length*(1/m) =
      -(1/(2*m:ℝ)*(whole m (3^n)).length) by ring,abs_neg,abs_of_pos (by positivity)]
  · rw [show (tile m j (3^n)).target = 0 from rfl,mul_zero,sub_zero,abs_of_pos (by positivity)]
    exact le_of_eq (by ring)

theorem stack_radius (hm : 0 < m) : radius (stack m) = 1/(2*m) := by
  have hv := valid_stack hm
  apply le_antisymm
  · exact (hv.radius_le 0).trans ((score_iff hv (by positivity)).mpr ⟨_,upper hm 0⟩)
  · apply le_csInf (range_nonempty _)
    rintro _ ⟨L,rfl⟩
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ) < 3)
    have h := le_csSup (hv.bdd L) (Or.inr ⟨_,_,_,closed_route hm _ hn.le,by positivity,rfl⟩)
    exact le_trans (le_of_eq (by field_simp)) h

end Tiles
end ThreeBody.SitnikovSize.Twin.Segment

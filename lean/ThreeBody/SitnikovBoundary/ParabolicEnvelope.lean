import ThreeBody.SitnikovBoundary.SitnikovEscape

/-!
# Sharp signed parabolic growth on the fixed-date boundary

The normalization is z(t)^3 / t^2, so the sharp constant is 9/2 in the
mass and period units of the Sitnikov equation. Its upper bound applies
to every oscillatory solution. Density of both parabolic ends forces the
extremal cluster values on one relatively residual subset of the boundary.
-/

open Set Filter Topology Real

noncomputable section

namespace ThreeBody.Sitnikov.EscapeStrata

open ThreeBody.Sitnikov.System

variable {S : System} {n m k : ℕ} {p q : Start}

variable {d : ℝ} {x : ℝ × ℝ}

/-- The coefficient of the scalar radial comparison law. -/
lemma cube_sqrt_sq {z : ℝ} (hz : 0 ≤ z) : (z * √z)^2 = z^3 := by
  rw [mul_pow, sq_sqrt hz]
  ring

lemma radial_sq (s : ℝ) : (3 / 2 * √2 * s)^2 = 9/2 * s^2 := by
  rw [mul_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- A rising part of a returning flight must still have negative
frozen energy, since nonnegative energy would prevent the return. -/
lemma flight_slope (hr : Returns S.Z p) {s : ℝ} (hs : s ∈ Ioo 0 (returnTime S.Z p)) :
    √(S.Z p s) * S.W p s ≤ √2 := by
  obtain ⟨_, _, hpos, hvel⟩ := S.launch.spec hr
  have hz := hpos s hs
  rcases le_or_gt (S.W p s) 0 with hw | hw
  · exact (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) hw).trans (sqrt_nonneg _)
  have he : energy (S.Z p) (S.W p) S.m s < 0 := by
    by_contra! h
    exact hvel.not_ge ((S.motion p).never_stops hz.le hw h _ hs.2.le).le
  have h₁ : S.W p s ^ 2 / 2 ≤ 1 / S.Z p s := by
    refine le_trans (sub_nonpos.mp he.le) (one_div_le_one_div_of_le hz ?_)
    exact le_sqrt_of_sq_le (le_add_of_nonneg_right S.m_pos.le)
  rw [div_le_div_iff₀ two_pos hz] at h₁
  apply le_sqrt_of_sq_le
  rw [mul_pow, sq_sqrt hz.le]
  linarith

theorem flight_envelope (hr : Returns S.Z p) {s : ℝ}
    (hs : s ∈ Ico 0 (returnTime S.Z p)) :
    |S.Z p s|^3 ≤ 9/2 * s^2 := by
  have hz : 0 ≤ S.Z p s := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, Z_zero]
    · exact ((S.launch.spec hr).2.2.1 s ⟨h, hs.2⟩).le
  have h := mono_of_deriv (f := fun t => 3 / 2 * √2 * t - S.Z p t * √(S.Z p t))
    (f' := fun t => 3 / 2 * √2 - 3 / 2 * (√(S.Z p t) * S.W p t)) hs.1
    (by have hc := (S.motion p).continuous_z; fun_prop) (fun t ht => ?_) (fun t ht => ?_)
  · simp only [Z_zero, mul_zero, zero_mul, sub_zero, sub_nonneg] at h
    rw [abs_of_nonneg hz, ← cube_sqrt_sq hz, ← radial_sq]
    exact pow_le_pow_left₀ (by positivity) h 2
  · have hpos := (S.launch.spec hr).2.2.1 t ⟨ht.1, ht.2.trans hs.2⟩
    have hdz := (S.motion p).dz t
    have hmul : S.Z p t * (S.W p t / (2 * √(S.Z p t))) = √(S.Z p t) * S.W p t / 2 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) two_ne_zero]
      have hsq := sq_sqrt hpos.le
      linear_combination -2 * S.W p t * hsq
    refine (((hasDerivAt_id t).const_mul (3 / 2 * √2)).sub
      (hdz.mul (hdz.sqrt hpos.ne'))).congr_deriv ?_
    rw [hmul]
    ring
  · linarith [flight_slope hr (s := t) ⟨ht.1, ht.2.trans hs.2⟩]

lemma launch_envelope (hr : ∀ i, Returns S.Z (S.land^[i] p)) {t : ℝ} (ht : 0 ≤ t) :
    |S.Z p t|^3 ≤ 9/2 * t^2 := by
  obtain ⟨n, _, ht₁, ht₂⟩ := exists_flight hr 0 (t := t) (by simpa using ht)
  rw [iterate_date (hr n)] at ht₂
  have hdate (i : ℕ) : p.1.1 ≤ (S.land^[i] p).1.1 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [iterate_date (hr i)]
      exact ih.trans (le_add_of_nonneg_right (S.launch.spec (hr i)).1.le)
  let s := t - ((S.land^[n] p).1.1 - p.1.1)
  have hs : s ∈ Ico 0 (returnTime S.Z (S.land^[n] p)) :=
    ⟨sub_nonneg.mpr ht₁, by unfold s; linarith⟩
  have he := abs_Z_after_iterate (n := n) (fun i _ => hr i) s
  rw [show (S.land^[n] p).1.1 - p.1.1 + s = t by unfold s; ring] at he
  rw [he]
  exact (flight_envelope (hr n) hs).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1
      (sub_le_self t (sub_nonneg.mpr (hdate n))) 2) (by norm_num))

/-- The two comparison inequalities squeeze the normalized height on
every genuinely parabolic terminal branch. -/
lemma terminal_envelope (hS : ∀ t, S.c t ≤ 1) (hp : p ∈ parabolicAt S 0) :
    Tendsto (fun s => S.Z p s ^ 3 / s^2) atTop (𝓝 (9/2)) := by
  have h := parabolic_of_mem hp
  have hratio : Tendsto (fun s => S.Z p s / (S.Z p s + 1)) atTop (𝓝 1) := by
    have hh := (tendsto_atTop_add_const_right _ 1 h.z_lim).const_div_atTop 1
    have ht : Tendsto (fun s => 1 - 1 / (S.Z p s + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hh
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have := h.z_pos hs
    field_simp
    ring
  have hlim : Tendsto (fun s => 9/2 * (S.Z p s / (S.Z p s + 1))^3) atTop (𝓝 (9/2)) := by
    simpa using (tendsto_const_nhds (x := (9/2 : ℝ))).mul (hratio.pow 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have hz := h.z_pos hs
    have h₁ := h.le_climb (fun _ => S.pos _) (fun _ => hS _) hs.le
    have h₂ : 9/2 * s^2 ≤ (S.Z p s + 1)^3 := by
      rw [← radial_sq, ← cube_sqrt_sq (by positivity : 0 ≤ S.Z p s + 1)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (pow_nonneg hz.le 3)]
  · filter_upwards [eventually_gt_atTop 0] with s hs
    apply (div_le_iff₀ (by positivity : 0 < s^2)).mpr
    rw [← radial_sq, ← cube_sqrt_sq (h.z_pos hs).le]
    exact pow_le_pow_left₀ (mul_nonneg (h.z_pos hs).le (sqrt_nonneg _))
      (h.climb_le S.m_pos (fun _ => S.lower _) hs.le) _

lemma shift_ratio (a : ℝ) :
    Tendsto (fun t : ℝ => (a+t)/t) atTop (𝓝 1) := by
  have h := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_div_atTop a
  have h' : Tendsto (fun t : ℝ => a/t+1) atTop (𝓝 1) := by
    simpa using h.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [add_div, div_self ht.ne']

lemma shift_scaled {z : ℝ → ℝ} {c : ℝ} (a : ℝ)
    (h : Tendsto (fun s => z s ^ 3 / s^2) atTop (𝓝 c)) :
    Tendsto (fun t => z (a+t) ^ 3 / t^2) atTop (𝓝 c) := by
  have hs := (date_shift _ a _).mpr h
  have ht := hs.mul ((shift_ratio a).pow 2)
  rw [one_pow, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (-a)] with t h₁
  have h₂ : a + t ≠ 0 := ne_of_gt (by linarith)
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ h₂)]

lemma abs_terminal_launch (hS : ∀ t, S.c t ≤ 1) (hp : p ∈ parabolicEscapes S) :
    Tendsto (fun t => |S.Z p t| ^ 3 / t^2) atTop (𝓝 (9/2)) := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hp
  obtain ⟨hr, hq⟩ := mem_parabolicAt_iff.mp hn
  let a := (S.land^[n] p).1.1 - p.1.1
  have h : Tendsto (fun s => |S.Z (S.land^[n] p) s| ^ 3 / s^2) atTop (𝓝 (9/2)) := by
    refine (terminal_envelope hS hq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [abs_of_pos ((parabolic_of_mem hq).z_pos hs)]
  refine (shift_scaled (z := fun s => |S.Z (S.land^[n] p) s|) (-a) h).congr fun t => ?_
  rw [← abs_Z_after_iterate hr]
  rw [show (S.land^[n] p).1.1 - p.1.1 + (-a + t) = t by unfold a; ring]

lemma abs_terminal_plane (hS : ∀ t, S.c t ≤ 1)
    (hx : x ∈ Escaping S.c d) (hv : x ∈ planeZeroSpeed S d) :
    Tendsto (fun t => |(S.state d x t).1| ^ 3 / t^2) atTop (𝓝 (9/2)) := by
  have hn : x ≠ 0 := fun h => zero_not_escaping S d (h ▸ hx)
  obtain ⟨p, hp⟩ := exists_trace_of_ne_zero S d hn
  have he : p ∈ S.escaping := by
    rw [mem_escaping_iff]
    apply (date_shift _ (d-p.1.1) _).mp
    simp_rw [abs_state_of_trace hp]
    exact mem_Escaping_iff.mp hx
  have hz : p ∈ zeroSpeed S := by
    have hh := hp
    rw [trace, image_singleton] at hh
    rcases hh with hh | hh
    · have h : x = S.stateAt d p := hh
      rw [← preimage_zeroSpeed S d]
      rw [Set.mem_preimage, ← h]
      exact hv
    · have h : -x = S.stateAt d p := hh
      rw [← preimage_zeroSpeed S d]
      rw [Set.mem_preimage, ← h]
      exact neg_zeroSpeed.mpr hv
  have he' : p ∈ parabolicEscapes S := by rw [parabolicEscapes_phys]; exact ⟨he,hz⟩
  refine (shift_scaled (z := fun t => |S.Z p t|) (d-p.1.1)
    (abs_terminal_launch hS he')).congr fun t => ?_
  rw [abs_state_of_trace hp]

/-- Signed cubic height divided by squared elapsed time. Only positive
times are used for statements about the normalization. -/
def scaledHeight (S : System) (d : ℝ) (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  (S.state d x t).1 ^ 3 / t^2

lemma upper_terminal (hS : ∀ t, S.c t ≤ 1) (hx : x ∈ planeUp S d ∩ planeZeroSpeed S d) :
    Tendsto (scaledHeight S d x) atTop (𝓝 (9/2)) := by
  have he : x ∈ Escaping S.c d := by rw [plane_escaping_eq S d]; exact Or.inl hx.1
  have ht : Tendsto (fun t => (S.state d x t).1) atTop atTop := hx.1
  refine (abs_terminal_plane hS he hx.2).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t h
  rw [abs_of_pos h]
  rfl

lemma lower_terminal (hS : ∀ t, S.c t ≤ 1) (hx : x ∈ planeDown S d ∩ planeZeroSpeed S d) :
    Tendsto (scaledHeight S d x) atTop (𝓝 (-(9/2))) := by
  have he : x ∈ Escaping S.c d := by rw [plane_escaping_eq S d]; exact Or.inr hx.1
  have ht : Tendsto (fun t => (S.state d x t).1) atTop atBot := hx.1
  refine (abs_terminal_plane hS he hx.2).neg.congr' ?_
  filter_upwards [ht.eventually (eventually_lt_atBot 0)] with t h
  rw [abs_of_neg h, scaledHeight]
  ring

lemma plane_envelope (hx : x ∈ Oscillatory S.c d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, |scaledHeight S d x t| < 9/2 + ε := by
  obtain ⟨p, hp⟩ := exists_start_of_Oscillatory hx
  have hr := ((mem_Oscillatory_of_trace hp).mp hx).1
  let a := d - p.1.1
  have ht : Tendsto (fun t => 9/2 * ((a+t)/t)^2) atTop (𝓝 (9/2)) := by
    simpa using (tendsto_const_nhds (x := (9/2 : ℝ))).mul ((shift_ratio a).pow 2)
  filter_upwards [eventually_gt_atTop (-a), eventually_gt_atTop 0,
    ht.eventually (gt_mem_nhds (by linarith : 9/2 < (9:ℝ)/2 + ε))] with t hs ht h
  refine lt_of_le_of_lt ?_ h
  rw [scaledHeight, abs_div, abs_pow, abs_of_nonneg (sq_nonneg t), ← abs_state_of_trace hp,
    div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (launch_envelope hr (by unfold a at hs; linarith)) (sq_nonneg _)

theorem scaled_cluster_bound (hx : x ∈ Oscillatory S.c d) :
    cluster (scaledHeight S d x) ⊆ Icc (-(9/2)) (9/2) := by
  intro c hc
  change -(9/2) ≤ c ∧ c ≤ 9/2
  rw [← abs_le]
  by_contra! h
  let ε := (|c| - 9/2)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨t, h₁, h₂⟩ := ((hc ε hε).and_eventually (plane_envelope hx hε)).exists
  have h₃ : |c| ≤ |scaledHeight S d x t| + |scaledHeight S d x t - c| := by
    simpa only [sub_sub_cancel] using abs_sub (scaledHeight S d x t) (scaledHeight S d x t - c)
  unfold ε at h₁ h₂
  linarith

/-- Relative density of true terminal orbits implies residual occurrence
of their limiting value for any observable continuous at fixed t > 0. -/
lemma residual_endpoint {Y : Type*} [TopologicalSpace Y] {X D : Set Y}
    {f : Y → ℝ → ℝ} {a : ℝ} (hc : ∀ t > 0, Continuous (fun x => f x t))
    (hd : closure D = X) (hlim : ∀ x ∈ D, Tendsto (f x) atTop (𝓝 a)) :
    ∀ᶠ x : X in residual X, a ∈ cluster (f x.1) := by
  let δ : ℕ → ℝ := fun i => ((i : ℝ)+1)⁻¹
  have hδ (i : ℕ) : 0 < δ i := by unfold δ; positivity
  have hr : ∀ᶠ x : X in residual X, ∀ i j : ℕ,
      ∃ t > (j : ℝ), |f x.1 t - a| < δ i := by
    refine eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j =>
      residual_of_dense_open ?_ ?_
    · refine isOpen_iff_mem_nhds.mpr ?_
      rintro x ⟨t, ht, h⟩
      have hct : Continuous (fun q : X => |f q.1 t - a|) :=
        (((hc t (lt_of_le_of_lt (by positivity) ht)).comp continuous_subtypeVal).sub continuous_const).abs
      filter_upwards [hct.continuousAt.eventually (gt_mem_nhds h)] with q hq using ⟨t, ht, hq⟩
    · intro p
      apply _root_.mem_closure_iff.mpr
      intro U hu hp
      obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp hu
      have hpd : p.1 ∈ closure D := by rw [hd]; exact p.2
      obtain ⟨q, hq, hqd⟩ := _root_.mem_closure_iff.mp hpd _ hw hp
      obtain ⟨t, ht, h⟩ := ((eventually_gt_atTop (j : ℝ)).and
        (Metric.tendsto_nhds.mp (hlim q hqd) _ (hδ i))).exists
      exact ⟨⟨q, by rw [← hd]; exact subset_closure hqd⟩, hq, t, ht,
        by simpa only [Real.dist_eq] using h⟩
  filter_upwards [hr] with x hx
  intro ε hε
  obtain ⟨i, hi⟩ := exists_nat_gt ε⁻¹
  have hε' : δ i < ε := (inv_lt_comm₀ (by positivity) hε).mpr (by linarith)
  refine frequently_atTop.mpr fun T => ?_
  obtain ⟨j, hj⟩ := exists_nat_gt T
  obtain ⟨t, ht, h⟩ := hx i j
  exact ⟨t, (hj.trans ht).le, h.trans hε'⟩

/-- Sharp normalized-height cluster interval and the two physical-time
statistics on the same dense residual set. -/
theorem kepler_envelope {e : ℝ} {E : ℝ → ℝ} (K : Kepler e E) :
    ∃ C > 0, ∀ d : ℝ,
      (∀ᶠ x : PlaneEdge K.system d in residual (PlaneEdge K.system d),
        planeHistoric K.system d C x.1 ∧
        cluster (scaledHeight K.system d x.1) = Icc (-(9/2)) (9/2)) ∧
      Dense {x : PlaneEdge K.system d | planeHistoric K.system d C x.1 ∧
        cluster (scaledHeight K.system d x.1) = Icc (-(9/2)) (9/2)} := by
  obtain ⟨g, _, _⟩ := K.exists_gates
  obtain ⟨C, hC, hstat⟩ := kepler_statistics K
  have hS (t : ℝ) : K.system.c t ≤ 1 := by
    refine (K.dist2_le t).trans ?_
    nlinarith [K.pos, K.lt_one]
  refine ⟨C, hC, fun d => ?_⟩
  have hcont (t : ℝ) (_ : 0 < t) : Continuous (fun x => scaledHeight K.system d x t) :=
    ((continuous_fst.comp (K.system.continuous_state_left d t)).pow 3).div_const _
  obtain ⟨hu, hl⟩ := plane_parabolic_frontiers g K.symmetric d
  have hr : ∀ᶠ x : PlaneEdge K.system d in residual (PlaneEdge K.system d),
      planeHistoric K.system d C x.1 ∧
      cluster (scaledHeight K.system d x.1) = Icc (-(9/2)) (9/2) := by
    filter_upwards [(hstat d (A := fun _ : Unit => univ)
      (fun _ => Set.infinite_univ) (fun _ => squareEnd)).1,
      residual_endpoint (f := scaledHeight K.system d) hcont hu (fun _ => upper_terminal hS),
      residual_endpoint (f := scaledHeight K.system d) hcont hl (fun _ => lower_terminal hS)]
      with x hx hp hm
    have hc : ContinuousOn (scaledHeight K.system d x.1) (Ioi 0) := by
      have hz := continuous_fst.comp (K.system.continuous_state_right d x.1)
      exact (hz.pow 3).continuousOn.div (continuous_id.pow 2).continuousOn
        fun t ht => pow_ne_zero _ (ne_of_gt ht)
    exact ⟨hx.1, subset_antisymm (scaled_cluster_bound hx.1.1) (cluster_interval hc hm hp)⟩
  let := plane_baire K.system d
  exact ⟨hr, dense_of_mem_residual hr⟩

end ThreeBody.Sitnikov.EscapeStrata

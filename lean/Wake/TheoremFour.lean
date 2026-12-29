-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Viscous

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### Energy and good cycles -/

/-- When the long-time means exist, the energy grows at most linearly. -/
theorem energy_linear (M : Motion) {power thrust rate : ℝ}
    (hpower : Tendsto (M.mean M.power) atTop (𝓝 power))
    (hthrust : Tendsto (fun N => M.meanLoad N 0) atTop (𝓝 thrust))
    (hrate : Tendsto (M.mean M.rate) atTop (𝓝 rate)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ‖M.velocity (N * M.period)‖ ^ 2 ≤ C * N := by
  have hτ := M.period_pos
  have hρ := M.density_pos
  have h1 : Tendsto (fun N : ℕ => M.mean M.power N - M.speed * M.meanLoad N 0 - M.mean M.rate N +
      (M.startEnergy + M.bodyEnergy) * ((N : ℝ) * M.period)⁻¹) atTop
      (𝓝 (power - M.speed * thrust - rate + (M.startEnergy + M.bodyEnergy) * 0)) :=
    ((hpower.sub (hthrust.const_mul _)).sub hrate).add ((travelled_inv M).const_mul _)
  obtain ⟨C, hC⟩ := h1.bddAbove_range
  refine ⟨2 * M.period / M.density * |C|, by positivity, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := mean_energy M hN
  have h3 := hC ⟨N, rfl⟩
  simp only at h3
  rw [div_eq_mul_inv (M.startEnergy + M.bodyEnergy)] at h2
  have h4 : ((N : ℝ) * M.period)⁻¹ * (M.density / 2 * ‖M.velocity (N * M.period)‖ ^ 2) ≤ |C| := by
    linarith [le_abs_self C]
  rw [inv_mul_le_iff₀ (by positivity)] at h4
  have h5 : ‖M.velocity (N * M.period)‖ ^ 2 =
      2 / M.density * (M.density / 2 * ‖M.velocity (N * M.period)‖ ^ 2) := by field_simp
  rw [h5]
  calc _ ≤ 2 / M.density * (N * M.period * |C|) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

theorem rate_interval (M : Motion) (m n : ℕ) :
    IntervalIntegrable M.rate volume (m * M.period) (n * M.period) := by
  have hτ := M.period_pos
  have h (k : ℕ) : IntervalIntegrable M.rate volume 0 (k * M.period) :=
    interval_of_local M.rate_integrable (by positivity)
  exact (h m).symm.trans (h n)

/-- The dissipation of one cycle. -/
def cycleLoss (M : Motion) (N : ℕ) : ℝ :=
  ∫ t in (((N : ℝ) - 1) * M.period)..(N * M.period), M.rate t

/-- When the mean dissipation is finite, infinitely many cycles have bounded dissipation. -/
theorem good_cycles (M : Motion) {rate : ℝ} (hrate : Tendsto (M.mean M.rate) atTop (𝓝 rate)) :
    ∃ C : ℝ, ∃ᶠ N : ℕ in atTop, 1 ≤ N ∧ cycleLoss M N ≤ C := by
  have hτ := M.period_pos
  refine ⟨(|rate| + 2) * M.period, fun hcon => ?_⟩
  have h1 : ∀ᶠ N : ℕ in atTop, M.mean M.rate N ≤ |rate| + 1 :=
    (hrate.eventually (gt_mem_nhds (show rate < |rate| + 1 by linarith [le_abs_self rate]))).mono
      fun N h => le_of_lt h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hcon.and h1)
  set P : ℕ → ℝ := fun N => ∫ t in (0 : ℝ)..(N * M.period), M.rate t with hP
  have hP0 : ∀ N, 0 ≤ P N := fun N =>
    intervalIntegral.integral_nonneg (by positivity) fun t _ => rate_nonneg M t
  set k := N₀ + 1 with hk
  have hstep (n : ℕ) : (n : ℝ) * ((|rate| + 2) * M.period) ≤ P (k + n) := by
    induction n with
    | zero => simpa using hP0 k
    | succ n ih =>
        have h2 := (hN₀ (k + n + 1) (by omega)).1
        rw [not_and] at h2
        have h3 := not_le.1 (h2 (by omega))
        have h4 : P (k + (n + 1)) = P (k + n) + cycleLoss M (k + n + 1) := by
          rw [cycleLoss, hP]
          have h5 : (((k + n + 1 : ℕ) : ℝ) - 1) * M.period = ((k + n : ℕ) : ℝ) * M.period := by
            push_cast; ring
          rw [h5]
          have := intervalIntegral.integral_add_adjacent_intervals (a := 0)
            (by simpa using rate_interval M 0 (k + n)) (rate_interval M (k + n) (k + n + 1))
          exact this.symm
        rw [h4]; push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((|rate| + 1) * k)
  have h5 := (hN₀ (k + n) (by omega)).2
  have hpos : (0 : ℝ) < ((k + n : ℕ) : ℝ) * M.period := by
    have : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + n)
    positivity
  rw [Motion.mean, inv_mul_le_iff₀ hpos] at h5
  have h6 := (hstep n).trans h5
  push_cast at h6
  have h7 : (n : ℝ) * (|rate| + 2) * M.period ≤ (k + n) * (|rate| + 1) * M.period := by linarith
  have h8 := le_of_mul_le_mul_right h7 hτ
  nlinarith

/-! ### The body during a cycle -/

/-- During the cycle that ends after `N` periods the body is close to its last position. -/
theorem body_ahead (M : Motion) : ∃ R : ℝ, 0 ≤ R ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ r ∈ Set.Icc (((N : ℝ) - 1) * M.period) (N * M.period), ∀ x ∈ closure (M.body r),
      M.travel N - R ≤ x 0 := by
  obtain ⟨R, hR⟩ := M.body_bounded
  have hτ := M.period_pos
  have hU := M.speed_nonneg
  refine ⟨M.speed * M.period + |R|, by positivity, fun N hN r hr => ?_⟩
  have hshift (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 M.period) :
      M.body (t + n * M.period) = shift (n * (M.speed * M.period)) '' M.body t := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
        have h1 : t + ((n + 1 : ℕ) : ℝ) * M.period = t + n * M.period + M.period := by
          push_cast; ring
        have h2 : 0 ≤ t + n * M.period := add_nonneg ht.1 (by positivity)
        rw [h1, M.body_periodic _ h2, ih, Set.image_image]
        refine Set.image_congr fun x _ => ?_
        rw [shift_shift]; congr 1; push_cast; ring
  have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
  have ht : r - ((N - 1 : ℕ) : ℝ) * M.period ∈ Set.Icc 0 M.period := by
    rw [hN1]; constructor
    · linarith [hr.1]
    · linarith [hr.2]
  have hb := hshift (N - 1) _ ht
  rw [sub_add_cancel] at hb
  have hsub : M.body r ⊆ {x | M.travel N - (M.speed * M.period + |R|) ≤ x 0} := by
    rw [hb]
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hR _ ht hx
    rw [mem_closedBall_zero_iff] at h1
    have h2 : |x 0| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0
    change _ ≤ shift _ x 0
    rw [shift_zero_coord, hN1, Motion.travel]
    have := (abs_le.1 (h2.trans (h1.trans (le_abs_self R)))).1
    linarith
  exact fun x hx => closure_minimal hsub (isClosed_le continuous_const (coord_continuous 0)) hx

/-! ### Theorem 4, first part -/

theorem captured_pairing (H : Hull) (M : Motion) {N : ℕ} (hN : 1 ≤ N) (q : Fin 4 → ℝ) :
    q ⬝ᵥ capturedForce H M N = -((N * M.period)⁻¹ * (M.density *
      ⟪moveFlow (offset H M N) (motionField (H.region' N hN 0) q),
        M.velocity (N * M.period)⟫_ℝ)) := by
  have h1 : H.fields N (offset H M N) = field (H.region N hN (offset H M N)) := H.fields_eq hN _
  have h2 : motionField (H.region N hN (offset H M N)) q =
      moveFlow (offset H M N) (motionField (H.region' N hN 0) q) := by
    refine motionField_move ?_ q
    change shift _ '' H.base N = shift _ '' (shift 0 '' H.base N)
    congr 1; ext x; simp
  rw [capturedForce, captured, h1, dotProduct_neg, dotProduct_smul, duality, ← h2, smul_eq_mul]
  rfl

/-- The pairing of the moved field with the velocity, compared with a test field. -/
theorem pairing_split (F u : Flow) (a : ℝ) {g : X → X} (hg : SolTest g) {κ E : ℝ} (hκ : 0 < κ)
    (hE : ∫ x, ‖F x - g x‖ ^ 2 ≤ E) :
    |⟪moveFlow a F, u⟫_ℝ| ≤ κ / 2 * ‖u‖ ^ 2 + (2 * κ)⁻¹ * E +
      |∫ x, ⟪u x, g (shift (-a) x)⟫_ℝ| := by
  have hgm : MemLp g 2 (volume : Measure X) := hg.memLp
  set G : Flow := hgm.toLp g with hG
  have h1 : ⟪moveFlow a F, u⟫_ℝ = ⟪moveFlow a (F - G), u⟫_ℝ + ⟪moveFlow a G, u⟫_ℝ := by
    rw [← inner_add_left, ← map_add, sub_add_cancel]
  have h2 : ⟪moveFlow a G, u⟫_ℝ = ∫ x, ⟪u x, g (shift (-a) x)⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [moveFlow_rep a G, ae_shift (-a) hgm.coeFn_toLp] with x h3 h4
    rw [h3, h4, real_inner_comm]
  have h3 : ‖F - G‖ ^ 2 ≤ E := by
    refine le_trans (le_of_eq ?_) hE
    rw [sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub F G, hgm.coeFn_toLp] with x h4 h5
    rw [h4, Pi.sub_apply, h5]
  have h4 : |⟪moveFlow a (F - G), u⟫_ℝ| ≤ κ / 2 * ‖u‖ ^ 2 + (2 * κ)⁻¹ * E := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map]
    have h5 : ‖F - G‖ * ‖u‖ ≤ κ / 2 * ‖u‖ ^ 2 + (2 * κ)⁻¹ * ‖F - G‖ ^ 2 := by
      have h6 : κ / 2 * ‖u‖ ^ 2 + (2 * κ)⁻¹ * ‖F - G‖ ^ 2 - ‖F - G‖ * ‖u‖ =
          (2 * κ)⁻¹ * (κ * ‖u‖ - ‖F - G‖) ^ 2 := by field_simp; ring
      have : 0 ≤ (2 * κ)⁻¹ * (κ * ‖u‖ - ‖F - G‖) ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2 * κ)⁻¹)
    linarith
  rw [h1, h2]
  exact (abs_add_le _ _).trans (add_le_add h4 le_rfl)

/-- On cycles of bounded dissipation the captured force is small. -/
theorem captured_small (H : Hull) (hH : H.Regular) (M : Motion) (hμ : 0 < M.viscosity)
    {lift : ℝ → Flow} {bound : ℝ} (hs : Lifting M lift bound) (hm : Momentum M) {C₁ C₂ : ℝ}
    (hC₂ : 0 ≤ C₂) (hE : ∀ N : ℕ, 1 ≤ N → ‖M.velocity (N * M.period)‖ ^ 2 ≤ C₂ * N)
    (q : Fin 4 → ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, cycleLoss M N ≤ C₁ → |q ⬝ᵥ capturedForce H M N| ≤ η := by
  have hτ := M.period_pos
  have hρ := M.density_pos
  set c := M.density / M.period with hc
  have hc0 : 0 < c := div_pos hρ hτ
  -- the three small parameters
  set κ := η / (4 * c * (C₂ + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨R, hR0, hbody⟩ := body_ahead M
  obtain ⟨m, B, V, C, hB0, hV0, htest⟩ := exists_test_fields hH q (sq_pos_of_pos hκ0) (R + 1)
  obtain ⟨K, hK⟩ := cycle_pairing hμ hs hm (C₁ := C₁) hB0 hV0 (by positivity : 0 < η / (4 * c))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (4 * c * ((2 * κ)⁻¹ * |C| + |K|) / η)
  filter_upwards [eventually_ge_atTop (max (max 2 m) N₁)] with N hN hgood
  have hN2 : 2 ≤ N := (le_max_left 2 m).trans ((le_max_left _ _).trans hN)
  have hmN : m ≤ N := (le_max_right 2 m).trans ((le_max_left _ _).trans hN)
  have hNN : (N₁ : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨g, hg, hgB, hgD, hgs, hgV, hgF⟩ := htest N hN2 hmN
  set a := offset H M N with ha
  have hgt : SolTest fun x => g (shift (-a) x) := hg.shift _
  have hts : tsupport (fun x => g (shift (-a) x)) = shift (-a) ⁻¹' tsupport g :=
    (tsupport_comp_eq_preimage g (shiftHomeo (-a)))
  have hpair := hK N (by omega) hgood _ hgt (fun x => hgB _)
    (fun i j x => by
      have : Strain.derivEntry (fun x => g (shift (-a) x)) i j x =
          Strain.derivEntry g i j (shift (-a) x) := by
        unfold Strain.derivEntry; rw [fderiv_comp_shift]
      rw [this]; exact hgD i j _)
    (by
      rw [hts, Measure.real, (shift_mp (-a)).measure_preimage
        (isClosed_tsupport g).measurableSet.nullMeasurableSet]
      exact hgV)
    (fun r hr => by
      rw [Set.disjoint_left]
      intro x hx hb
      rw [hts] at hx
      have h1 := hgs _ hx
      have h2 := hbody N (by omega) r hr x hb
      rw [shift_zero_coord, ha, offset] at h1
      linarith)
  have hsplit := pairing_split (motionField (H.region' N (by omega) 0) q)
    (M.velocity (N * M.period)) a hg hκ0 hgF
  rw [captured_pairing H M (by omega : 1 ≤ N), abs_neg, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < ((N : ℝ) * M.period)⁻¹), abs_of_pos hρ]
  have hu := hE N (by omega)
  have h1 : |⟪moveFlow a (motionField (H.region' N (by omega) 0) q),
      M.velocity (N * M.period)⟫_ℝ| ≤ κ * (C₂ + 1) * N + η / (4 * c) * N +
        ((2 * κ)⁻¹ * |C| + |K|) := by
    refine hsplit.trans ((add_le_add le_rfl hpair).trans ?_)
    have h2 : κ / 2 * ‖M.velocity (N * M.period)‖ ^ 2 ≤ κ / 2 * (C₂ * N) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    have h3 : (2 * κ)⁻¹ * (κ ^ 2 * N + C) = κ / 2 * N + (2 * κ)⁻¹ * C := by field_simp
    have h4 : (2 * κ)⁻¹ * C ≤ (2 * κ)⁻¹ * |C| :=
      mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity)
    rw [h3]
    have h5 : 0 ≤ κ * C₂ * N := by positivity
    have h6 : 0 ≤ κ * N := by positivity
    linarith [le_abs_self K]
  have h7 : 4 * c * ((2 * κ)⁻¹ * |C| + |K|) ≤ η * N := by
    have := (div_le_iff₀ hη).1 (hN₁.trans hNN); linarith
  have h8 : κ * (C₂ + 1) = η / (4 * c) := by rw [hκ]; field_simp
  calc _ ≤ ((N : ℝ) * M.period)⁻¹ * (M.density * (κ * (C₂ + 1) * N + η / (4 * c) * N +
        ((2 * κ)⁻¹ * |C| + |K|))) := by gcongr
    _ = (N : ℝ)⁻¹ * (c * (η / (4 * c) * N + η / (4 * c) * N + ((2 * κ)⁻¹ * |C| + |K|))) := by
        rw [h8, hc]; field_simp
    _ ≤ (N : ℝ)⁻¹ * (η * N) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h9 : c * (η / (4 * c) * N) = η * N / 4 := by field_simp
        have h10 : 0 ≤ η * N := by positivity
        nlinarith
    _ = η := by field_simp

/-- Theorem 4(i) for a flow with a lifting. -/
theorem captured_of_lifting (H : Hull) (hH : H.Regular) (M : Motion) (hμ : 0 < M.viscosity)
    {lift : ℝ → Flow} {bound : ℝ} (hs : Lifting M lift bound) (hm : Momentum M)
    {power thrust rate : ℝ} (hpower : Tendsto (M.mean M.power) atTop (𝓝 power))
    (hthrust : Tendsto (fun N => M.meanLoad N 0) atTop (𝓝 thrust))
    (hrate : Tendsto (M.mean M.rate) atTop (𝓝 rate)) :
    (∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun j => capturedForce H M (s j)) atTop (𝓝 0)) ∧
    (∀ F, Tendsto (capturedForce H M) atTop (𝓝 F) → F = 0 ∧
      Tendsto (fun N => (2 * growth H M)⁻¹ *
        form (massPerLength H M N) (capturedForce H M N)) atTop (𝓝 0)) ∧
    thrust * M.speed + rate ≤ power := by
  obtain ⟨C₂, hC₂, hE⟩ := energy_linear M hpower hthrust hrate
  obtain ⟨C₁, hC₁⟩ := good_cycles M hrate
  obtain ⟨s, hsm, hsg⟩ := extraction_of_frequently_atTop hC₁
  have hseq : Tendsto (fun j => capturedForce H M (s j)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    rw [Metric.tendsto_nhds]
    intro η hη
    have h1 := hsm.tendsto_atTop.eventually
      (captured_small H hH M hμ hs hm (C₁ := C₁) hC₂ hE (Pi.single i 1) (half_pos hη))
    filter_upwards [h1] with j hj
    have h2 := hj (hsg j).2
    rw [single_one_dotProduct] at h2
    rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
    linarith
  refine ⟨⟨s, hsm, hseq⟩, fun F hF => ?_, ?_⟩
  · have hF0 : F = 0 := tendsto_nhds_unique (hF.comp hsm.tendsto_atTop) hseq
    refine ⟨hF0, ?_⟩
    have h1 := (form_tendsto (H.toCell.density_posDef M.density_pos)
      (long_hulls H hH (ρ := M.density) (offset H M)) hF).const_mul (2 * growth H M)⁻¹
    have h2 : form (H.density M.density) F = 0 := by rw [hF0, form, zero_dotProduct]
    rw [h2, mul_zero] at h1
    exact h1
  · have h1 : Tendsto (fun N : ℕ => M.speed * M.meanLoad N 0 + M.mean M.rate N -
        (M.startEnergy + M.bodyEnergy) * ((N : ℝ) * M.period)⁻¹) atTop
        (𝓝 (M.speed * thrust + rate - (M.startEnergy + M.bodyEnergy) * 0)) :=
      ((hthrust.const_mul _).add hrate).sub ((travelled_inv M).const_mul _)
    have h2 := le_of_tendsto_of_tendsto h1 hpower (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have h3 := mean_energy M hN
      rw [div_eq_mul_inv (M.startEnergy + M.bodyEnergy)] at h3
      have h4 : 0 ≤ ((N : ℝ) * M.period)⁻¹ *
          (M.density / 2 * ‖M.velocity (N * M.period)‖ ^ 2) := by
        have := M.period_pos; have := M.density_pos; positivity
      linarith)
    linarith

/-- **Theorem 4(i).** Let the viscosity be positive, let the flow satisfy the no-slip condition
and the weak momentum equation, and let the shape of the hull satisfy the assumptions of Section
2. If the long-time means of power, thrust and dissipation exist and are finite, then the captured
force tends to zero along a sequence of periods. Whenever it has a limit, the limit is zero and
the wake-energy term tends to zero. The mean power is at least the thrust power plus the mean
dissipation. No hypothesis is made on the support of the vorticity. -/
theorem viscous_captured (H : Hull) (hH : H.Regular) (M : Motion) (hμ : 0 < M.viscosity)
    {v : ℝ → X → X} (hs : NoSlip M v) (hm : Momentum M)
    {power thrust rate : ℝ} (hpower : Tendsto (M.mean M.power) atTop (𝓝 power))
    (hthrust : Tendsto (fun N => M.meanLoad N 0) atTop (𝓝 thrust))
    (hrate : Tendsto (M.mean M.rate) atTop (𝓝 rate)) :
    (∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun j => capturedForce H M (s j)) atTop (𝓝 0)) ∧
    (∀ F, Tendsto (capturedForce H M) atTop (𝓝 F) → F = 0 ∧
      Tendsto (fun N => (2 * growth H M)⁻¹ *
        form (massPerLength H M N) (capturedForce H M N)) atTop (𝓝 0)) ∧
    thrust * M.speed + rate ≤ power := by
  obtain ⟨bound, hl, _⟩ := hs.lifting
  have hr : Tendsto ((M.join v).mean (M.join v).rate) atTop (𝓝 rate) := by
    rw [regrade_rate]; exact hrate
  exact captured_of_lifting H hH (M.join v) hμ hl (hm.regrade (joined_same M v)) hpower hthrust hr

/-- **Theorem 4(ii).** In the setting of part (i), let the vorticity lie in the closed hull at the
ends of all periods from the second on, let the flow obey the impulse balance, and let the mean
load have a nonzero limit. Then the mean power and the mean dissipation do not both have finite
limits. Cited input: `ExteriorTheory`. -/
theorem viscous_incompatible (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    (hμ : 0 < M.viscosity) {v : ℝ → X → X} (hs : NoSlip M v) (hm : Momentum M)
    {P : ℕ → Fin 4 → ℝ}
    (hP : M.ImpulseBalance P) (hc : ∀ N, 2 ≤ N → Confined H M N) {F : Fin 4 → ℝ}
    (hF : Tendsto M.meanLoad atTop (𝓝 F)) (hF0 : F ≠ 0) :
    ¬ ∃ power rate : ℝ, Tendsto (M.mean M.power) atTop (𝓝 power) ∧
      Tendsto (M.mean M.rate) atTop (𝓝 rate) := by
  rintro ⟨power, rate, hpower, hrate⟩
  exact hF0 ((viscous_captured H hH M hμ hs hm hpower (tendsto_pi_nhds.1 hF 0) hrate).2.1 F
    (confined_limit H hH hE M hP hc hF)).1

end Wake
end

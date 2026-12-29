-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.TestFields
public import Wake.TheoremsOneToThree
public import Wake.NoSlip

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### Pointwise inequalities -/

theorem first_power {δ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) : a ≤ δ + δ⁻¹ ^ 5 * a ^ 6 := by
  by_cases h : a ≤ δ
  · linarith [show 0 ≤ δ⁻¹ ^ 5 * a ^ 6 by positivity]
  · have h1 : 1 ≤ δ⁻¹ * a := by
      rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith [not_le.1 h]
    have h2 : 1 ≤ (δ⁻¹ * a) ^ 5 := one_le_pow₀ h1
    calc a ≤ (δ⁻¹ * a) ^ 5 * a := le_mul_of_one_le_left ha h2
      _ = δ⁻¹ ^ 5 * a ^ 6 := by ring
      _ ≤ _ := by linarith

theorem second_power {δ a : ℝ} (hδ : 0 < δ) : a ^ 2 ≤ δ + δ⁻¹ ^ 2 * a ^ 6 := by
  by_cases h : a ^ 2 ≤ δ
  · linarith [show 0 ≤ δ⁻¹ ^ 2 * a ^ 6 by positivity]
  · have h1 : 1 ≤ δ⁻¹ * a ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith [not_le.1 h]
    have h2 : 1 ≤ (δ⁻¹ * a ^ 2) ^ 2 := one_le_pow₀ h1
    calc a ^ 2 ≤ (δ⁻¹ * a ^ 2) ^ 2 * a ^ 2 := le_mul_of_one_le_left (sq_nonneg a) h2
      _ = δ⁻¹ ^ 2 * a ^ 6 := by ring
      _ ≤ _ := by linarith

theorem abs_square {δ a : ℝ} (hδ : 0 < δ) : |a| ≤ δ + δ⁻¹ * a ^ 2 := by
  have h : δ⁻¹ * a ^ 2 - |a| + δ = δ⁻¹ * ((|a| - δ / 2) ^ 2 + 3 / 4 * δ ^ 2) := by
    rw [← sq_abs a]; field_simp; ring
  have : 0 ≤ δ⁻¹ * ((|a| - δ / 2) ^ 2 + 3 / 4 * δ ^ 2) := by positivity
  linarith

/-! ### Integrals over the support of a test field -/

variable {u : Flow} {S : Set X}

theorem six_integrable (h6 : MemLp u 6 (volume : Measure X)) :
    Integrable (fun x => ‖u x‖ ^ 6) (volume : Measure X) := by
  have := h6.integrable_norm_pow (by norm_num)
  simpa using this

/-- The cube of the cube root. -/
theorem six_cube : ((∫ x, ‖u x‖ ^ 6) ^ (1 / 3 : ℝ)) ^ 3 = ∫ x, ‖u x‖ ^ 6 := by
  have h0 : 0 ≤ ∫ x, ‖u x‖ ^ 6 := integral_nonneg fun x => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num

theorem first_moment (_hS : MeasurableSet S) (hSv : volume S ≠ ⊤)
    (h6 : MemLp u 6 (volume : Measure X)) {A δ : ℝ}
    (hA : (∫ x, ‖u x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ A) (hδ : 0 < δ) :
    ∫ x in S, ‖u x‖ ≤ δ * (volume : Measure X).real S + δ⁻¹ ^ 5 * A ^ 3 := by
  have hi := six_integrable h6
  have h0 : 0 ≤ (∫ x, ‖u x‖ ^ 6) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (integral_nonneg fun x => by
    positivity) _
  have hc : IntegrableOn (fun _ : X => δ) S volume := integrableOn_const hSv
  have hsum : IntegrableOn (fun x => δ + δ⁻¹ ^ 5 * ‖u x‖ ^ 6) S volume :=
    hc.add (hi.integrableOn.const_mul _)
  calc ∫ x in S, ‖u x‖ ≤ ∫ x in S, (δ + δ⁻¹ ^ 5 * ‖u x‖ ^ 6) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
          hsum (Eventually.of_forall fun x => first_power hδ (norm_nonneg _))
    _ = δ * (volume : Measure X).real S + δ⁻¹ ^ 5 * ∫ x in S, ‖u x‖ ^ 6 := by
        rw [integral_add hc (hi.integrableOn.const_mul _), integral_const_mul, setIntegral_const,
          smul_eq_mul]; ring
    _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (setIntegral_le_integral hi (Eventually.of_forall fun x => by positivity)).trans ?_
        rw [← six_cube]
        exact pow_le_pow_left₀ h0 hA 3

theorem second_moment (_hS : MeasurableSet S) (hSv : volume S ≠ ⊤)
    (h6 : MemLp u 6 (volume : Measure X)) {A δ : ℝ}
    (hA : (∫ x, ‖u x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ A) (hδ : 0 < δ) :
    ∫ x in S, ‖u x‖ ^ 2 ≤ (δ * (volume : Measure X).real S + δ⁻¹ ^ 2) * (A + 1) := by
  have hi := six_integrable h6
  have h0 : 0 ≤ (∫ x, ‖u x‖ ^ 6) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (integral_nonneg fun x => by
    positivity) _
  have hA0 : 0 ≤ A := h0.trans hA
  have hδ' : 0 < δ * (A + 1) := by positivity
  have hc : IntegrableOn (fun _ : X => δ * (A + 1)) S volume := integrableOn_const hSv
  have hsum : IntegrableOn (fun x => δ * (A + 1) + (δ * (A + 1))⁻¹ ^ 2 * ‖u x‖ ^ 6) S volume :=
    hc.add (hi.integrableOn.const_mul _)
  calc ∫ x in S, ‖u x‖ ^ 2 ≤ ∫ x in S, (δ * (A + 1) + (δ * (A + 1))⁻¹ ^ 2 * ‖u x‖ ^ 6) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
          hsum (Eventually.of_forall fun x => second_power hδ')
    _ = δ * (A + 1) * (volume : Measure X).real S +
          (δ * (A + 1))⁻¹ ^ 2 * ∫ x in S, ‖u x‖ ^ 6 := by
        rw [integral_add hc (hi.integrableOn.const_mul _),
          integral_const_mul ((δ * (A + 1))⁻¹ ^ 2), setIntegral_const,
          smul_eq_mul]; ring
    _ ≤ δ * (A + 1) * (volume : Measure X).real S + (δ * (A + 1))⁻¹ ^ 2 * (A + 1) ^ 3 := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (setIntegral_le_integral hi (Eventually.of_forall fun x => by positivity)).trans ?_
        rw [← six_cube]
        exact pow_le_pow_left₀ h0 (hA.trans (by linarith)) 3
    _ = _ := by field_simp

theorem convection_bound {g : X → X} {B : ℝ}
    (hB : ∀ i j x, |Strain.derivEntry g i j x| ≤ B) :
    |∑ i, ∑ j, ∫ x, u x i * u x j * Strain.derivEntry g i j x| ≤
      9 * (B * ∫ x in tsupport g, ‖u x‖ ^ 2) := by
  have hSm : MeasurableSet (tsupport g) := (isClosed_tsupport g).measurableSet
  have hi : Integrable (fun x => ‖u x‖ ^ 2) (volume : Measure X) :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  have h (i j : Axis) : |∫ x, u x i * u x j * Strain.derivEntry g i j x| ≤
      B * ∫ x in tsupport g, ‖u x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_indicator hSm, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hi.const_mul B).indicator hSm)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport g
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |u x i| ≤ ‖u x‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
      have h2 : |u x j| ≤ ‖u x‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ j
      have h3 : |u x i| * |u x j| ≤ ‖u x‖ ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      calc _ ≤ ‖u x‖ ^ 2 * B := mul_le_mul h3 (hB i j x) (abs_nonneg _) (sq_nonneg _)
        _ = _ := mul_comm _ _
    · rw [Set.indicator_of_notMem hx, deriv_off_support i j hx, mul_zero, norm_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_nine]
  exact Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => h i j)

theorem viscous_bound {G : Strain.DerivTensor} {g : X → X} {B δ : ℝ} (hB0 : 0 ≤ B)
    (hSv : volume (tsupport g) ≠ ⊤) (hδ : 0 < δ)
    (hB : ∀ i j x, |Strain.derivEntry g i j x| ≤ B) :
    |∑ i, ∑ j, ∫ x, G i j x * Strain.derivEntry g i j x| ≤
      9 * (B * (δ * (volume : Measure X).real (tsupport g))) +
        B * δ⁻¹ * ∑ i, ∑ j, ∫ x in tsupport g, G i j x ^ 2 := by
  have hSm : MeasurableSet (tsupport g) := (isClosed_tsupport g).measurableSet
  have hc : IntegrableOn (fun _ : X => δ) (tsupport g) volume := integrableOn_const hSv
  have h (i j : Axis) : |∫ x, G i j x * Strain.derivEntry g i j x| ≤
      B * (δ * (volume : Measure X).real (tsupport g)) +
        B * δ⁻¹ * ∫ x in tsupport g, G i j x ^ 2 := by
    have hi := scalar_sq_integrable (G i j)
    have he : B * (δ * (volume : Measure X).real (tsupport g)) +
        B * δ⁻¹ * ∫ x in tsupport g, G i j x ^ 2 =
        ∫ x in tsupport g, B * (δ + δ⁻¹ * G i j x ^ 2) := by
      rw [integral_const_mul, integral_add hc (hi.integrableOn.const_mul _), integral_const_mul,
        setIntegral_const, smul_eq_mul]; ring
    rw [he, ← integral_indicator hSm, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_indicator_iff hSm).2
      ((hc.add (hi.integrableOn.const_mul _)).const_mul B)) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport g
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul (hB i j x) (abs_square hδ) (abs_nonneg _) hB0
    · rw [Set.indicator_of_notMem hx, deriv_off_support i j hx, mul_zero, norm_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_nine, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => h i j

/-! ### Dissipation and strain -/

/-- The strain in the fluid. -/
theorem rate_eq (M : Motion) (t : ℝ) : M.rate t = 2 * M.viscosity *
    ∑ i, ∑ j, ∫ x in (M.body t)ᶜ, (Strain.symPart (M.gradient t) i j x) ^ 2 := rfl

theorem fluid_strain (M : Motion) (hμ : 0 < M.viscosity) (t : ℝ) :
    ∑ i, ∑ j, ∫ x in (M.body t)ᶜ, (Strain.symPart (M.gradient t) i j x) ^ 2 =
      M.rate t / (2 * M.viscosity) := by
  rw [rate_eq]; field_simp

theorem rate_nonneg (M : Motion) (t : ℝ) : 0 ≤ M.rate t := by
  rw [rate_eq]
  exact mul_nonneg (mul_nonneg zero_le_two M.viscosity_nonneg)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _)

theorem full_strain (M : Motion) (hμ : 0 < M.viscosity) {bound : ℝ} {t : ℝ}
    (h : (∑ i, ∑ j, ∫ x in M.body t, (Strain.symPart (M.gradient t) i j x) ^ 2) ≤ bound) :
    ∑ i, ∑ j, ‖Strain.symPart (M.gradient t) i j‖ ^ 2 ≤
      M.rate t / (2 * M.viscosity) + bound := by
  rw [← fluid_strain M hμ]
  have he : ∑ i, ∑ j, ‖Strain.symPart (M.gradient t) i j‖ ^ 2 =
      (∑ i, ∑ j, ∫ x in (M.body t)ᶜ, (Strain.symPart (M.gradient t) i j x) ^ 2) +
        ∑ i, ∑ j, ∫ x in M.body t, (Strain.symPart (M.gradient t) i j x) ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [scalar_norm_sq, add_comm, integral_add_compl (M.body_measurable t)
      (scalar_sq_integrable _)]
  linarith

theorem Lifting.bound_nonneg {M : Motion} {lift : ℝ → Flow} {bound : ℝ}
    (hs : Lifting M lift bound) : 0 ≤ bound :=
  (integral_nonneg fun _ => sq_nonneg _).trans (hs.interior 0 le_rfl)

/-! ### The momentum equation on one cycle -/

/-- A test field that stays in the fluid during a cycle of bounded dissipation sees less than
any multiple of its volume of the velocity at the end of the cycle. -/
theorem cycle_pairing {M : Motion} (hμ : 0 < M.viscosity) {lift : ℝ → Flow} {bound : ℝ}
    (hs : Lifting M lift bound) (hm : Momentum M) {C₁ B V : ℝ} (hB0 : 0 ≤ B) (hV : 0 ≤ V)
    {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      (∫ t in (((N : ℝ) - 1) * M.period)..(N * M.period), M.rate t) ≤ C₁ →
      ∀ g : X → X, SolTest g → (∀ x, ‖g x‖ ≤ B) →
        (∀ i j x, |Strain.derivEntry g i j x| ≤ B) →
        (volume : Measure X).real (tsupport g) ≤ V * N →
        (∀ r ∈ Set.Icc (((N : ℝ) - 1) * M.period) (N * M.period),
          Disjoint (tsupport g) (closure (M.body r))) →
        |∫ x, ⟪M.velocity (N * M.period) x, g x⟫_ℝ| ≤ η * N + K := by
  obtain ⟨Cs, hCs, hsob⟩ := sobolev_six
  have hb0 := hs.bound_nonneg
  have hτ := M.period_pos
  set ν := M.viscosity / M.density with hν
  have hν0 : 0 < ν := div_pos hμ M.density_pos
  set I := |C₁| / (2 * M.viscosity) + bound * M.period with hI
  have hI0 : 0 ≤ I := by positivity
  set a := 9 * B * (Cs * I + M.period) + 18 * ν * B * M.period + B with ha
  have ha0 : 0 ≤ a := by positivity
  set δ := η / (a * V + 1) with hδd
  have hden : 0 < a * V + 1 := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hδa : δ * (a * V) ≤ η := by
    have h1 : δ * (a * V + 1) = η := div_mul_cancel₀ _ hden.ne'
    nlinarith
  refine ⟨9 * B * δ⁻¹ ^ 2 * (Cs * I + M.period) + 2 * ν * (B * δ⁻¹) * I +
    B * (δ⁻¹ ^ 5 * (Cs * (I / M.period)) ^ 3), ?_⟩
  intro N hN hgood g hg hgB hgD hgV hdis
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set T₀ := ((N : ℝ) - 1) * M.period with hT₀
  set T := (N : ℝ) * M.period with hT
  have hT₀0 : 0 ≤ T₀ := mul_nonneg (by linarith) hτ.le
  have hTT : T = T₀ + M.period := by rw [hT, hT₀]; ring
  have hlt : T₀ < T := by linarith
  set S := tsupport g with hS
  have hSm : MeasurableSet S := (isClosed_tsupport g).measurableSet
  have hSv : volume S ≠ ⊤ := hg.compact.isCompact.measure_lt_top.ne
  set s := (volume : Measure X).real S with hsd
  have hs0 : 0 ≤ s := measureReal_nonneg
  -- the strain of the field of the no-slip condition
  set e : ℝ → ℝ := fun r => M.rate r / (2 * M.viscosity) + bound with he
  have he0 : ∀ r, 0 ≤ e r := fun r =>
    add_nonneg (div_nonneg (rate_nonneg M r) (by positivity)) hb0
  have hrate : IntervalIntegrable M.rate volume T₀ T := by
    have h1 := interval_of_local M.rate_integrable (T := T) (hT₀0.trans hlt.le)
    exact h1.mono_set (by
      rw [Set.uIcc_of_le hlt.le, Set.uIcc_of_le (hT₀0.trans hlt.le)]
      exact Set.Icc_subset_Icc_left hT₀0)
  have hei : IntervalIntegrable e volume T₀ T :=
    (hrate.div_const _).add intervalIntegrable_const
  have heI : ∫ r in T₀..T, e r ≤ I := by
    have h1 : ∫ r in T₀..T, e r = (∫ r in T₀..T, M.rate r) / (2 * M.viscosity) +
        bound * M.period := by
      rw [intervalIntegral.integral_add (hrate.div_const _) intervalIntegrable_const,
        intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul, hTT]
      ring
    rw [h1, hI]
    have : (∫ r in T₀..T, M.rate r) / (2 * M.viscosity) ≤ |C₁| / (2 * M.viscosity) :=
      div_le_div_of_nonneg_right (hgood.trans (le_abs_self _)) (by positivity)
    linarith
  -- what holds at almost every time of the cycle
  have hae : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Set.Ioc T₀ T →
      MemLp (lift r) 6 (volume : Measure X) ∧
        (∫ x, ‖lift r x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ Cs * e r := by
    have h1 := (ae_restrict_iff' measurableSet_Ici).1 hs.gradient
    have h2 := (ae_restrict_iff' measurableSet_Ici).1 hs.strain
    filter_upwards [h1, h2] with r h3 h4 hr
    have hr0 : r ∈ Set.Ici (0 : ℝ) := hT₀0.trans hr.1.le
    obtain ⟨h5, h6⟩ := hsob _ _ (h3 hr0)
    exact ⟨h5, h6.trans (mul_le_mul_of_nonneg_left (full_strain M hμ (h4 hr0)) hCs)⟩
  -- on the support of the test field the velocity is the field of the no-slip condition
  have hagree (r : ℝ) (hr : r ∈ Set.Icc T₀ T) : ∀ᵐ x ∂(volume : Measure X), x ∈ S →
      lift r x = M.velocity r x := by
    filter_upwards [hs.agrees r (hT₀0.trans hr.1)] with x hx hxS
    exact hx fun hb => Set.disjoint_left.1 (hdis r hr) hxS (subset_closure hb)
  have hsq (r : ℝ) (hr : r ∈ Set.Icc T₀ T) :
      ∫ x in S, ‖M.velocity r x‖ ^ 2 = ∫ x in S, ‖lift r x‖ ^ 2 := by
    refine setIntegral_congr_ae hSm ?_
    filter_upwards [hagree r hr] with x hx hxS
    rw [hx hxS]
  -- a good time in the cycle
  obtain ⟨s₀, hs₀, hs₀6, hs₀A⟩ : ∃ s₀ ∈ Set.Ioc T₀ T, MemLp (lift s₀) 6 (volume : Measure X) ∧
      (∫ x, ‖lift s₀ x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ Cs * (I / M.period) := by
    have hne : (volume : Measure ℝ).restrict (Set.Ioc T₀ T) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
      simp [hlt]
    have h1 := (ae_restrict_iff' measurableSet_Ioc).2 hae
    have h2 := h1.and (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := T₀)
      (b := T)))
    obtain ⟨s₀, hn, hle⟩ := exists_notMem_null_le_average hne hei.1 (ae_iff.1 h2)
    have h3 := not_not.1 hn
    refine ⟨s₀, h3.2, h3.1.1, h3.1.2.trans (mul_le_mul_of_nonneg_left (hle.trans ?_) hCs)⟩
    rw [average_eq, ← intervalIntegral.integral_of_le hlt.le, smul_eq_mul,
      measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hlt.le, hTT,
      add_sub_cancel_left, ← hTT, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right heI hτ.le
  have hs₀c : s₀ ∈ Set.Icc T₀ T := ⟨hs₀.1.le, hs₀.2⟩
  -- the pairing at the good time
  have hstart : |∫ x, ⟪M.velocity s₀ x, g x⟫_ℝ| ≤
      B * (δ * s + δ⁻¹ ^ 5 * (Cs * (I / M.period)) ^ 3) := by
    have h1 := first_moment hSm hSv hs₀6 hs₀A hδ
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hB0)
    have hi : IntegrableOn (fun x => ‖lift s₀ x‖) S volume := by
      have : IsFiniteMeasure ((volume : Measure X).restrict S) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hSv⟩
      exact (((Lp.memLp (lift s₀)).restrict S).integrable (by norm_num)).norm
    rw [← integral_const_mul, ← integral_indicator hSm, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_indicator_iff hSm).2 (hi.const_mul B)) ?_
    filter_upwards [hagree s₀ hs₀c] with x hx
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, hx hxS, mul_comm]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hgB x) (norm_nonneg _))
    · rw [Set.indicator_of_notMem hxS, image_eq_zero_of_notMem_tsupport hxS, inner_zero_right,
        norm_zero]
  -- the change until the end of the cycle
  set ψ : ℝ → ℝ := fun r => 9 * (B * ((δ * s + δ⁻¹ ^ 2) * (Cs * e r + 1))) +
    2 * ν * (9 * (B * (δ * s)) + B * δ⁻¹ * e r) with hψ
  have hψ0 : ∀ r, 0 ≤ ψ r := fun r => by have := he0 r; positivity
  have hψi : IntervalIntegrable ψ volume T₀ T := by
    refine ((((hei.const_mul Cs).add intervalIntegrable_const).const_mul _).const_mul _
      |>.const_mul _).add ((intervalIntegrable_const.add (hei.const_mul _)).const_mul _)
  have hψI : ∫ r in T₀..T, ψ r ≤ 9 * (B * ((δ * s + δ⁻¹ ^ 2) * (Cs * I + M.period))) +
      2 * ν * (9 * (B * (δ * s)) * M.period + B * δ⁻¹ * I) := by
    have h1 : ∫ r in T₀..T, ψ r = 9 * (B * ((δ * s + δ⁻¹ ^ 2) *
        (Cs * (∫ r in T₀..T, e r) + M.period))) +
        2 * ν * (9 * (B * (δ * s)) * M.period + B * δ⁻¹ * ∫ r in T₀..T, e r) := by
      rw [hψ, intervalIntegral.integral_add
        ((((hei.const_mul Cs).add intervalIntegrable_const).const_mul _).const_mul _
          |>.const_mul _) ((intervalIntegrable_const.add (hei.const_mul _)).const_mul _)]
      simp only [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_add (hei.const_mul Cs) intervalIntegrable_const,
        intervalIntegral.integral_add intervalIntegrable_const (hei.const_mul _)]
      simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        hTT, add_sub_cancel_left]
      ring
    rw [h1]
    gcongr
  have hchange : |(∫ x, ⟪M.velocity T x, g x⟫_ℝ) - ∫ x, ⟪M.velocity s₀ x, g x⟫_ℝ| ≤
      ∫ r in T₀..T, ψ r := by
    rw [hm s₀ T (hT₀0.trans hs₀.1.le) hs₀.2 g hg.smooth hg.compact hg.div fun r hr =>
      hdis r ⟨hs₀.1.le.trans hr.1, hr.2⟩, ← Real.norm_eq_abs]
    have hsub : Set.uIcc s₀ T ⊆ Set.uIcc T₀ T := by
      rw [Set.uIcc_of_le hs₀.2, Set.uIcc_of_le hlt.le]; exact Set.Icc_subset_Icc_left hs₀.1.le
    refine (intervalIntegral.norm_integral_le_of_norm_le hs₀.2 (g := ψ) ?_
      (hψi.mono_set hsub)).trans
      (intervalIntegral.integral_mono_interval hs₀.1.le hs₀.2 le_rfl
        (Eventually.of_forall hψ0) hψi)
    filter_upwards [hae] with r hr hrs
    have hrI : r ∈ Set.Ioc T₀ T := ⟨hs₀.1.trans_le hrs.1.le, hrs.2⟩
    have hrc : r ∈ Set.Icc T₀ T := ⟨hrI.1.le, hrI.2⟩
    obtain ⟨h6, hA⟩ := hr hrI
    have h1 := convection_bound (u := M.velocity r) hgD
    have h2 := second_moment hSm hSv h6 hA hδ
    rw [← hsq r hrc] at h2
    have h3 := viscous_bound (G := Strain.symPart (M.gradient r)) hB0 hSv hδ hgD
    have h4 : ∑ i, ∑ j, ∫ x in S, Strain.symPart (M.gradient r) i j x ^ 2 ≤ e r := by
      refine le_trans ?_ (le_add_of_nonneg_right hb0)
      rw [← fluid_strain M hμ]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine setIntegral_mono_set (scalar_sq_integrable _).integrableOn
        (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall fun x hx hb => ?_)
      exact Set.disjoint_left.1 (hdis r hrc) hx (subset_closure hb)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact h1.trans (by gcongr)
    · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ν)]
      refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
      gcongr
  have hfin : |∫ x, ⟪M.velocity T x, g x⟫_ℝ| ≤
      |(∫ x, ⟪M.velocity T x, g x⟫_ℝ) - ∫ x, ⟪M.velocity s₀ x, g x⟫_ℝ| +
        |∫ x, ⟪M.velocity s₀ x, g x⟫_ℝ| := by
    have := abs_add_le ((∫ x, ⟪M.velocity T x, g x⟫_ℝ) - ∫ x, ⟪M.velocity s₀ x, g x⟫_ℝ)
      (∫ x, ⟪M.velocity s₀ x, g x⟫_ℝ)
    rwa [sub_add_cancel] at this
  have htotal := hfin.trans (add_le_add (hchange.trans hψI) hstart)
  refine htotal.trans ?_
  have hmain : a * (δ * s) ≤ η * N := by
    calc a * (δ * s) ≤ a * (δ * (V * N)) := by gcongr
      _ = δ * (a * V) * N := by ring
      _ ≤ η * N := by gcongr
  refine le_trans (le_of_eq ?_) (add_le_add hmain le_rfl)
  rw [ha]; ring

end Wake
end

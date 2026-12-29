-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Unfold

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l : ℝ}

theorem inner_unitVec (v : X) (i : Axis) : ⟪v, unitVec i⟫_ℝ = v i := by
  rw [unitVec, EuclideanSpace.inner_single_right]; simp

theorem grad_inner {φ : X → ℝ} (x v : X) : ⟪grad φ x, v⟫_ℝ = fderiv ℝ φ x v := by
  have hv : v = ∑ i, v i • unitVec i := by
    ext k; simp [unitVec, Fin.sum_univ_three]; fin_cases k <;> simp
  conv_rhs => rw [hv, map_sum]
  simp [PiLp.inner_apply, grad]

/-- The gradient of a product with a function of the axial coordinate. -/
theorem grad_axial_mul {a : ℝ → ℝ} {a' : ℝ} {φ : X → ℝ} {x : X} (ha : HasDerivAt a a' (x 0))
    (hφ : DifferentiableAt ℝ φ x) :
    grad (fun y => a (y 0) * φ y) x = a (x 0) • grad φ x + (a' * φ x) • unitVec 0 := by
  have h0 : HasFDerivAt (fun y : X => y 0) (EuclideanSpace.proj 0 : X →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : X => a (y 0)) (a' • (EuclideanSpace.proj 0 : X →L[ℝ] ℝ)) x :=
    ha.comp_hasFDerivAt x h0
  have h2 : HasFDerivAt (fun y : X => a (y 0) * φ y) (a (x 0) • fderiv ℝ φ x +
      φ x • a' • (EuclideanSpace.proj 0 : X →L[ℝ] ℝ)) x := h1.mul hφ.hasFDerivAt
  ext i
  simp only [grad, h2.fderiv]
  fin_cases i <;> simp [unitVec]; ring

/-! ### Smooth steps and their limit -/

/-- A smooth step at the origin of width `1/n`. -/
def smoothStep (n : ℕ) (s : ℝ) : ℝ := Real.smoothTransition ((n + 1 : ℝ) * s + 1)

/-- The unit step. -/
def unitStep (s : ℝ) : ℝ := if 0 ≤ s then 1 else 0

theorem smoothStep_contDiff (n : ℕ) : ContDiff ℝ ∞ (smoothStep n) := by
  unfold smoothStep
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem smoothStep_nonneg (n : ℕ) (s : ℝ) : 0 ≤ smoothStep n s := Real.smoothTransition.nonneg _

theorem smoothStep_le (n : ℕ) (s : ℝ) : smoothStep n s ≤ 1 := Real.smoothTransition.le_one _

theorem smoothStep_tendsto (s : ℝ) :
    Tendsto (fun n => smoothStep n s) atTop (𝓝 (unitStep s)) := by
  unfold unitStep smoothStep
  split_ifs with h
  · refine tendsto_const_nhds.congr fun n => ?_
    exact (Real.smoothTransition.one_of_one_le
      (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).symm
  · push Not at h
    obtain ⟨m, hm⟩ := exists_nat_ge (-s⁻¹)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    refine (Real.smoothTransition.zero_of_nonpos ?_).symm
    have h1 : -s⁻¹ ≤ (n + 1 : ℝ) := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 : (n + 1 : ℝ) * s ≤ -s⁻¹ * s := mul_le_mul_of_nonpos_right h1 h.le
    rw [neg_mul, inv_mul_cancel₀ h.ne] at h2
    linarith

theorem unitStep_measurable : Measurable unitStep :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem unitStep_nonneg (s : ℝ) : 0 ≤ unitStep s := by unfold unitStep; split_ifs <;> norm_num
theorem unitStep_le (s : ℝ) : unitStep s ≤ 1 := by unfold unitStep; split_ifs <;> norm_num

/-- Average of the smooth step over one period. -/
def smoothRamp (l : ℝ) (n : ℕ) (s : ℝ) : ℝ := l⁻¹ * ∫ t in (s - l)..s, smoothStep n t

/-- The linear ramp from 0 to 1 on one period, as an average of steps. -/
def ramp (l s : ℝ) : ℝ := l⁻¹ * ∫ t in (s - l)..s, unitStep t

theorem unitStep_intervalIntegrable (a b : ℝ) : IntervalIntegrable unitStep volume a b := by
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
    unitStep_measurable.aestronglyMeasurable
  exact Eventually.of_forall fun s => by
    simpa [abs_of_nonneg (unitStep_nonneg s)] using unitStep_le s

theorem ramp_nonneg (hl : 0 < l) (s : ℝ) : 0 ≤ ramp l s :=
  mul_nonneg (inv_nonneg.2 hl.le)
    (intervalIntegral.integral_nonneg (by linarith) fun t _ => unitStep_nonneg t)

theorem ramp_le (hl : 0 < l) (s : ℝ) : ramp l s ≤ 1 := by
  have h : ∫ t in (s - l)..s, unitStep t ≤ ∫ _ in (s - l)..s, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (unitStep_intervalIntegrable _ _)
      intervalIntegrable_const fun t _ => unitStep_le t
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_sub_cancel] at h
  rw [ramp, inv_mul_le_iff₀ hl, mul_one]
  exact h

theorem ramp_zero {s : ℝ} (hl : 0 < l) (hs : s ≤ 0) : ramp l s = 0 := by
  have h : ∫ t in (s - l)..s, unitStep t = ∫ _ in (s - l)..s, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with t ht h
    rw [Set.uIoc_of_le (by linarith)] at h
    exact ite_eq_right (not_le.2 (lt_of_le_of_ne (h.2.trans hs) ht))
  rw [ramp, h]; simp

theorem ramp_one {s : ℝ} (hl : 0 < l) (hs : l ≤ s) : ramp l s = 1 := by
  have h : ∫ t in (s - l)..s, unitStep t = ∫ _ in (s - l)..s, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t h
    rw [Set.uIcc_of_le (by linarith)] at h
    exact ite_eq_left (by linarith [h.1])
  rw [ramp, h]; simp [hl.ne']

theorem smoothRamp_primitive (l : ℝ) (n : ℕ) (s : ℝ) : smoothRamp l n s =
    l⁻¹ * ((∫ t in (0 : ℝ)..s, smoothStep n t) - ∫ t in (0 : ℝ)..(s - l), smoothStep n t) := by
  rw [smoothRamp, intervalIntegral.integral_interval_sub_left] <;>
    exact (smoothStep_contDiff n).continuous.intervalIntegrable _ _

theorem primitive_hasDerivAt (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, smoothStep n t) (smoothStep n s) s :=
  ((smoothStep_contDiff n).continuous.integral_hasStrictDerivAt 0 s).hasDerivAt

theorem smoothRamp_hasDerivAt (l : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (smoothRamp l n) (l⁻¹ * (smoothStep n s - smoothStep n (s - l))) s := by
  have h1 := primitive_hasDerivAt n s
  have h2 := (primitive_hasDerivAt n (s - l)).comp_sub_const s l
  exact ((h1.sub h2).const_mul l⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall (smoothRamp_primitive l n))

theorem smoothRamp_contDiff (l : ℝ) (n : ℕ) : ContDiff ℝ ∞ (smoothRamp l n) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (smoothRamp_hasDerivAt l n s).differentiableAt, ?_⟩
  have h : deriv (smoothRamp l n) =
      fun s => l⁻¹ * (smoothStep n s - smoothStep n (s - l)) :=
    funext fun s => (smoothRamp_hasDerivAt l n s).deriv
  rw [h]
  exact contDiff_const.mul ((smoothStep_contDiff n).sub
    ((smoothStep_contDiff n).comp (contDiff_id.sub contDiff_const)))

theorem smoothRamp_tendsto (l s : ℝ) :
    Tendsto (fun n => smoothRamp l n s) atTop (𝓝 (ramp l s)) := by
  refine Tendsto.const_mul _ ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall fun n => (smoothStep_contDiff n).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun t _ => ?_) intervalIntegrable_const
    (Eventually.of_forall fun t _ => smoothStep_tendsto t)
  rw [Real.norm_of_nonneg (smoothStep_nonneg n t)]
  exact smoothStep_le n t

theorem smoothRamp_bound (hl : 0 < l) (n : ℕ) (s : ℝ) : |smoothRamp l n s| ≤ 1 := by
  have hi (a b : ℝ) : IntervalIntegrable (smoothStep n) volume a b :=
    (smoothStep_contDiff n).continuous.intervalIntegrable _ _
  have h0 : 0 ≤ ∫ t in (s - l)..s, smoothStep n t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => smoothStep_nonneg n t
  have h : ∫ t in (s - l)..s, smoothStep n t ≤ ∫ _ in (s - l)..s, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const
      fun t _ => smoothStep_le n t
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_sub_cancel] at h
  rw [smoothRamp, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hl.le) h0), inv_mul_le_iff₀ hl, mul_one]
  exact h

theorem ramp_measurable (l : ℝ) : Measurable (ramp l) :=
  measurable_of_tendsto_metrizable (fun n => (smoothRamp_contDiff l n).continuous.measurable)
    (tendsto_pi_nhds.2 (smoothRamp_tendsto l))

/-! ### The divergence of a ramp times a periodic solenoidal field -/

theorem scalar_axis_memLp {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp (fun x => φ x • (unitVec 0 : X)) 2 (volume : Measure X) ∧
      HasCompactSupport (fun x => φ x • (unitVec 0 : X)) := by
  have h : HasCompactSupport (fun x => φ x • (unitVec 0 : X)) := hc.smul_right
  exact ⟨(hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport h, h⟩

theorem ramp_identity (hl : 0 < l) {u : PerFlow l} (hu : u ∈ perSol l) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, ramp l (x 0) * ⟪perExt l u x, grad φ x⟫_ℝ =
      -(l⁻¹ * ∫ x in box 0 l, perExt l u x 0 * φ x) := by
  set F : X → ℝ := fun x => ⟪perExt l u x, grad φ x⟫_ℝ with hF
  set G : X → ℝ := fun x => perExt l u x 0 * φ x with hG
  have hFi : Integrable F volume := perExt_integrable hl u (grad_memLp hφ hc) (grad_compact hc)
  have hGi : Integrable G volume := by
    refine (perExt_integrable hl u (scalar_axis_memLp hφ hc).1 (scalar_axis_memLp hφ hc).2).congr
      (Eventually.of_forall fun x => ?_)
    simp only [hG, inner_smul_right, inner_unitVec]; ring
  have hstep (n : ℕ) : ∫ x, (smoothRamp l n (x 0) * F x +
      l⁻¹ * (smoothStep n (x 0) - smoothStep n (x 0 - l)) * G x) = 0 := by
    have hs : ContDiff ℝ ∞ (fun x : X => smoothRamp l n (x 0) * φ x) :=
      ((smoothRamp_contDiff l n).comp (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).contDiff).mul hφ
    rw [← per_solenoidal hl hu hs hc.mul_left]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [grad_axial_mul (smoothRamp_hasDerivAt l n (x 0)) (hφ.differentiable (by simp) x),
      inner_add_right, inner_smul_right, inner_smul_right, inner_unitVec]
    simp only [hF, hG]; ring
  have hlim : Tendsto (fun n : ℕ => ∫ x, (smoothRamp l n (x 0) * F x +
      l⁻¹ * (smoothStep n (x 0) - smoothStep n (x 0 - l)) * G x)) atTop
      (𝓝 (∫ x, (ramp l (x 0) * F x + l⁻¹ * (unitStep (x 0) - unitStep (x 0 - l)) * G x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖ + l⁻¹ * ‖G x‖) ?_
      (hFi.norm.add (hGi.norm.const_mul _)) ?_ ?_
    · intro n
      have m1 : Measurable (fun x : X => smoothRamp l n (x 0)) :=
        (smoothRamp_contDiff l n).continuous.measurable.comp (coord_measurable 0)
      have m2 : Measurable (fun x : X => l⁻¹ * (smoothStep n (x 0) - smoothStep n (x 0 - l))) :=
        (((smoothStep_contDiff n).continuous.measurable.comp (coord_measurable 0)).sub
          ((smoothStep_contDiff n).continuous.measurable.comp
            ((coord_measurable 0).sub_const l))).const_mul _
      exact (m1.aestronglyMeasurable.mul hFi.1).add (m2.aestronglyMeasurable.mul hGi.1)
    · intro n
      refine Eventually.of_forall fun x => (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (smoothRamp_bound hl n _)
      · rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hl.le)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine mul_le_of_le_one_right (inv_nonneg.2 hl.le) ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [smoothStep_nonneg n (x 0), smoothStep_le n (x 0),
          smoothStep_nonneg n (x 0 - l), smoothStep_le n (x 0 - l)]
    · refine Eventually.of_forall fun x => ?_
      exact ((smoothRamp_tendsto l (x 0)).mul_const _).add
        ((((smoothStep_tendsto _).sub (smoothStep_tendsto _)).const_mul _).mul_const _)
  have hzero := tendsto_nhds_unique hlim (by simp only [hstep]; exact tendsto_const_nhds)
  have hind : ∀ x : X, l⁻¹ * (unitStep (x 0) - unitStep (x 0 - l)) * G x =
      l⁻¹ * (box 0 l).indicator G x := by
    intro x
    by_cases h : x ∈ box 0 l
    · rw [Set.indicator_of_mem h, unitStep, unitStep, ite_eq_left h.1,
        ite_eq_right (not_le.2 (by linarith [h.2]))]
      ring
    · rw [Set.indicator_of_notMem h]
      by_cases h0 : 0 ≤ x 0
      · have h1 : l ≤ x 0 := by
          by_contra hlt
          exact h ⟨h0, not_le.1 hlt⟩
        rw [unitStep, unitStep, ite_eq_left h0, ite_eq_left (by linarith)]; ring
      · rw [unitStep, unitStep, ite_eq_right h0, ite_eq_right (by linarith)]; ring
  have hr : Integrable (fun x : X => ramp l (x 0) * F x) volume := by
    refine hFi.norm.mono' (((ramp_measurable l).comp
      (coord_measurable 0)).aestronglyMeasurable.mul hFi.1) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (ramp_nonneg hl _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ramp_le hl _)
  simp only [hind] at hzero
  rw [integral_add hr ((hGi.indicator (box_measurable 0 l)).const_mul _), integral_const_mul,
    integral_indicator (box_measurable 0 l)] at hzero
  linarith

/-- The same identity for the ramp that starts at the `k`-th cell. -/
theorem ramp_identity_shift (hl : 0 < l) {u : PerFlow l} (hu : u ∈ perSol l) (k : ℤ) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, ramp l (x 0 - k * l) * ⟪perExt l u x, grad φ x⟫_ℝ =
      -(l⁻¹ * ∫ x in box 0 l, perExt l u x 0 * φ (shift (k * l) x)) := by
  have h := ramp_identity hl hu (hφ.comp (shift_contDiff (k * l))) (compact_comp_shift hc (k * l))
  simp only [Function.comp_def] at h
  rw [← h, ← integral_shift (k * l)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [shift_zero_coord, perExt_shift hl, grad_comp_shift, add_sub_cancel_right]

end Wake
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.CurlTests

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.SphereTest

set_option autoImplicit false

open CurlTests

def A (R : ℝ) (b x : X) : X :=
  (weight R x / 2) • cross b x

def patched (R : ℝ) (b x : X) : ℝ :=
  -(weight R x / 2) * ⟪b,x⟫_ℝ

theorem continuous_weight {R : ℝ} (hR : 0 < R) : Continuous (weight R) := by
  have he : weight R = fun y : X => R ^ 3 / (max R ‖y‖) ^ 3 := by
    funext y
    by_cases hy : ‖y‖ ≤ R
    · rw [weight, ite_eq_left hy, max_eq_left hy, div_self (pow_ne_zero 3 hR.ne')]
    · rw [weight, ite_eq_right hy, max_eq_right (le_of_not_ge hy)]
  rw [he]
  have hm : Continuous (fun y : X => max R ‖y‖) := continuous_const.max continuous_norm
  have hc : Continuous (fun _ : X => R ^ 3) := continuous_const
  exact hc.div (hm.pow 3) fun y =>
    pow_ne_zero 3 (lt_of_lt_of_le hR (le_max_left R ‖y‖)).ne'

theorem continuous_A {R : ℝ} (hR : 0 < R) (b : X) : Continuous (A R b) :=
  ((continuous_weight hR).div_const 2).smul (crossB b).continuous

theorem continuous_patched {R : ℝ} (hR : 0 < R) (b : X) :
    Continuous (patched R b) :=
  ((continuous_weight hR).div_const 2).neg.mul (innerSL ℝ b).continuous

theorem patched_inside {R : ℝ} (b : X) {x : X} (hx : ‖x‖ ≤ R) :
    patched R b x = -⟪b,x⟫_ℝ / 2 := by
  rw [patched, weight, ite_eq_left hx]
  ring

private theorem weight_inside {R : ℝ} {x : X} (hx : ‖x‖ < R) :
    weight R =ᶠ[𝓝 x] fun _ => 1 := by
  have h : ∀ᶠ y in 𝓝 x, ‖y‖ < R :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hx
  filter_upwards [h] with y hy
  exact ite_eq_left hy.le

private theorem half_weight_outside {R : ℝ} {x : X} (hx : R < ‖x‖) :
    (fun y => weight R y / 2) =ᶠ[𝓝 x] fun y => R ^ 3 / (2 * ‖y‖ ^ 3) := by
  have h : ∀ᶠ y in 𝓝 x, R < ‖y‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt hx
  filter_upwards [h] with y hy
  rw [weight, ite_eq_right hy.not_ge, div_div, mul_comm (‖y‖ ^ 3) 2]

theorem patched_outside {R : ℝ} (b : X) {x : X} (hx : R < ‖x‖) :
    patched R b =ᶠ[𝓝 x] phi R b := by
  filter_upwards [half_weight_outside hx] with y hy
  exact congrArg (fun c : ℝ => -c * ⟪b,y⟫_ℝ) hy

private theorem exterior_deriv (R : ℝ) {x : X} (hx : 0 < ‖x‖) :
    HasFDerivAt (fun y : X => R ^ 3 / (2 * ‖y‖ ^ 3))
      ((-3 * R ^ 3 / (2 * ‖x‖ ^ 5)) • innerSL ℝ x) x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hx.ne')
  have hs (y : X) : √(‖y‖ ^ 2) = ‖y‖ := Real.sqrt_sq (norm_nonneg y)
  simp only [hs] at hn
  have hg := (hasDerivAt_const ‖x‖ (R ^ 3)).fun_div
    ((hasDerivAt_pow 3 ‖x‖).const_mul 2)
    (show 2 * ‖x‖ ^ 3 ≠ 0 by positivity)
  refine (hg.comp_hasFDerivAt x hn).congr_fderiv ?_
  ext v
  norm_num [two_smul, smul_eq_mul]
  field_simp [hx.ne']
  ring

private theorem inner_unit (v : X) (i : Axis) : ⟪v,unitVec i⟫_ℝ = v i := by
  simp [unitVec, EuclideanSpace.inner_single_right]

private theorem radial_identity {f : X → ℝ} {d : ℝ} {x : X} (b : X)
    (hf : HasFDerivAt f (d • innerSL ℝ x) x) :
    curl (fun y => f y • cross b y) x - (3 * f x + d * ‖x‖ ^ 2) • b =
      grad (fun y => -f y * ⟪b,y⟫_ℝ) x := by
  have ha : HasFDerivAt (fun y => f y • cross b y)
      (f x • crossB b + (d • innerSL ℝ x).smulRight (cross b x)) x :=
    hf.smul (crossB b).hasFDerivAt
  have hp : HasFDerivAt (fun y => -f y * ⟪b,y⟫_ℝ)
      ((-f x) • innerSL ℝ b + ⟪b,x⟫_ℝ • (-(d • innerSL ℝ x))) x :=
    hf.neg.mul (innerSL ℝ b).hasFDerivAt
  have da (i : Axis) :
      fderiv ℝ (fun y => f y • cross b y) x (unitVec i) =
        f x • cross b (unitVec i) + (d * x i) • cross b x := by
    rw [ha.fderiv, ← inner_unit x i]
    rfl
  have dp (i : Axis) :
      grad (fun y => -f y * ⟪b,y⟫_ℝ) x i =
        -f x * b i + ⟪b,x⟫_ℝ * (-(d * x i)) := by
    change fderiv ℝ (fun y => -f y * ⟪b,y⟫_ℝ) x (unitVec i) = _
    rw [hp.fderiv, ← inner_unit b i, ← inner_unit x i]
    rfl
  rw [curl, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq x, Fin.sum_univ_three]
  simp only [da]
  apply ext3 <;>
    simp only [dp] <;>
    simp +decide [cross0, cross1, cross2, unit_coord, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_three] <;>
    ring

theorem curl_A_sub_indicator {R : ℝ} (hR : 0 < R) (b : X) {x : X}
    (hx : ‖x‖ ≠ R) :
    curl (A R b) x - (Metric.ball (0 : X) R).indicator
      (fun _ => (3 / 2 : ℝ) • b) x = grad (patched R b) x := by
  have hm : x ∈ Metric.ball (0 : X) R ↔ ‖x‖ < R := by
    rw [Metric.mem_ball, dist_zero_right]
  rcases lt_or_gt_of_ne hx with hi | ho
  · have hd : HasFDerivAt (fun y => weight R y / 2)
        ((0 : ℝ) • innerSL ℝ x) x := by
      rw [zero_smul]
      refine (hasFDerivAt_const (𝕜 := ℝ) (1 / 2 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [weight_inside hi] with y hy
      exact congrArg (fun t : ℝ => t / 2) hy
    have hc : 3 * (weight R x / 2) + 0 * ‖x‖ ^ 2 = 3 / 2 := by
      rw [weight, ite_eq_left hi.le]
      ring
    have h := radial_identity b hd
    rw [hc] at h
    rw [Set.indicator_of_mem (hm.mpr hi)]
    exact h
  · have hn := hR.trans ho
    have he := half_weight_outside ho
    have hd := (exterior_deriv R hn).congr_of_eventuallyEq he
    have hc : 3 * (weight R x / 2) +
        (-3 * R ^ 3 / (2 * ‖x‖ ^ 5)) * ‖x‖ ^ 2 = 0 := by
      rw [show weight R x / 2 = R ^ 3 / (2 * ‖x‖ ^ 3) from he.eq_of_nhds]
      field_simp [hn.ne']
      ring
    have h := radial_identity b hd
    rw [hc, zero_smul, sub_zero] at h
    rw [Set.indicator_of_notMem (mt hm.mp (not_lt.mpr ho.le)), sub_zero]
    exact h

theorem curl_A {R : ℝ} (hR : 0 < R) (b : X) {x : X} (hx : ‖x‖ ≠ R) :
    curl (A R b) x = sheet R b x := by
  rcases lt_or_gt_of_ne hx with hi | ho
  · rw [sheet, ite_eq_left hi]
    change curl (fun y => (weight R y / 2) • cross b y) x = b
    simpa only [sub_zero] using cut_linear (weight R) 0 b x (weight_inside hi)
  · have hm : x ∉ Metric.ball (0 : X) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact not_lt.mpr ho.le
    have h := curl_A_sub_indicator hR b hx
    rw [Set.indicator_of_notMem hm, sub_zero] at h
    rw [h, sheet, ite_eq_right (not_lt.mpr ho.le)]
    unfold grad
    rw [(patched_outside b ho).fderiv_eq]

theorem sheet_sub_indicator {R : ℝ} (hR : 0 < R) (b : X) {x : X}
    (hx : ‖x‖ ≠ R) :
    sheet R b x - (Metric.ball (0 : X) R).indicator
      (fun _ => (3 / 2 : ℝ) • b) x = grad (patched R b) x := by
  rw [← curl_A hR b hx]
  exact curl_A_sub_indicator hR b hx

end Vortex.SphereTest
end

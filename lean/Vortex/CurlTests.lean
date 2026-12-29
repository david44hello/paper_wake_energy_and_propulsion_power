-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Fields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.CurlTests

set_option autoImplicit false

theorem shift_deriv (o x : X) :
    HasFDerivAt (fun y : X => y - o) (ContinuousLinearMap.id ℝ X) x :=
  (hasFDerivAt_id x).sub_const o

theorem linear_deriv (b o x : X) :
    HasFDerivAt (fun y => cross b (y - o)) (crossB b) x := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, crossB_apply] using
    (crossB b).hasFDerivAt.comp x (shift_deriv o x)

theorem angular_deriv (b o x v : X) :
    fderiv ℝ (fun y => cross (cross b (y - o)) (y - o)) x v =
      cross (cross b (x - o)) v + cross (cross b v) (x - o) := by
  have h := crossB.hasFDerivAt_of_bilinear (linear_deriv b o x) (shift_deriv o x)
  have hv := congrArg (fun D : X →L[ℝ] X => D v) h.fderiv
  exact hv

theorem ext3 {a b : X} (h₀ : a 0 = b 0) (h₁ : a 1 = b 1)
    (h₂ : a 2 = b 2) : a = b := by
  refine PiLp.ext fun (i : Fin 3) => ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

theorem cross0 (a b : X) :
    cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

theorem cross1 (a b : X) :
    cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

theorem cross2 (a b : X) :
    cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem unit_coord (i j : Axis) :
    unitVec i j = if j = i then 1 else 0 := by
  simp only [unitVec, EuclideanSpace.single, PiLp.single_apply]

theorem curl_linear (b o x : X) :
    curl (fun y => cross b (y - o)) x = (2 : ℝ) • b := by
  rw [curl, (linear_deriv b o x).fderiv, Fin.sum_univ_three]
  apply ext3 <;>
    simp +decide [crossB_apply, cross0, cross1, cross2, unit_coord, smul_eq_mul] <;>
    ring

theorem curl_angular (b o x : X) :
    curl (fun y => cross (cross b (y - o)) (y - o)) x =
      (3 : ℝ) • cross b (x - o) := by
  rw [curl, Fin.sum_univ_three]
  simp only [angular_deriv]
  apply ext3 <;>
    simp +decide [cross0, cross1, cross2, unit_coord, smul_eq_mul] <;>
    ring

theorem curl_cut (η : X → ℝ) (x : X) (c : ℝ) (f : X → X)
    (he : η =ᶠ[𝓝 x] fun _ => 1) :
    curl (fun y => (η y / c) • f y) x = (1 / c) • curl f x := by
  have h : (fun y => (η y / c) • f y) =ᶠ[𝓝 x] (1 / c) • f := by
    filter_upwards [he] with y hy
    exact congrArg (fun t : ℝ => (t / c) • f y) hy
  unfold curl
  rw [h.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_smul (crossB (unitVec i)) (1 / c) (fderiv ℝ f x (unitVec i))

theorem cut_linear (η : X → ℝ) (o b x : X) (he : η =ᶠ[𝓝 x] fun _ => 1) :
    curl (fun y => (η y / 2) • cross b (y - o)) x = b := by
  rw [curl_cut η x 2 (fun y => cross b (y - o)) he, curl_linear, smul_smul]
  norm_num

theorem cut_angular (η : X → ℝ) (o b x : X) (he : η =ᶠ[𝓝 x] fun _ => 1) :
    curl (fun y => (η y / 3) • cross (cross b (y - o)) (y - o)) x =
      cross b (x - o) := by
  rw [curl_cut η x 3 (fun y => cross (cross b (y - o)) (y - o)) he,
    curl_angular, smul_smul]
  norm_num

end Vortex.CurlTests
end

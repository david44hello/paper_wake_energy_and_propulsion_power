-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.BallModes
public import Vortex.BlockValues

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Metric
namespace Ball

theorem cutoff_pair {S : Set X} (hS : MeasurableSet S) {u v : Flow} {f g : X → X}
    (hu : ⇑u =ᵐ[volume] S.indicator f) (hv : ⇑v =ᵐ[volume] S.indicator g) :
    ⟪u,v⟫_ℝ = ∫ x in S, ⟪f x, g x⟫_ℝ := by
  rw [L2.inner_def, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  by_cases h : x ∈ S <;> simp [hx,hy,h]

theorem radial (o a b : X) {R : ℝ} (hr : 0 < R) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in ball o R, ⟪cross a (x-o), cross b (x-o)⟫_ℝ * f ‖x-o‖) =
      (8 * π / 3) * ⟪a,b⟫_ℝ * ∫ r in (0:ℝ)..R, r^4 * f r := by
  have h : Continuous (fun r : ℝ => r^4 * f r) := by fun_prop
  exact Radial.setIntegral_ball_center_inner_V_mul_radial_of_nonneg hr.le hf.measurable
    ((h.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self) a b o

theorem rotation_pair (o a b : X) {R : ℝ} (hr : 0 < R) :
    (∫ x in ball o R, ⟪cross a (x-o), cross b (x-o)⟫_ℝ) =
      8*π*R^5/15 * ⟪a,b⟫_ℝ := by
  have h := radial o a b hr (fun _ => 1) continuous_const
  simp only [mul_one] at h
  rw [h, ← Poly.radial_w R]
  ring

theorem swirl_pair (o a b : X) {R : ℝ} (hr : 0 < R) :
    (∫ x in ball o R, ⟪Swirl.g a (x-o), Swirl.q R b (x-o)⟫_ℝ) =
      24*π*R^7/175 * ⟪a,b⟫_ℝ := by
  have h := radial o a b hr (fun r => 2*r^2-R^2) (by fun_prop)
  have he (x : X) :
      ⟪Swirl.g a x, Swirl.q R b x⟫_ℝ =
        (3/5:ℝ) * (⟪cross a x, cross b x⟫_ℝ * (2*‖x‖^2 - R^2)) := by
    change ⟪cross (cross a x) x, Poly.q R b x⟫_ℝ = _
    rw [Poly.inner_cross_cross_q]
    ring
  simp_rw [he]
  rw [integral_const_mul, h, ← Poly.radial_q R]
  ring

theorem parity (o : X) (R : ℝ) (f : X → ℝ) (hf : ∀ x, f (-x) = -f x) :
    (∫ x in ball o R, f (x-o)) = 0 := by
  classical
  let g := (ball (0:X) R).indicator f
  have hodd (x : X) : g (-x) = -g x := by
    simp only [g, Set.indicator_apply, mem_ball, dist_zero_right, norm_neg, hf]
    split <;> simp
  have hz : (∫ x, g x) = 0 := by
    have hinv : (∫ x, g (-x)) = ∫ x, g x := integral_neg_eq_self g volume
    simp_rw [hodd, integral_neg] at hinv
    linarith
  have hi : (ball o R).indicator (fun x => f (x-o)) = fun x => g (x-o) := by
    ext x
    simp [g, Set.indicator_apply, mem_ball, dist_eq_norm]
  rw [← integral_indicator measurableSet_ball, hi, integral_sub_right_eq_self, hz]

theorem mixed (o a b : X) (R : ℝ) :
    (∫ x in ball o R, ⟪cross a (x-o), Swirl.q R b (x-o)⟫_ℝ) = 0 := by
  apply parity o R (fun x => ⟪cross a x, Swirl.q R b x⟫_ℝ)
  intro x
  have hh : Swirl.q R b (-x) = Swirl.q R b x := by
    simp [Swirl.q, inner_neg_right]
  rw [hh, ← CurlTests.crossB_apply, map_neg, inner_neg_left]
  rfl

end Ball

namespace Cutoff
variable {D : Region} (η : Cutoff D) {R : ℝ} {o : X}

theorem ball_inertia (hd : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R) :
    η.inertia o = (8*π*R^5/15) • (1 : Matrix Axis Axis ℝ) := by
  ext i j
  change ⟪project D.inside (η.modeTests o) (.inl i),
    project D.inside (η.modeTests o) (.inl j)⟫_ℝ = _
  rw [Ball.cutoff_pair measurableSet_ball (η.projected_rot_rep hd hg i)
    (η.projected_rot_rep hd hg j), Ball.rotation_pair o _ _ hr, unit_inner]
  simp [Matrix.one_apply, CurlTests.unit_coord, eq_comm]

theorem ball_gram (hd : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R) :
    η.coupled o = BlockValues.diag (8*π*R^5/15) (24*π*R^7/175) := by
  let F := project D.inside (η.modeTests o)
  have hm (i j : Axis) : ⟪F (.inl i), F (.inr j)⟫_ℝ = 0 := by
    rw [Ball.cutoff_pair measurableSet_ball (η.projected_rot_rep hd hg i)
      (η.ball_q hd hg j), Ball.mixed]
  ext i j
  change ⟪F i, F j⟫_ℝ = _
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg (fun M : Matrix Axis Axis ℝ => M i j) (η.ball_inertia hd hr hg)
  · exact hm i j
  · rw [real_inner_comm]
    exact hm j i
  · have hi := D.inside.starProjection_inner_eq_zero (η.modeTests o (.inr i))
      (F (.inr j)) (proj_mem _ _ _)
    rw [inner_sub_left, sub_eq_zero] at hi
    change ⟪F (.inr i), F (.inr j)⟫_ℝ = _
    have hv : ⇑(η.modeTests o (.inr i)) =ᵐ[volume]
        (ball o R).indicator (fun x => Swirl.g (unitVec i) (x-o)) := by
      rw [← hd]
      exact η.mode_rep _ _
    exact hi.symm.trans ((Ball.cutoff_pair measurableSet_ball hv (η.ball_q hd hg j)).trans
      ((Ball.swirl_pair o _ _ hr).trans (by
        rw [unit_inner]
        simp [BlockValues.diag, Matrix.one_apply, CurlTests.unit_coord, eq_comm])))

end Cutoff

end Vortex
end

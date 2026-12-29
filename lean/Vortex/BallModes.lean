-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Viscous
public import Vortex.Swirl
public import Vortex.Poly
public import Vortex.Radial

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Metric CurlTests
namespace Region

/-- Zero extension of a continuous field from a bounded set. -/
def truncated (D : Region) (f : X → X) (hf : Continuous f) : Flow :=
  let η := D.has_cutoff.some
  let h := η.smooth.continuous.smul hf
  D.core ((h.memLp_of_hasCompactSupport (η.compact.smul_right (f' := f))).toLp _)

theorem truncated_rep (D : Region) (f : X → X) (hf : Continuous f) :
    ⇑(D.truncated f hf) =ᵐ[volume] D.set.indicator f := by
  let η := D.has_cutoff.some
  let g := ((η.smooth.continuous.smul hf).memLp_of_hasCompactSupport
    (p := 2) (μ := (volume : Measure X)) (η.compact.smul_right (f' := f))).toLp _
  have hg : ⇑g =ᵐ[volume] η.value • f := MemLp.coeFn_toLp _
  have hc : ⇑(D.core g) =ᵐ[volume] D.set.indicator g := MemLp.coeFn_toLp _
  filter_upwards [hg,hc] with x hx he
  change D.core g x = _
  rw [he]
  by_cases h : x ∈ D.set
  · have hη : η.value x = 1 := (η.near x (subset_closure h)).eq_of_nhds
    simp [h,hx,hη]
  · simp [h]

end Region

namespace Cutoff
variable {D : Region} (η : Cutoff D) {R : ℝ} {o : X}

theorem mode_supported (o : X) (i : Six) : η.modeTests o i ∈ vanish D.setᶜ := by
  apply (vanish D.setᶜ).smul_mem
  exact D.core_confined _

theorem mode_rep (o : X) (i : Six) :
    ⇑(η.modeTests o i) =ᵐ[volume] D.set.indicator (modes o i) := by
  have hs : agrees D.setᶜ (η.modeTests o i) 0 := η.mode_supported o i
  filter_upwards [hs,η.mode_agrees o i] with x hz hx
  by_cases h : x ∈ D.set
  · simp [h,hx h]
  · simp [h,hz h]

theorem ball_rot (hd : D.set = ball o R) (hg : Region.BallGreen o R) (i : Axis) :
    project D.inside (η.modeTests o) (.inl i) = η.rotations o i := by
  apply Submodule.starProjection_eq_self_iff.mpr
  refine ⟨hg (cross (unitVec i)) ?_ ?_ ?_ _ ?_,η.mode_supported _ _⟩
  · exact (crossB (unitVec i)).contDiff
  · intro x
    unfold Swirl.div
    change (∑ j : Axis, fderiv ℝ (crossB (unitVec i)) x (unitVec j) j) = 0
    rw [(crossB (unitVec i)).hasFDerivAt.fderiv, Fin.sum_univ_three]
    simp [crossB_apply, cross0, cross1, cross2, unit_coord]
  · exact fun x _ => (real_inner_comm _ _).trans (Swirl.inner_V_self (unitVec i) x)
  · rw [← hd]
    exact η.mode_rep _ _

theorem projected_rot_rep (hd : D.set = ball o R) (hg : Region.BallGreen o R) (i : Axis) :
    ⇑(project D.inside (η.modeTests o) (.inl i)) =ᵐ[volume]
      (ball o R).indicator (fun x => cross (unitVec i) (x-o)) := by
  rw [η.ball_rot hd hg, ← hd]
  exact η.mode_rep _ _

open scoped ContDiff in
theorem psi_smooth (R : ℝ) (b o : X) : ContDiff ℝ ∞ (fun y => Swirl.ψ R b (y-o)) := by
  have h : ContDiff ℝ ∞ (fun y : X => y-o) := contDiff_id.sub contDiff_const
  unfold Swirl.ψ
  simp_rw [← real_inner_self_eq_norm_sq]
  exact (contDiff_const.mul ((h.inner ℝ h).sub contDiff_const)).mul (contDiff_const.inner ℝ h)

theorem q_smooth (R : ℝ) (b : X) : ContDiff ℝ 1 (Swirl.q R b) := by
  unfold Swirl.q
  simp only [← real_inner_self_eq_norm_sq]
  have hi : ContDiff ℝ 1 (fun x : X => x) := contDiff_id
  have hb : ContDiff ℝ 1 (fun _ : X => b) := contDiff_const
  have c (r : ℝ) : ContDiff ℝ 1 (fun _ : X => r) := contDiff_const
  exact (c (3/5)).smul (((hb.inner ℝ hi).smul hi).add
    (((c (R^2)).sub ((c 2).mul (hi.inner ℝ hi))).smul hb))

theorem ball_q (hd : D.set = ball o R) (hg : Region.BallGreen o R) (i : Axis) :
    ⇑(project D.inside (η.modeTests o) (.inr i)) =ᵐ[volume]
      (ball o R).indicator (fun x => Swirl.q R (unitVec i) (x-o)) := by
  let b := unitVec i
  let f := fun x => Swirl.q R b (x-o)
  have hc : Continuous f := (q_smooth R b).continuous.comp (continuous_id.sub continuous_const)
  let w := D.truncated f hc
  have hw := D.truncated_rep f hc
  have hz : w ∈ D.inside := by
    refine ⟨hg (Swirl.q R b) (q_smooth R b) (Swirl.div_q R b)
      (fun _ he => Swirl.q_tangent_of_norm_eq R b he) w ?_, D.core_confined _⟩
    rw [← hd]
    exact hw
  have ha : agrees D.set w f := by
    filter_upwards [hw] with x hx h
    exact hx.trans (Set.indicator_of_mem h _)
  have he (x : X) : modes o (.inr i) x - f x = grad (fun y => Swirl.ψ R b (y-o)) x := by
    have dh := (Swirl.hasFDerivAt_ψ R b (x-o)).comp x (shift_deriv o x)
    apply PiLp.ext
    intro j
    change (Swirl.g b (x-o) - Swirl.q R b (x-o)) j =
      fderiv ℝ (Swirl.ψ R b ∘ (fun y => y-o)) x (unitVec j)
    rw [dh.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, unit_inner]
  have heq := Region.project_eq_of_grad D.gradients_inside
    (η.mode_agrees o (.inr i)) ha (psi_smooth R b o) he
  rw [Submodule.starProjection_eq_self_iff.mpr hz] at heq
  rw [project, heq, ← hd]
  exact hw

end Cutoff

end Vortex
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Modes

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open scoped ContDiff
open CurlTests Covariance

theorem unit_inner (v : X) (i : Axis) : ⟪v,unitVec i⟫_ℝ = v i := by
  simp [unitVec, EuclideanSpace.inner_single_right]

theorem grad_linear (v x : X) : grad (fun y => ⟪v,y⟫_ℝ) x = v := by
  have hd := HasFDerivAt.inner ℝ (hasFDerivAt_const v x) (hasFDerivAt_id x)
  simp only [id_eq] at hd
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y => ⟪v,y⟫_ℝ) x (unitVec i) = v i
  rw [hd.fderiv]
  simp [unit_inner]

theorem shift_smooth (a b : X) : ContDiff ℝ ∞ (shiftPotential a b) := by
  unfold shiftPotential
  simp only [← real_inner_self_eq_norm_sq]
  exact (((contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).mul
    (contDiff_const.inner ℝ contDiff_id)).sub (contDiff_const.mul
    (contDiff_id.inner ℝ contDiff_id))).add (contDiff_const.inner ℝ contDiff_id)

theorem shifted_grad (a b o x : X) :
    grad (fun y => shiftPotential a b (y-o)) x =
      cross (cross b (x-(o+a))) (x-(o+a)) - cross (cross b (x-o)) (x-o) +
        (3/2:ℝ) • cross (cross b a) (x-o) := by
  have hdiff := (shift_smooth a b).differentiable (by simp)
  have hh := (hdiff (x-o)).hasFDerivAt.comp x (shift_deriv o x)
  apply PiLp.ext
  intro i
  change fderiv ℝ (shiftPotential a b ∘ (fun y => y-o)) x (unitVec i) = _
  rw [hh.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    shift_gradient, unit_inner, ← sub_sub]

theorem shear_row (a : X) (i : Axis) :
    WithLp.toLp 2 (shear a.ofLp (3/2) (.inr i) ∘ Sum.inl) =
      (-(3/2):ℝ) • cross (unitVec i) a := by
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [shear, crossMatrix, LinearMap.toMatrix'_apply, cross, cross_apply,
      unitVec, EuclideanSpace.single]

theorem shift_mode_right (o a x : X) (i : Axis) :
    modes (o+a) (.inr i) x -
      synth (fun j => modes o j x) (shear a.ofLp (3/2) (.inr i)) =
      grad (fun y => shiftPotential a (unitVec i) (y-o)) x := by
  have hq : WithLp.toLp 2 (shear a.ofLp (3/2) (.inr i) ∘ Sum.inr) = unitVec i := by
    apply PiLp.ext
    intro j
    simp [shear, Matrix.one_apply, unit_coord, eq_comm]
  rw [shifted_grad, synth_modes, shear_row, hq, profile]
  change cross (cross (unitVec i) (x-(o+a))) (x-(o+a)) -
    (crossB.flip (x-o) ((-(3/2):ℝ) • cross (unitVec i) a) + _) = _
  rw [map_smul, neg_smul, ContinuousLinearMap.flip_apply, crossB_apply]
  abel

theorem shift_rot (o a x : X) (i : Axis) :
    rot (o+a) i x - rot o i x = grad (fun y => ⟪-cross (unitVec i) a,y⟫_ℝ) x := by
  rw [grad_linear, rot, rot, ← crossB_apply, ← crossB_apply, ← crossB_apply,
    ← sub_sub, map_sub]
  abel

namespace Region
variable {D : Region} {o a : X}

/-- A gradient change does not affect the projected field. -/
theorem project_eq_of_grad (hg : D.InteriorGradients) {v w : Flow}
    {f g : X → X} {p : X → ℝ}
    (hv : agrees D.set v f) (hw : agrees D.set w g) (hp : ContDiff ℝ ∞ p)
    (heq : ∀ x, f x - g x = grad p x) :
    D.inside.starProjection v = D.inside.starProjection w := by
  rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
  apply hg _ p _ hp
  filter_upwards [hv, hw, Lp.coeFn_sub v w] with x hf hk hx he
  rw [hx, Pi.sub_apply, hf he, hk he, heq]

theorem rotations_shift (hg : D.InteriorGradients) {v w : Axis → Flow}
    (hv : ∀ i, agrees D.set (v i) (rot o i))
    (hw : ∀ i, agrees D.set (w i) (rot (o+a) i)) :
    project D.inside w = project D.inside v ∧ D.inertia w = D.inertia v := by
  have h : project D.inside w = project D.inside v := by
    funext i
    exact project_eq_of_grad hg (hw i) (hv i)
      (p := fun y => ⟪-cross (unitVec i) a,y⟫_ℝ) (contDiff_const.inner ℝ contDiff_id) (fun x => shift_rot o a x i)
  exact ⟨h, congrArg (gram ℝ) h⟩

theorem modes_shift (hg : D.InteriorGradients) {v w : Six → Flow}
    (hv : ∀ i, agrees D.set (v i) (modes o i))
    (hw : ∀ i, agrees D.set (w i) (modes (o+a) i)) (i : Six) :
    project D.inside w i = synth (project D.inside v) (shear a.ofLp (3/2) i) := by
  rw [synth_project]
  have he := synth_agrees hv (shear a.ofLp (3/2) i)
  rcases i with i | i
  · refine project_eq_of_grad hg (hw (.inl i)) he
      (p := fun y => ⟪-cross (unitVec i) a,y⟫_ℝ) (contDiff_const.inner ℝ contDiff_id) fun x => ?_
    have hs : shear a.ofLp (3/2) (.inl i) = Pi.single (.inl i) 1 := by
      funext j
      rcases j with j | j <;> simp [shear, Matrix.one_apply, Pi.single_apply, eq_comm]
    simpa [hs, synth, Pi.single_apply, ite_smul, modes] using shift_rot o a x i
  · refine project_eq_of_grad hg (hw (.inr i)) he
      (p := fun y => shiftPotential a (unitVec i) (y-o)) ?_ (fun x => shift_mode_right o a x i)
    exact (shift_smooth a (unitVec i)).comp (contDiff_id.sub contDiff_const)

end Region

end Vortex
end

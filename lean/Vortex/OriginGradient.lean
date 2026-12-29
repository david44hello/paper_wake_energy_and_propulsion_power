-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Fields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

def shiftPotential (a b r : X) : ℝ :=
  1/2 * ⟪a,r⟫_ℝ * ⟪b,r⟫_ℝ - 1/2 * ⟪a,b⟫_ℝ * ‖r‖^2 +
    ⟪cross (cross b a) a, r⟫_ℝ

private lemma fderiv_shiftPotential (a b r d : X) :
    fderiv ℝ (shiftPotential a b) r d =
      1 / 2 * ⟪a, d⟫_ℝ * ⟪b, r⟫_ℝ + 1 / 2 * ⟪a, r⟫_ℝ * ⟪b, d⟫_ℝ -
        ⟪a, b⟫_ℝ * ⟪r, d⟫_ℝ + ⟪cross (cross b a) a, d⟫_ℝ := by
  have hhalf : HasFDerivAt (fun _ : X => (1 / 2 : ℝ)) (0 : X →L[ℝ] ℝ) r :=
    hasFDerivAt_const (1 / 2 : ℝ) r
  have ha := HasFDerivAt.inner ℝ (hasFDerivAt_const a r) (hasFDerivAt_id r)
  have hb := HasFDerivAt.inner ℝ (hasFDerivAt_const b r) (hasFDerivAt_id r)
  have h1 := (hhalf.mul ha).mul hb
  have hcab : HasFDerivAt (fun _ : X => 1 / 2 * ⟪a, b⟫_ℝ) (0 : X →L[ℝ] ℝ) r :=
    hasFDerivAt_const (1 / 2 * ⟪a, b⟫_ℝ) r
  have hrr := HasFDerivAt.inner ℝ (hasFDerivAt_id r) (hasFDerivAt_id r)
  have h2 := hcab.mul hrr
  have h3 := HasFDerivAt.inner ℝ (hasFDerivAt_const (cross (cross b a) a) r) (hasFDerivAt_id r)
  have h : HasFDerivAt (shiftPotential a b) (_ : X →L[ℝ] ℝ) r :=
    ((h1.sub h2).add h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [shiftPotential, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq,
        real_inner_self_eq_norm_sq])
  rw [h.fderiv]
  have hcomm : ⟪d, r⟫_ℝ = ⟪r, d⟫_ℝ := real_inner_comm _ _
  simp [hcomm]
  ring

private lemma inner_cross_cross (u v w d : X) :
    ⟪cross (cross u v) w, d⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, d⟫_ℝ - ⟪v, w⟫_ℝ * ⟪u, d⟫_ℝ := by
  simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, star_trivial, cross_apply]
  ring

private lemma shift_vector_identity (a b r d : X) :
    1 / 2 * ⟪a, d⟫_ℝ * ⟪b, r⟫_ℝ + 1 / 2 * ⟪a, r⟫_ℝ * ⟪b, d⟫_ℝ -
      ⟪a, b⟫_ℝ * ⟪r, d⟫_ℝ + ⟪cross (cross b a) a, d⟫_ℝ =
    ⟪cross (cross b (r - a)) (r - a) - cross (cross b r) r +
      (3 / 2 : ℝ) • cross (cross b a) r, d⟫_ℝ := by
  rw [inner_add_left, inner_sub_left, real_inner_smul_left]
  rw [inner_cross_cross, inner_cross_cross, inner_cross_cross, inner_cross_cross]
  simp only [inner_sub_left, inner_sub_right]
  have hab : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
  have har : ⟪r, a⟫_ℝ = ⟪a, r⟫_ℝ := real_inner_comm _ _
  rw [hab, har]
  ring

theorem shift_gradient (a b r d : X) :
    fderiv ℝ (shiftPotential a b) r d =
    ⟪cross (cross b (r-a)) (r-a) - cross (cross b r) r +
        (3/2 : ℝ) • cross (cross b a) r, d⟫_ℝ := by
  rw [fderiv_shiftPotential, shift_vector_identity]

end Vortex
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Definitions
public import Wake.Upper
public import Wake.EndDomain

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### Isometries that keep the axial coordinate -/

/-- An isometry `x ↦ e x + c` that keeps the axial coordinate. -/
structure Lateral (e : X ≃ₗᵢ[ℝ] X) (c : X) : Prop where
  linear : ∀ x, e x 0 = x 0
  offset : c 0 = 0

namespace Lateral
variable {e : X ≃ₗᵢ[ℝ] X} {c : X}

theorem symm_coord (h : Lateral e c) (x : X) : e.symm x 0 = x 0 := by
  have := h.linear (e.symm x)
  rw [e.apply_symm_apply] at this
  exact this.symm

theorem symm_axis (h : Lateral e c) : e.symm (unitVec 0) = unitVec 0 := by
  have hc (y : X) : ⟪unitVec 0, y⟫_ℝ = y 0 := by simp [unitVec, EuclideanSpace.inner_single_left]
  refine ext_inner_right ℝ fun y => ?_
  rw [← e.inner_map_map, e.apply_symm_apply, hc, hc, h.linear]

theorem rsq_map (h : Lateral e c) (x : X) : rsq (e x) = rsq x := by
  have h1 : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by rw [e.norm_map]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three] at h1
  simp only [Real.norm_eq_abs, sq_abs, h.linear] at h1
  unfold rsq; linarith

/-- The isometry as a homeomorphism. -/
def homeo (e : X ≃ₗᵢ[ℝ] X) (c : X) : X ≃ₜ X := e.toHomeomorph.trans (Homeomorph.addRight c)

theorem homeo_apply (x : X) : homeo e c x = e x + c := rfl

theorem homeo_symm (y : X) : (homeo e c).symm y = e.symm (y - c) := by
  apply (homeo e c).injective
  rw [Homeomorph.apply_symm_apply, homeo_apply, e.apply_symm_apply, sub_add_cancel]

theorem measurePreserving : MeasurePreserving (homeo e c) (volume : Measure X) volume :=
  (measurePreserving_add_right volume c).comp e.measurePreserving

theorem slab_preimage (h : Lateral e c) (a b : ℝ) : homeo e c ⁻¹' slab a b = slab a b := by
  ext x
  simp only [Set.mem_preimage, homeo_apply, slab, Set.mem_ofPred_eq, PiLp.add_apply, h.linear,
    h.offset, add_zero]

theorem slab_mp (h : Lateral e c) (a b : ℝ) : MeasurePreserving (homeo e c)
    ((volume : Measure X).restrict (slab a b)) (volume.restrict (slab a b)) := by
  have := (measurePreserving (e := e) (c := c)).restrict_preimage (s := slab a b)
    (slab_measurable a b)
  rwa [h.slab_preimage] at this

theorem test {l : ℝ} (h : Lateral e c) {f : X → ℝ} (hf : PeriodicTest l f) :
    PeriodicTest l fun y => f (e.symm (y - c)) := by
  refine ⟨hf.smooth.comp (e.symm.contDiff.comp (contDiff_id.sub contDiff_const)), fun y => ?_, ?_⟩
  · have h1 : e.symm (shift l y - c) = shift l (e.symm (y - c)) := by
      rw [shift, shift, add_sub_right_comm, map_add, map_smul, h.symm_axis]
    rw [h1, hf.periodic]
  · obtain ⟨R, hR⟩ := hf.compact
    refine ⟨2 * R + 2 * rsq c, fun y hy => hR _ ?_⟩
    have h1 := h.rsq_map (e.symm (y - c))
    rw [e.apply_symm_apply] at h1
    rw [← h1]
    have h2 : rsq y ≤ 2 * rsq (y - c) + 2 * rsq c := by
      simp only [rsq, PiLp.sub_apply]
      nlinarith [sq_nonneg (y 1 - c 1 - c 1), sq_nonneg (y 2 - c 2 - c 2)]
    linarith

theorem grad_test {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x : X) :
    grad (fun y => f (e.symm (y - c))) (e x + c) = e (grad f x) := by
  refine ext_inner_right ℝ fun v => ?_
  have h1 : HasFDerivAt (fun y : X => e.symm (y - c)) (e.symm : X →L[ℝ] X) (e x + c) :=
    (e.symm : X ≃L[ℝ] X).hasFDerivAt.comp (e x + c) ((hasFDerivAt_id _).sub_const c)
  have h2 : e.symm (e x + c - c) = x := by rw [add_sub_cancel_right, e.symm_apply_apply]
  have h3 : HasFDerivAt f (fderiv ℝ f x) (e.symm (e x + c - c)) := by
    rw [h2]; exact (hf.differentiable (by simp) x).hasFDerivAt
  have h4 := h3.comp (e x + c) h1
  rw [grad_inner, show fderiv ℝ (fun y => f (e.symm (y - c))) (e x + c) = _ from h4.fderiv]
  change fderiv ℝ f x (e.symm v) = _
  rw [← grad_inner, ← e.inner_map_map, e.apply_symm_apply]

/-- The isometry carries periodic solenoidal fields to such fields with the same norm. -/
theorem transport {l : ℝ} (h : Lateral e c) {u : PerFlow l} (hu : u ∈ perSol l) :
    ∃ v ∈ perSol l, (⇑v =ᵐ[volume.restrict (slab 0 l)] fun x => e.symm (u (e x + c))) ∧
      ‖v‖ = ‖u‖ := by
  have hmp := h.slab_mp 0 l
  have h1 : MemLp (fun x => u (e x + c)) 2 ((volume : Measure X).restrict (slab 0 l)) :=
    (Lp.memLp u).comp_measurePreserving hmp
  have h2 : MemLp (fun x => e.symm (u (e x + c))) 2
      ((volume : Measure X).restrict (slab 0 l)) :=
    (e.symm : X →L[ℝ] X).comp_memLp' h1
  refine ⟨h2.toLp _, toLp_mem_perSol h2 fun f hf => ?_, h2.coeFn_toLp, ?_⟩
  · have h3 := mem_perSol_iff.1 hu _ (h.test hf)
    have hemb : MeasurableEmbedding (homeo e c) := (homeo e c).measurableEmbedding
    have h4 := hmp.integral_comp hemb
      (fun y => ⟪u y, grad (fun y => f (e.symm (y - c))) y⟫_ℝ)
    rw [h3] at h4
    refine Eq.trans ?_ h4
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ⟪e.symm (u (e x + c)), grad f x⟫_ℝ = ⟪u (e x + c), grad _ (e x + c)⟫_ℝ
    rw [grad_test hf.smooth, ← e.inner_map_map, e.apply_symm_apply]
  · rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    have h5 : eLpNorm (fun x => e.symm (u (e x + c))) 2 (volume.restrict (slab 0 l)) =
        eLpNorm (fun x => u (e x + c)) 2 (volume.restrict (slab 0 l)) :=
      eLpNorm_congr_norm_ae h2.aestronglyMeasurable h1.aestronglyMeasurable
        (ae_of_all _ fun x => e.symm.norm_map _)
    rw [h5]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) hmp

/-- A cell that the isometry maps into another cell of the same period has at most the energy
of the other cell for the transported motion. -/
theorem energy_le {C D : Cell} (h : Lateral e c) (hl : C.length = D.length)
    (hin : ∀ x ∈ C.lift, e x + c ∈ D.lift) {p q : Fin 4 → ℝ}
    (hq : ∀ x, e (motion q x) = motion p (e x + c)) {ρ : ℝ} (hρ : 0 < ρ) :
    q ⬝ᵥ (C.density ρ *ᵥ q) ≤ p ⬝ᵥ (D.density ρ *ᵥ p) := by
  obtain ⟨l, hl0, R, hR, S, hS, hne, hper, hw⟩ := C
  obtain ⟨l', hl0', R', hR', S', hS', hne', hper', hw'⟩ := D
  dsimp only at hl hin
  subst hl
  set C : Cell := ⟨l, hl0, R, hR, S, hS, hne, hper, hw⟩ with hC
  set D : Cell := ⟨l, hl0', R', hR', S', hS', hne', hper', hw'⟩ with hD
  have hp := D.synth_isField p
  obtain ⟨v, hv, he, hn⟩ := h.transport hp.solenoidal
  have h1 : ∀ᵐ x ∂volume.restrict (slab 0 l), e x + c ∈ D.lift →
      synth D.field p (e x + c) = motion p (e x + c) :=
    (h.slab_mp 0 l).quasiMeasurePreserving.ae hp.interior
  have hk := C.kelvin (C.synth_isField q) hv (by
    filter_upwards [he, h1] with x h2 h3 hx
    rw [h2, h3 (hin x hx), ← hq, e.symm_apply_apply])
  rw [C.density_quadratic ρ q (C.synth_isField q), D.density_quadratic ρ p hp, ← hn]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

end Lateral

/-! ### Cells symmetric about the axis -/

theorem flip_lateral {i : Fin 3} (hi : i ≠ 0) : Lateral (flip i) 0 :=
  ⟨fun x => by rw [flip_apply, ite_eq_right hi.symm], rfl⟩

theorem flip_rsq {i : Fin 3} (hi : i ≠ 0) (x : X) : rsq (flip i x) = rsq x :=
  (flip_lateral hi).rsq_map x

theorem flip_flip (i : Fin 3) (x : X) : flip i (flip i x) = x := by
  ext j; rw [flip_apply, flip_apply]; split_ifs <;> simp

/-- The reflected motion. A reflection changes the sign of the rotation. -/
def reflect (i : Fin 3) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0, if i = 1 then -q 1 else q 1, if i = 2 then -q 2 else q 2, -q 3]

theorem flip_motion {i : Fin 3} (hi : i ≠ 0) (q : Fin 4 → ℝ) (x : X) :
    flip i (motion q x) = motion (reflect i q) (flip i x + 0) := by
  rw [add_zero, motion_eq, motion_eq]
  ext j
  fin_cases i
  · exact absurd rfl hi
  · fin_cases j <;> simp [flip_apply, reflect]; ring
  · fin_cases j <;> simp [flip_apply, reflect]; ring

theorem Cell.reflect_density (C : Cell) {ρ : ℝ} (hρ : 0 < ρ) {i : Fin 3} (hi : i ≠ 0)
    (hC : ∀ x ∈ C.lift, flip i x ∈ C.lift) (q : Fin 4 → ℝ) :
    q ⬝ᵥ (C.density ρ *ᵥ q) = reflect i q ⬝ᵥ (C.density ρ *ᵥ reflect i q) := by
  have hin : ∀ x ∈ C.lift, flip i x + 0 ∈ C.lift := fun x hx => by rw [add_zero]; exact hC x hx
  refine le_antisymm ((flip_lateral hi).energy_le rfl hin (flip_motion hi q) hρ) ?_
  have h2 : reflect i (reflect i q) = q := by
    ext j; fin_cases i <;> fin_cases j <;> simp [reflect]
  have h := (flip_lateral hi).energy_le rfl hin (flip_motion hi (reflect i q)) hρ
  rwa [h2] at h

end Wake
end

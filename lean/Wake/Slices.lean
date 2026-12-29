-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Definitions
public import Vortex.Solenoidal

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### Translations along the axis -/

theorem shift_shift_neg (a : ℝ) (x : X) : shift a (shift (-a) x) = x := by
  rw [shift_shift, add_neg_cancel, shift_zero]

/-- The translation as a homeomorphism. -/
def shiftHomeo (a : ℝ) : X ≃ₜ X := Homeomorph.addRight (a • unitVec 0)

theorem shiftHomeo_apply (a : ℝ) (x : X) : shiftHomeo a x = shift a x := rfl

theorem shift_mp (a : ℝ) : MeasurePreserving (shift a) (volume : Measure X) volume :=
  measurePreserving_add_right volume _

theorem shift_emb (a : ℝ) : MeasurableEmbedding (shift a) := (shiftHomeo a).measurableEmbedding

theorem mem_shift_image {a : ℝ} {S : Set X} {x : X} : x ∈ shift a '' S ↔ shift (-a) x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [shift_neg_shift]
  · intro h; exact ⟨_, h, shift_shift_neg a x⟩

theorem shift_image_eq (a : ℝ) (S : Set X) : shift a '' S = shift (-a) ⁻¹' S := by
  ext x; exact mem_shift_image

theorem integral_shift (a : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) :
    ∫ x, f (shift a x) = ∫ x, f x := (shift_mp a).integral_comp (shift_emb a) f

theorem setIntegral_shift (a : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (S : Set X) : ∫ x in shift a ⁻¹' S, f (shift a x) = ∫ x in S, f x :=
  (shift_mp a).setIntegral_preimage_emb (shift_emb a) f S

theorem shift_contDiff (a : ℝ) : ContDiff ℝ ∞ (shift a) := by unfold shift; fun_prop

theorem fderiv_comp_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E)
    (a : ℝ) (x : X) : fderiv ℝ (fun y => f (shift a y)) x = fderiv ℝ f (shift a x) := by
  unfold shift; exact fderiv_comp_add_right _

theorem grad_comp_shift (f : X → ℝ) (a : ℝ) (x : X) :
    grad (fun y => f (shift a y)) x = grad f (shift a x) := by
  unfold grad; rw [fderiv_comp_shift]

theorem compact_comp_shift {E : Type*} [Zero E] {f : X → E} (hf : HasCompactSupport f) (a : ℝ) :
    HasCompactSupport (fun y => f (shift a y)) := hf.comp_homeomorph (shiftHomeo a)

/-! ### Coordinates -/

/-- The point with the given coordinates. -/
def pt (p : ℝ × ℝ × ℝ) : X := !₂[p.1, p.2.1, p.2.2]

@[simp] theorem pt_zero (p : ℝ × ℝ × ℝ) : pt p 0 = p.1 := rfl
@[simp] theorem pt_one (p : ℝ × ℝ × ℝ) : pt p 1 = p.2.1 := rfl
@[simp] theorem pt_two (p : ℝ × ℝ × ℝ) : pt p 2 = p.2.2 := rfl

/-- Cartesian coordinates, the axial one first. -/
def coords : X ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

theorem coords_apply (x : X) : coords x = (x 0, x 1, x 2) := rfl

theorem coords_symm_apply (p : ℝ × ℝ × ℝ) : coords.symm p = pt p := by
  apply coords.injective
  rw [MeasurableEquiv.apply_symm_apply]; rfl

theorem coords_mp : MeasurePreserving coords (volume : Measure X) volume :=
  ((MeasurePreserving.id _).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

theorem pt_mp : MeasurePreserving pt volume (volume : Measure X) := by
  have h := coords_mp.symm
  have he : (coords.symm : ℝ × ℝ × ℝ → X) = pt := funext coords_symm_apply
  rwa [he] at h

theorem pt_emb : MeasurableEmbedding pt := by
  have he : (coords.symm : ℝ × ℝ × ℝ → X) = pt := funext coords_symm_apply
  rw [← he]; exact coords.symm.measurableEmbedding

theorem pt_continuous : Continuous pt := by unfold pt; fun_prop

theorem integral_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) :
    ∫ p, f (pt p) = ∫ x, f x := pt_mp.integral_comp pt_emb f

theorem integrable_pt {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : Integrable f volume) :
    Integrable (fun p => f (pt p)) volume := (pt_mp.integrable_comp_emb pt_emb).mpr hf

/-- Fubini with the axial coordinate as inner variable. -/
theorem integral_axial {f : X → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = ∫ y : ℝ × ℝ, ∫ s : ℝ, f (pt (s, y)) := by
  rw [← integral_pt f, Measure.volume_eq_prod]
  exact integral_prod_symm _ (integrable_pt hf)

/-- Fubini with the axial coordinate as outer variable. -/
theorem integral_cross {f : X → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = ∫ s : ℝ, ∫ y : ℝ × ℝ, f (pt (s, y)) := by
  rw [← integral_pt f, Measure.volume_eq_prod]
  exact integral_prod _ (integrable_pt hf)

theorem plane_null (c : ℝ) : (volume : Measure X) {x | x 0 = c} = 0 := by
  have h : {x : X | x 0 = c} = coords ⁻¹' ({c} ×ˢ Set.univ) := by
    ext x; simp [coords_apply]
  rw [h, coords_mp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem coord_measurable (i : Fin 3) : Measurable (fun x : X => x i) := by fun_prop

theorem slab_measurable (a b : ℝ) : MeasurableSet (slab a b) :=
  (measurableSet_lt measurable_const (coord_measurable 0)).inter
    (measurableSet_lt (coord_measurable 0) measurable_const)

theorem slab_open (a b : ℝ) : IsOpen (slab a b) :=
  (isOpen_lt continuous_const (coord_continuous 0)).inter
    (isOpen_lt (coord_continuous 0) continuous_const)

/-- Half-open slabs. -/
def box (a b : ℝ) : Set X := {x | a ≤ x 0 ∧ x 0 < b}

theorem box_measurable (a b : ℝ) : MeasurableSet (box a b) :=
  (measurableSet_le measurable_const (coord_measurable 0)).inter
    (measurableSet_lt (coord_measurable 0) measurable_const)

theorem box_ae_slab (a b : ℝ) : box a b =ᵐ[(volume : Measure X)] slab a b := by
  have h : ∀ᵐ x ∂(volume : Measure X), x 0 ≠ a := by
    rw [ae_iff]; simpa using plane_null a
  filter_upwards [h] with x hx
  exact ⟨fun hh => ⟨lt_of_le_of_ne hh.1 (Ne.symm hx), hh.2⟩, fun hh => ⟨hh.1.le, hh.2⟩⟩

theorem restrict_box (a b : ℝ) :
    (volume : Measure X).restrict (box a b) = volume.restrict (slab a b) :=
  Measure.restrict_congr_set (box_ae_slab a b)

/-! ### Membership in the solenoidal space -/

theorem grad_memLp {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp (grad φ) 2 (volume : Measure X) := by
  have hcont : Continuous (grad φ) := by
    have h := hφ.continuous_fderiv (by simp)
    unfold grad; fun_prop
  refine hcont.memLp_of_hasCompactSupport ?_
  refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  by_contra h
  exact hx (by ext i; simp [grad, fderiv_of_notMem_tsupport ℝ h])

theorem mem_sol_iff {u : Flow} : u ∈ sol ↔ ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, ⟪u x, grad φ x⟫_ℝ = 0 := by
  constructor
  · intro hu φ hφ hc
    have h := (Submodule.mem_orthogonal' _ _).1 hu ((grad_memLp hφ hc).toLp _)
      (Submodule.subset_span ⟨φ, hφ, hc, MemLp.coeFn_toLp _⟩)
    rw [L2.inner_def] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards [(grad_memLp hφ hc).coeFn_toLp] with x hx
    rw [hx]
  · intro h
    have hle : gradients ≤ (Submodule.span ℝ {u})ᗮ := by
      unfold gradients
      apply Submodule.span_le.mpr
      rintro g ⟨φ, hφ, hc, hg⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [L2.inner_def, ← h φ hφ hc]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
    exact (Submodule.mem_orthogonal _ _).2 fun g hg =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hg)

theorem toLp_mem_sol {f : X → X} (hf : MemLp f 2 (volume : Measure X))
    (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, ⟪f x, grad φ x⟫_ℝ = 0) :
    hf.toLp f ∈ sol := by
  apply mem_sol_iff.2
  intro φ hφ hc
  rw [← h φ hφ hc]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

end Wake
end

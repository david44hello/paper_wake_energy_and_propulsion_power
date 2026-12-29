-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Ramp
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-- A linear functional bounded by the norm of a linear map is represented by a vector. -/
theorem exists_representative {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (T : V →ₗ[ℝ] H)
    (f : V →ₗ[ℝ] ℝ) {C : ℝ} (h : ∀ v, |f v| ≤ C * ‖T v‖) : ∃ z : H, ∀ v, f v = ⟪z, T v⟫_ℝ := by
  have hk : T.ker ≤ f.ker := fun v hv => by
    have h0 := h v
    rw [LinearMap.mem_ker.1 hv, norm_zero, mul_zero] at h0
    exact LinearMap.mem_ker.2 (abs_nonpos_iff.1 h0)
  let g : T.range →ₗ[ℝ] ℝ := (T.ker.liftQ f hk) ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  have hg (v : V) : g ⟨T v, v, rfl⟩ = f v := by
    have he : T.quotKerEquivRange.symm ⟨T v, v, rfl⟩ = T.ker.mkQ v := by
      rw [LinearEquiv.symm_apply_eq]
      ext; exact (T.quotKerEquivRange_apply_mk v).symm
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he]
    exact T.ker.liftQ_apply f v
  let gc : T.range →L[ℝ] ℝ := g.mkContinuous C (by
    rintro ⟨_, v, rfl⟩
    rw [hg]; exact h v)
  obtain ⟨F, hF, _⟩ := _root_.exists_extension_norm_eq T.range gc
  refine ⟨(InnerProductSpace.toDual ℝ H).symm F, fun v => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, ← hg v]
  exact (hF ⟨T v, v, rfl⟩).symm

/-- Test functions as a vector space. -/
def testSpace : Submodule ℝ (X → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' := fun c _ ha => ⟨contDiff_const.smul ha.1, ha.2.smul_left (f := fun _ => c)⟩

theorem grad_add {φ ψ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (x : X) :
    grad (φ + ψ) x = grad φ x + grad ψ x := by
  ext i
  simp [grad, fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]

theorem grad_smul {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (x : X) :
    grad (c • φ) x = c • grad φ x := by
  ext i
  simp [grad, fderiv_const_smul (hφ.differentiable (by simp) x)]

/-- Gradients of test functions, cut off outside `E`. -/
def cutGrad (E : Set X) (hE : MeasurableSet E) : testSpace →ₗ[ℝ] Flow where
  toFun φ := ((grad_memLp φ.2.1 φ.2.2).indicator hE.nullMeasurableSet).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    refine Eventually.of_forall fun x => ?_
    by_cases h : x ∈ E <;>
      simp [h, grad_add φ.2.1 ψ.2.1 x]
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    refine Eventually.of_forall fun x => ?_
    by_cases h : x ∈ E <;>
      simp [h, grad_smul φ.2.1 c x]

theorem cutGrad_norm {E : Set X} (hE : MeasurableSet E) (φ : testSpace) :
    ‖cutGrad E hE φ‖ ^ 2 = ∫ x in E, ‖grad (φ : X → ℝ) x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [((grad_memLp φ.2.1 φ.2.2).indicator hE.nullMeasurableSet).coeFn_toLp] with x hx
  change ⟪(cutGrad E hE φ : X → X) x, (cutGrad E hE φ : X → X) x⟫_ℝ = _
  have hx' : (cutGrad E hE φ : X → X) x = E.indicator (grad (φ : X → ℝ)) x := hx
  rw [hx', real_inner_self_eq_norm_sq]
  by_cases h : x ∈ E <;> simp [h]

/-- Solve `-div z = h` with a field that vanishes off `E`, given a bound by the gradient
on `E`. -/
theorem exists_flux {E : Set X} (hE : MeasurableSet E) {h : X → ℝ}
    (hi : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => h x * φ x) volume) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, h x * φ x) ^ 2 ≤ C * ∫ x in E, ‖grad φ x‖ ^ 2) :
    ∃ z : Flow, (∀ᵐ x ∂(volume : Measure X), x ∉ E → z x = 0) ∧
      ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, ⟪z x, grad φ x⟫_ℝ = ∫ x, h x * φ x := by
  let f : testSpace →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ x, h x * (φ : X → ℝ) x
      map_add' := fun φ ψ => by
        rw [← integral_add (hi _ φ.2.1 φ.2.2) (hi _ ψ.2.1 ψ.2.2)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp; ring
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp; ring }
  obtain ⟨z, hz⟩ := exists_representative (cutGrad E hE) f (C := √C) fun φ => by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC, cutGrad_norm]
    exact hb _ φ.2.1 φ.2.2
  have hm : MemLp (E.indicator z) 2 (volume : Measure X) :=
    (Lp.memLp z).indicator hE.nullMeasurableSet
  refine ⟨hm.toLp _, ?_, fun φ hφ hc => ?_⟩
  · filter_upwards [hm.coeFn_toLp] with x hx h
    rw [hx, Set.indicator_of_notMem h]
  · have h1 := hz ⟨φ, hφ, hc⟩
    rw [L2.inner_def] at h1
    refine Eq.trans ?_ h1.symm
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp,
      ((grad_memLp hφ hc).indicator hE.nullMeasurableSet).coeFn_toLp] with x hx hy
    have hy' : (cutGrad E hE ⟨φ, hφ, hc⟩ : X → X) x = E.indicator (grad φ) x := hy
    rw [hx, hy']
    by_cases h : x ∈ E <;> simp [h]

end Wake
end

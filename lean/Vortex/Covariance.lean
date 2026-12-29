-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Fields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Covariance

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem form_congr (S : Matrix ι ι ℝ) (hS : IsUnit S)
    (M : Matrix ι ι ℝ) (p : ι → ℝ) :
    form (S * M * Sᵀ) (S *ᵥ p) = form M p := by
  have cancel : S⁻¹ *ᵥ (S *ᵥ p) = p := by
    let := hS.invertible
    rw [mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec]
  unfold form
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    ← mulVec_mulVec, ← mulVec_mulVec, cancel, dotProduct_transpose_mulVec,
    cancel, dotProduct_comm]

theorem change (c : ℝ) (S : Matrix ι ι ℝ) (hS : IsUnit S)
    (v w : ι → H) (hvw : ∀ i, w i = synth v (S i))
    (u : H) (p : ι → ℝ) :
    moments c w u = S *ᵥ moments c v u ∧
    tensor c w = S * tensor c v * Sᵀ ∧
    form (tensor c w) (S *ᵥ p) = form (tensor c v) p := by
  have ht : tensor c w = S * tensor c v * Sᵀ := by
    ext i j
    rw [Matrix.mul_mul_apply, Matrix.transpose_transpose, tensor_pairing]
    change c * ⟪w i, w j⟫_ℝ = _
    rw [hvw i, hvw j]
  refine ⟨?_, ht, ?_⟩
  · funext i
    change c * ⟪w i, u⟫_ℝ = S i ⬝ᵥ moments c v u
    rw [hvw i, duality]
  · rw [ht]
    exact form_congr S hS (tensor c v) p

theorem crossMatrix_mulVec (a b : Axis → ℝ) :
    crossMatrix a *ᵥ b = a ⨯₃ b :=
  LinearMap.toMatrix'_mulVec (crossProduct a) b

theorem shear_isUnit (a : Axis → ℝ) (k : ℝ) : IsUnit (shear a k) := by
  rw [Matrix.isUnit_iff_isUnit_det, shear, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]
  exact isUnit_one

theorem shear_mulVec (a : Axis → ℝ) (k : ℝ) (I L : Axis → ℝ) :
    shear a k *ᵥ Sum.elim I L = Sum.elim I (L - k • (a ⨯₃ I)) := by
  simp only [shear, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  rw [Matrix.smul_mulVec, crossMatrix_mulVec, neg_smul, neg_add_eq_sub]

theorem shear_mulVec_one (a I L : Axis → ℝ) :
    shear a 1 *ᵥ Sum.elim I L = Sum.elim I (L - (a ⨯₃ I)) := by
  rw [shear_mulVec, one_smul]

theorem shear_mulVec_three_halves (a I L : Axis → ℝ) :
    shear a (3 / 2) *ᵥ Sum.elim I L =
      Sum.elim I (L - (3 / 2 : ℝ) • (a ⨯₃ I)) :=
  shear_mulVec a (3 / 2) I L

theorem change_shear (c : ℝ) (a : Axis → ℝ) (k : ℝ)
    (v w : Six → H) (hvw : ∀ i, w i = synth v (shear a k i))
    (u : H) (I L : Axis → ℝ) :
    moments c w u = shear a k *ᵥ moments c v u ∧
    tensor c w = shear a k * tensor c v * (shear a k)ᵀ ∧
    form (tensor c w) (Sum.elim I (L - k • (a ⨯₃ I))) =
      form (tensor c v) (Sum.elim I L) := by
  simpa only [shear_mulVec] using
    Vortex.Covariance.change c (shear a k) (shear_isUnit a k) v w hvw u (Sum.elim I L)

end Vortex.Covariance
end

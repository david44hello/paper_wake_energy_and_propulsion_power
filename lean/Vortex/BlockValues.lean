-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Fields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.BlockValues

set_option autoImplicit false

def diag (a b : ℝ) : Matrix Six Six ℝ :=
  Matrix.fromBlocks (a • (1 : Matrix Axis Axis ℝ)) 0 0 (b • (1 : Matrix Axis Axis ℝ))

theorem diag_mulVec (a b : ℝ) (I L : Axis → ℝ) :
    diag a b *ᵥ Sum.elim I L = Sum.elim (a • I) (b • L) := by
  simp only [diag, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add]

theorem diag_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (diag a b)⁻¹ = diag a⁻¹ b⁻¹ := by
  apply Matrix.inv_eq_right_inv
  simp only [diag, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha.ne',
    mul_inv_cancel₀ hb.ne', one_smul, Matrix.fromBlocks_one]

theorem diag_solve (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (I L : Axis → ℝ) :
    (diag a b)⁻¹ *ᵥ Sum.elim I L = Sum.elim (a⁻¹ • I) (b⁻¹ • L) := by
  rw [diag_inv a b ha hb, diag_mulVec]

theorem diag_form (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (I L : Axis → ℝ) :
    form (diag a b) (Sum.elim I L) = (I ⬝ᵥ I) / a + (L ⬝ᵥ L) / b := by
  rw [form, diag_solve a b ha hb, sumElim_dotProduct_sumElim]
  simp only [dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

theorem kinetic_form (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R) (I L : Axis → ℝ) :
    form (diag (2 * π * ρ * R^3) (8 * π * ρ * R^5 / 15)) (Sum.elim I L) / 2 =
      (I ⬝ᵥ I) / (4 * π * ρ * R^3) + 15 * (L ⬝ᵥ L) / (16 * π * ρ * R^5) := by
  rw [diag_form (2 * π * ρ * R^3) (8 * π * ρ * R^5 / 15)
    (by positivity) (by positivity)]
  field_simp
  ring

theorem coupled_coefficients (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R) (I L : Axis → ℝ) :
    (diag (8 * π * R^5 / 15) (24 * π * R^7 / 175))⁻¹ *ᵥ
        Sum.elim ((2 / ρ : ℝ) • I) ((3 / ρ : ℝ) • L) =
      Sum.elim ((15 / (4 * π * ρ * R^5)) • I) ((175 / (8 * π * ρ * R^7)) • L) := by
  rw [diag_solve (8 * π * R^5 / 15) (24 * π * R^7 / 175)
    (by positivity) (by positivity)]
  funext i
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

theorem coupled_viscous_form (ρ μ R : ℝ) (hρ : 0 < ρ) (_hμ : 0 < μ) (hR : 0 < R)
    (I L : Axis → ℝ) :
    μ * form (diag (8 * π * R^5 / 15) (24 * π * R^7 / 175))
        (Sum.elim ((2 / ρ : ℝ) • I) ((3 / ρ : ℝ) • L)) =
      15 * μ * (I ⬝ᵥ I) / (2 * π * ρ^2 * R^5) +
      525 * μ * (L ⬝ᵥ L) / (8 * π * ρ^2 * R^7) := by
  rw [form, coupled_coefficients ρ R hρ hR, sumElim_dotProduct_sumElim]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem coupled_leastField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} {v : Six → H} (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R)
    (h : tensor c v = diag (8 * π * R^5 / 15) (24 * π * R^7 / 175))
    (I L : Axis → ℝ) :
    leastField c v (Sum.elim ((2 / ρ : ℝ) • I) ((3 / ρ : ℝ) • L)) =
      synth v (Sum.elim ((15 / (4 * π * ρ * R^5)) • I)
        ((175 / (8 * π * ρ * R^7)) • L)) := by
  rw [leastField, h, coupled_coefficients ρ R hρ hR]

end Vortex.BlockValues
end

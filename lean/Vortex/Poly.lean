-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Fields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Poly

set_option autoImplicit false

def q (R : ℝ) (b x : X) : X :=
  (3 / 5 : ℝ) • (⟪b, x⟫_ℝ • x + (R ^ 2 - 2 * ‖x‖ ^ 2) • b)

theorem inner_cross_cross_q (R : ℝ) (a b x : X) :
    ⟪cross (cross a x) x, q R b x⟫_ℝ =
      (3 / 5 : ℝ) * (2 * ‖x‖ ^ 2 - R ^ 2) * ⟪cross a x, cross b x⟫_ℝ := by
  have hx : ⟪cross (cross a x) x, x⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dot_cross_self (cross a x).ofLp x.ofLp
  have hb (u : X) : ⟪cross u x, b⟫_ℝ = -⟪u, cross b x⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, cross]
    rw [triple_product_permutation, ← cross_anticomm b.ofLp x.ofLp,
      dotProduct_neg, dotProduct_comm]
  rw [q, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hx, hb]
  ring

private theorem integral_even_poly (R a b c : ℝ) {f : ℝ → ℝ}
    (h : ∀ r, f r = a * r ^ 4 + b * r ^ 6 + c * r ^ 8) :
    (∫ r in 0..R, f r) =
      a * (R ^ 5 / 5) + b * (R ^ 7 / 7) + c * (R ^ 9 / 9) := by
  have hi (d : ℝ) (n : ℕ) :
      IntervalIntegrable (fun r : ℝ => d * r ^ n) volume 0 R :=
    (intervalIntegral.intervalIntegrable_pow n).const_mul d
  rw [funext h, intervalIntegral.integral_add ((hi a 4).add (hi b 6)) (hi c 8),
    intervalIntegral.integral_add (hi a 4) (hi b 6)]
  norm_num [intervalIntegral.integral_const_mul, integral_pow]

theorem radial_w (R : ℝ) :
    (8 * π / 3) * (∫ r in 0..R, r ^ 4) = 8 * π * R ^ 5 / 15 := by
  rw [integral_pow]
  norm_num
  ring

theorem radial_q (R : ℝ) :
    (3 / 5 : ℝ) * (8 * π / 3) * (∫ r in 0..R, r ^ 4 * (2 * r ^ 2 - R ^ 2)) =
      24 * π * R ^ 7 / 175 := by
  rw [integral_even_poly R (-(R ^ 2)) 2 0]
  · ring
  · intro r
    ring

theorem radial_swirl (R : ℝ) :
    (8 * π / 3) * (∫ r in 0..R, r ^ 4 * (R ^ 2 - r ^ 2)) =
      16 * π * R ^ 7 / 105 := by
  rw [integral_even_poly R (R ^ 2) (-1) 0]
  · ring
  · intro r
    ring

theorem radial_swirl_sq (R : ℝ) :
    (8 * π / 3) * (∫ r in 0..R, r ^ 4 * (R ^ 2 - r ^ 2) ^ 2) =
      64 * π * R ^ 9 / 945 := by
  rw [integral_even_poly R (R ^ 4) (-(2 * R ^ 2)) 1]
  · ring
  · intro r
    ring

theorem hill_vorticity_coeff (ρ R : ℝ) :
    2 / (ρ * ((8 * π / 3) * (∫ r in 0..R, r ^ 4))) =
      15 / (4 * π * ρ * R ^ 5) := by
  rw [radial_w]
  ring

theorem swirl_vorticity_coeff (ρ R : ℝ) :
    3 / (ρ * ((3 / 5 : ℝ) * (8 * π / 3) *
      (∫ r in 0..R, r ^ 4 * (2 * r ^ 2 - R ^ 2)))) =
      175 / (8 * π * ρ * R ^ 7) := by
  rw [radial_q]
  ring

theorem swirl_curl_coeff (ρ R : ℝ) :
    (10 / 3 : ℝ) * (105 / (16 * π * ρ * R ^ 7)) =
      175 / (8 * π * ρ * R ^ 7) := by
  ring

theorem radial_enstrophy (ρ R : ℝ) (I L : X) :
    4 * ‖I‖ ^ 2 / (ρ ^ 2 * (8 * π * R ^ 5 / 15)) +
      9 * ‖L‖ ^ 2 / (ρ ^ 2 * (24 * π * R ^ 7 / 175)) =
    15 * ‖I‖ ^ 2 / (2 * π * ρ ^ 2 * R ^ 5) +
      525 * ‖L‖ ^ 2 / (8 * π * ρ ^ 2 * R ^ 7) := by
  ring

theorem swirl_energy (ρ R : ℝ) (L : X) :
    ρ / 2 * (105 / (16 * π * ρ * R ^ 7)) ^ 2 *
      ((8 * π / 3) * (∫ r in 0..R, r ^ 4 * (R ^ 2 - r ^ 2) ^ 2)) * ‖L‖ ^ 2 =
    35 * ‖L‖ ^ 2 / (24 * π * ρ * R ^ 5) := by
  rw [radial_swirl_sq]
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  field_simp [Real.pi_ne_zero, hρ, hR]
  ring

theorem swirl_energy_ratio (ρ R : ℝ) (L : X) :
    35 * ‖L‖ ^ 2 / (24 * π * ρ * R ^ 5) =
      (14 / 9 : ℝ) * (15 * ‖L‖ ^ 2 / (16 * π * ρ * R ^ 5)) := by
  ring

theorem radial_helicity (ρ R : ℝ) (I L : X) :
    2 * (15 / (4 * π * ρ * R ^ 5)) * (105 / (16 * π * ρ * R ^ 7)) *
      ((8 * π / 3) * (∫ r in 0..R, r ^ 4 * (R ^ 2 - r ^ 2))) * ⟪I, L⟫_ℝ =
    15 * ⟪I, L⟫_ℝ / (2 * π * ρ ^ 2 * R ^ 5) := by
  rw [radial_swirl]
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  field_simp [Real.pi_ne_zero, hρ, hR]
  ring

end Vortex.Poly
end

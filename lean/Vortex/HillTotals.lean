-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Hill

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.HillTotals

set_option autoImplicit false

open Metric

def swirlVorticity (R ρ : ℝ) (o L x : X) : X :=
  (175 / (8 * π * ρ * R ^ 7)) • Swirl.q R L (x - o)

variable {R ρ : ℝ} {o I L : X} {vH wH vS wS : Flow}

theorem velocity_orthogonal {H : X → X}
    (hvH : agrees (ball o R) vH (fun x => H (x - o)))
    (heven : ∀ y, H (-y) = H y)
    (hvS : ⇑vS =ᵐ[volume] (ball o R).indicator (swirlVelocity R ρ o L)) :
    ⟪vH, vS⟫_ℝ = 0 := by
  let f : X → ℝ := fun y =>
    ⟪H y, (105 / (16 * π * ρ * R ^ 7)) • Swirl.t R L y⟫_ℝ
  have hodd (y : X) : f (-y) = -f y := by
    have hn : Swirl.V L (-y) = -Swirl.V L y := map_neg (Swirl.VCLM L) y
    simp only [f, heven, Swirl.t, norm_neg, hn, smul_neg, inner_neg_right]
  rw [L2.inner_def, ← Ball.parity o R f hodd, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [hvH, hvS] with x hx hy
  by_cases h : x ∈ ball o R
  · simp only [hy, Set.indicator_of_mem h, hx h, f, swirlVelocity]
  · simp [hy, h]

theorem swirl_pointwise (R ρ : ℝ) (o L x : X) :
    ⟪(ball o R).indicator (swirlVelocity R ρ o L) x,
      (ball o R).indicator (swirlVorticity R ρ o L) x⟫_ℝ = 0 := by
  by_cases h : x ∈ ball o R
  · simp only [Set.indicator_of_mem h, swirlVelocity, swirlVorticity,
      real_inner_smul_left, real_inner_smul_right, Swirl.inner_t_q, mul_zero]
  · simp [h]

theorem swirl_inner_ae
    (hvS : ⇑vS =ᵐ[volume] (ball o R).indicator (swirlVelocity R ρ o L))
    (hwS : ⇑wS =ᵐ[volume] (ball o R).indicator (swirlVorticity R ρ o L)) :
    ∀ᵐ x ∂volume, ⟪vS x, wS x⟫_ℝ = 0 := by
  filter_upwards [hvS, hwS] with x hx hy
  rw [hx, hy, swirl_pointwise]

theorem swirl_inner
    (hvS : ⇑vS =ᵐ[volume] (ball o R).indicator (swirlVelocity R ρ o L))
    (hwS : ⇑wS =ᵐ[volume] (ball o R).indicator (swirlVorticity R ρ o L)) :
    ⟪vS, wS⟫_ℝ = 0 := by
  rw [L2.inner_def]
  exact integral_eq_zero_of_ae (swirl_inner_ae hvS hwS)

theorem mixed_integral (o I L : X) (hR : 0 < R) :
    (∫ x in ball o R, ⟪cross I (x - o), Swirl.t R L (x - o)⟫_ℝ) =
      16 * π * R ^ 7 / 105 * ⟪I, L⟫_ℝ := by
  have h := Ball.radial o I L hR (fun r => R ^ 2 - r ^ 2) (by fun_prop)
  have ht (y : X) :
      ⟪cross I y, Swirl.t R L y⟫_ℝ =
        ⟪cross I y, cross L y⟫_ℝ * (R ^ 2 - ‖y‖ ^ 2) := by
    change ⟪cross I y, (R ^ 2 - ‖y‖ ^ 2) • cross L y⟫_ℝ = _
    rw [real_inner_smul_right, mul_comm]
  simp_rw [ht]
  rw [h, ← Poly.radial_swirl R]
  ring

theorem mixed_inner (hR : 0 < R)
    (hwH : ⇑wH =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I.ofLp))
    (hvS : ⇑vS =ᵐ[volume] (ball o R).indicator (swirlVelocity R ρ o L)) :
    ⟪wH, vS⟫_ℝ = 15 * ⟪I, L⟫_ℝ / (4 * π * ρ ^ 2 * R ^ 5) := by
  have h := Poly.radial_helicity ρ R I L
  rw [Poly.radial_swirl] at h
  rw [Ball.cutoff_pair measurableSet_ball hwH hvS]
  simp only [hillVorticity, WithLp.toLp_ofLp, swirlVelocity,
    real_inner_smul_left, real_inner_smul_right]
  rw [integral_const_mul, integral_const_mul, mixed_integral o I L hR]
  linear_combination h / 2

theorem swirl_energy (hR : 0 < R)
    (hvS : ⇑vS =ᵐ[volume] (ball o R).indicator (swirlVelocity R ρ o L)) :
    kinetic ρ vS = 35 * ‖L‖ ^ 2 / (24 * π * ρ * R ^ 5) := by
  have h := Ball.radial o L L hR (fun r => (R ^ 2 - r ^ 2) ^ 2) (by fun_prop)
  have ht (y : X) :
      ⟪Swirl.t R L y, Swirl.t R L y⟫_ℝ =
        ⟪cross L y, cross L y⟫_ℝ * (R ^ 2 - ‖y‖ ^ 2) ^ 2 := by
    change ⟪(R ^ 2 - ‖y‖ ^ 2) • cross L y,
      (R ^ 2 - ‖y‖ ^ 2) • cross L y⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [kinetic, ← real_inner_self_eq_norm_sq, Ball.cutoff_pair measurableSet_ball hvS hvS]
  simp only [swirlVelocity, real_inner_smul_left, real_inner_smul_right, ht]
  rw [integral_const_mul, integral_const_mul, h, real_inner_self_eq_norm_sq,
    ← Poly.swirl_energy ρ R L]
  ring

theorem totals (hR : 0 < R) {H : X → X}
    (hvH : agrees (ball o R) vH (fun x => H (x - o)))
    (heven : ∀ y, H (-y) = H y)
    (hwH : ⇑wH =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I.ofLp))
    (hvS : ⇑vS =ᵐ[volume] (ball o R).indicator (swirlVelocity R ρ o L))
    (hwS : ⇑wS =ᵐ[volume] (ball o R).indicator (swirlVorticity R ρ o L))
    (hE : kinetic ρ vH = 5 * ‖I‖ ^ 2 / (14 * π * ρ * R ^ 3))
    (hH : helicity vH wH = 0)
    (hibp : ⟪vH, wS⟫_ℝ = ⟪wH, vS⟫_ℝ) :
    kinetic ρ (vH + vS) =
      5 * ‖I‖ ^ 2 / (14 * π * ρ * R ^ 3) +
      35 * ‖L‖ ^ 2 / (24 * π * ρ * R ^ 5) ∧
    helicity (vH + vS) (wH + wS) =
      15 * ⟪I, L⟫_ℝ / (2 * π * ρ ^ 2 * R ^ 5) := by
  constructor
  · calc
      kinetic ρ (vH + vS) = kinetic ρ vH + kinetic ρ vS := by
        simp only [kinetic, norm_add_sq_real, velocity_orthogonal hvH heven hvS,
          mul_zero, add_zero, mul_add]
      _ = _ := by rw [hE, swirl_energy hR hvS]
  · change ⟪vH, wH⟫_ℝ = 0 at hH
    rw [helicity, inner_add_left, inner_add_right, inner_add_right, hH, hibp,
      real_inner_comm wH vS, swirl_inner hvS hwS, mixed_inner hR hwH hvS]
    ring

end Vortex.HillTotals
end

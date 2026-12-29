-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Imports
public import Vortex.External.Reflection

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped RealInnerProductSpace Topology

namespace Vortex

private lemma integral_comp_rpow_Ioi_aux {q : ℝ} (hq : 0 < q) (g : ℝ → ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), g u) =
      ∫ x in Set.Ioi (0 : ℝ), (q * x ^ (q - 1)) * g (x ^ q) := by
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have h_img : (fun x : ℝ => x ^ q) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Real.rpow_pos_of_pos hx q
    · intro hy
      refine ⟨y ^ q⁻¹, Real.rpow_pos_of_pos hy q⁻¹, ?_⟩
      rw [← Real.rpow_mul (le_of_lt hy), inv_mul_cancel₀ hq_ne, Real.rpow_one]
  have h_inj : Set.InjOn (fun x : ℝ => x ^ q) (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have h1 : (x ^ q) ^ q⁻¹ = (y ^ q) ^ q⁻¹ := congrArg (fun z : ℝ => z ^ q⁻¹) hxy
    rw [← Real.rpow_mul (le_of_lt hx'), ← Real.rpow_mul (le_of_lt hy'),
        mul_inv_cancel₀ hq_ne, Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have h_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x ^ q) (q * x ^ (q - 1)) (Set.Ioi (0 : ℝ)) x := by
    intro x hx
    have hx' : 0 < x := hx
    have hd : HasDerivAt (fun x : ℝ => x ^ q) (q * x ^ (q - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx'))
    exact hd.hasDerivWithinAt
  have h_sub : (∫ u in (fun x : ℝ => x ^ q) '' Set.Ioi (0 : ℝ), g u) =
      ∫ x in Set.Ioi (0 : ℝ), |q * x ^ (q - 1)| • g (x ^ q) :=
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h_deriv h_inj g
  rw [h_img] at h_sub
  rw [h_sub]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  dsimp only
  have hx' : 0 < x := hx
  have hpos : 0 < q * x ^ (q - 1) := mul_pos hq (Real.rpow_pos_of_pos hx' (q - 1))
  rw [smul_eq_mul, abs_of_pos hpos]

private lemma wake_integral_unit {p : ℝ} (hp : 5 / 2 < p) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (1 + x ^ (2 * p))) =
      π / (2 * p * sin (5 * π / (2 * p))) := by
  have h2p : 0 < 2 * p := by linarith
  have h2p_ne : 2 * p ≠ 0 := ne_of_gt h2p
  have h0 : 0 < 5 / (2 * p) := div_pos (by norm_num) h2p
  have h1 : 5 / (2 * p) < 1 := (div_lt_one h2p).mpr (by linarith)
  have href : (∫ u in Set.Ioi (0 : ℝ), u ^ (5 / (2 * p) - 1) / (1 + u)) =
      π / sin (π * (5 / (2 * p))) :=
    Vortex.integral_rpow_div_one_add (s := 5 / (2 * p)) ⟨h0, h1⟩
  have hsub :
      (∫ u in Set.Ioi (0 : ℝ), u ^ (5 / (2 * p) - 1) / (1 + u)) =
        ∫ x in Set.Ioi (0 : ℝ),
          (2 * p * x ^ (2 * p - 1)) *
            ((x ^ (2 * p)) ^ (5 / (2 * p) - 1) / (1 + x ^ (2 * p))) :=
    integral_comp_rpow_Ioi_aux h2p (fun u : ℝ => u ^ (5 / (2 * p) - 1) / (1 + u))
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ),
          (2 * p * x ^ (2 * p - 1)) *
            ((x ^ (2 * p)) ^ (5 / (2 * p) - 1) / (1 + x ^ (2 * p)))) =
        ∫ x in Set.Ioi (0 : ℝ), 2 * p * (x ^ 4 / (1 + x ^ (2 * p))) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    have hx' : 0 < x := hx
    have hpow : x ^ (2 * p - 1) * (x ^ (2 * p)) ^ (5 / (2 * p) - 1) = x ^ 4 := by
      rw [← Real.rpow_mul (le_of_lt hx'), ← Real.rpow_add hx']
      have hexp : (2 * p - 1) + 2 * p * (5 / (2 * p) - 1) = ((4 : ℕ) : ℝ) := by
        have hcancel : 2 * p * (5 / (2 * p)) = 5 := mul_div_cancel₀ 5 h2p_ne
        have hmul : 2 * p * (5 / (2 * p) - 1) = 5 - 2 * p := by
          rw [mul_sub, hcancel, mul_one]
        push_cast
        linarith
      rw [hexp, Real.rpow_natCast]
    calc
      (2 * p * x ^ (2 * p - 1)) *
          ((x ^ (2 * p)) ^ (5 / (2 * p) - 1) / (1 + x ^ (2 * p)))
        = 2 * p * ((x ^ (2 * p - 1) * (x ^ (2 * p)) ^ (5 / (2 * p) - 1)) /
            (1 + x ^ (2 * p))) := by ring
      _ = 2 * p * (x ^ 4 / (1 + x ^ (2 * p))) := by rw [hpow]
  have harg : π * (5 / (2 * p)) = 5 * π / (2 * p) := by ring
  have heq : 2 * p * (∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (1 + x ^ (2 * p))) =
      π / sin (5 * π / (2 * p)) := by
    rw [← integral_const_mul, ← hcongr, ← hsub, href, harg]
  calc
    (∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (1 + x ^ (2 * p)))
      = (2 * p)⁻¹ * (2 * p * ∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (1 + x ^ (2 * p))) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2p_ne, one_mul]
    _ = (2 * p)⁻¹ * (π / sin (5 * π / (2 * p))) := by rw [heq]
    _ = π / (2 * p * sin (5 * π / (2 * p))) := by
          simp only [div_eq_mul_inv, _root_.mul_inv_rev]
          ring

private lemma wake_integral_scale {p R : ℝ} (hr : 0 < R) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 4 / (1 + (r / R) ^ (2 * p))) =
      R ^ 5 * ∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (1 + x ^ (2 * p)) := by
  have hr_ne : R ≠ 0 := ne_of_gt hr
  have hscale :
      (∫ x in Set.Ioi (0 : ℝ), (R * x) ^ 4 / (1 + (R * x / R) ^ (2 * p))) =
        R⁻¹ • ∫ r in Set.Ioi (R * 0), r ^ 4 / (1 + (r / R) ^ (2 * p)) :=
    integral_comp_mul_left_Ioi (fun r : ℝ => r ^ 4 / (1 + (r / R) ^ (2 * p))) (0 : ℝ) hr
  rw [mul_zero, smul_eq_mul] at hscale
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ), (R * x) ^ 4 / (1 + (R * x / R) ^ (2 * p))) =
        ∫ x in Set.Ioi (0 : ℝ), R ^ 4 * (x ^ 4 / (1 + x ^ (2 * p))) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x _
    dsimp only
    have hRx : R * x / R = x := (div_eq_iff hr_ne).mpr (by ring)
    rw [hRx]
    ring
  rw [hcongr, integral_const_mul] at hscale
  calc
    (∫ r in Set.Ioi (0 : ℝ), r ^ 4 / (1 + (r / R) ^ (2 * p)))
      = R * (R⁻¹ * ∫ r in Set.Ioi (0 : ℝ), r ^ 4 / (1 + (r / R) ^ (2 * p))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
    _ = R * (R ^ 4 * ∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (1 + x ^ (2 * p))) := by
          rw [← hscale]
    _ = R ^ 5 * ∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (1 + x ^ (2 * p)) := by ring

theorem wake_integral {p R : ℝ} (hp : 5/2 < p) (hr : 0 < R) :
    (∫ r in Set.Ioi (0:ℝ), r^4 / (1 + (r/R)^(2*p))) =
      π * R^5 / (2*p * sin (5*π/(2*p))) := by
  rw [wake_integral_scale hr, wake_integral_unit hp]
  ring

end Vortex
end

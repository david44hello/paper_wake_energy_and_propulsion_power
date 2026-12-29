-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Cutoff

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Bumps

set_option autoImplicit false

theorem exhaustion :
    ∃ (η : ℕ → X → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (η n) ∧ HasCompactSupport (η n) ∧
        (∀ x, |η n x| ≤ 1) ∧ (∀ x, ‖fderiv ℝ (η n) x‖ ≤ C)) ∧
      ∀ x, ∀ᶠ n in atTop, η n =ᶠ[𝓝 x] fun _ => 1 := by
  let χ : ContDiffBump (0 : X) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  refine ⟨fun n x => χ (a n • x), C, (norm_nonneg _).trans (hC 0), ?_, ?_⟩
  · intro n
    have hd : 0 < (n : ℝ) + 1 := by positivity
    have ha : 0 < a n := div_pos zero_lt_one hd
    have ha1 : a n ≤ 1 :=
      (div_le_one₀ hd).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
    refine ⟨hχ.comp (contDiff_const_smul (a n)),
      χ.hasCompactSupport.comp_smul ha.ne', ?_, ?_⟩
    · intro x
      rw [abs_of_nonneg (χ.nonneg' (a n • x))]
      exact χ.le_one
    · intro x
      rw [fderiv_comp_smul (f := χ) (a n), norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans (hC (a n • x))
  · intro x
    have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hx : Tendsto (fun n => a n • x) atTop (𝓝 (0 : X)) := by
      simpa only [zero_smul] using ha.smul_const x
    filter_upwards [hx.eventually_mem (Metric.ball_mem_nhds (0 : X) χ.rIn_pos)] with n hn
    exact (χ.eventuallyEq_one_of_mem_ball hn).comp_tendsto
      ((continuous_const_smul (a n)).tendsto x)

end Vortex.Bumps
end

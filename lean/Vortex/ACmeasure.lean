-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Truncated
public import Vortex.Dissipation

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

set_option autoImplicit false

namespace Vortex.ACmeasure

variable {u w : Flow}

def polar (w : Flow) (hw : Integrable (fun x => ‖w x‖) volume) :
    MeasureCurl.Polar where
  mass := volume.withDensity (fun x => ENNReal.ofReal ‖w x‖)
  localFinite := by
    let := isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral
    infer_instance
  dir x := ‖w x‖⁻¹ • w x
  measurable := by
    have h := (Lp.stronglyMeasurable w).measurable
    exact h.norm.inv.smul h
  unit := by
    apply (ae_withDensity_iff (Lp.stronglyMeasurable w).measurable.norm.ennreal_ofReal).2
    refine ae_of_all _ fun x hx => ?_
    have hn : ‖w x‖ ≠ 0 := by
      intro h
      exact hx (by rw [h, ENNReal.ofReal_zero])
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]

theorem polar_mass (hw : Integrable (fun x => ‖w x‖) volume) :
    (polar w hw).mass = volume.withDensity (fun x => ENNReal.ofReal ‖w x‖) :=
  rfl

theorem polar_dir (hw : Integrable (fun x => ‖w x‖) volume) (x : X) :
    (polar w hw).dir x = ‖w x‖⁻¹ • w x :=
  rfl

theorem finite_mass (hw : Integrable (fun x => ‖w x‖) volume) :
    IsFiniteMeasure (polar w hw).mass :=
  isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral

theorem smul_dir (hw : Integrable (fun x => ‖w x‖) volume) (x : X) :
    ‖w x‖ • (polar w hw).dir x = w x := by
  rw [polar_dir]
  by_cases hx : w x = 0
  · simp [hx]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

theorem pairing_polar (hw : Integrable (fun x => ‖w x‖) volume) (f : X → X) :
    MeasureCurl.pairing (polar w hw) f = ∫ x, ⟪w x, f x⟫_ℝ := by
  rw [MeasureCurl.pairing, polar_mass,
    integral_withDensity_eq_integral_toReal_smul
      (Lp.stronglyMeasurable w).measurable.norm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul,
    ← real_inner_smul_right, smul_dir, real_inner_comm]

theorem isCurl (hu : HasVorticity u w) (hw : Integrable (fun x => ‖w x‖) volume) :
    MeasureCurl.IsCurl (polar w hw) u := by
  intro f hf hc
  rw [hu.2 f hf hc, pairing_polar]

theorem finiteVariation (hw : Integrable (fun x => ‖w x‖) volume) (o : X) :
    Truncated.finiteVariation (polar w hw) o := by
  let := finite_mass hw
  unfold Truncated.finiteVariation
  refine (integrable_const (μ := (polar w hw).mass) (1 : ℝ)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg (x - o))))

theorem exists_polar (hu : HasVorticity u w) (hw : Integrable (fun x => ‖w x‖) volume) :
    ∃ m : MeasureCurl.Polar, MeasureCurl.IsCurl m u ∧
      ∀ o : X, Truncated.finiteVariation m o :=
  ⟨polar w hw, isCurl hu hw, finiteVariation hw⟩

end Vortex.ACmeasure
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Exhaustion
public import Vortex.Bumps

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace MeasureCurl

variable {o : X} {R : ℝ} {u v : Flow} {m : Polar} {f : X → X}

theorem truncate_pairing (hi : Integrable (fun x => ‖f x‖) m.mass) (hf : Continuous f)
    {η : ℕ → X → ℝ} (he : ∀ n, Continuous (η n)) (hb : ∀ n x, |η n x| ≤ 1)
    (ht : ∀ x, ∀ᶠ n in atTop, η n =ᶠ[𝓝 x] fun _ => 1) :
    Tendsto (fun n => pairing m (fun x => η n x • f x)) atTop (𝓝 (pairing m f)) := by
  apply tendsto_integral_of_dominated_convergence _ _ hi
  · intro n
    filter_upwards [m.unit] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hx, mul_one, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n x)
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [ht x] with n hn
    rw [hn.eq_of_nhds, one_smul]
  · exact fun n => ((he n).smul hf).aestronglyMeasurable.inner
      m.measurable.aestronglyMeasurable

/-- Passage to the limit for continuous potentials smooth on the two
sides of a sphere. Only compact smooth tests are used against the curl. -/
theorem full_pairing (hd : CompactDensity) (hr : 0 < R) (hf : SplitSmooth o R f)
    (hf₂ : MemLp f 2 volume) (hv : ⇑v =ᵐ[volume] curl f) :
    v ∈ sol ∧ ∀ (m : Polar) (u : Flow), IsCurl m u → Integrable (fun x => ‖f x‖) m.mass →
      ⟪u,v⟫_ℝ = pairing m f := by
  obtain ⟨η,C,_,he,ht⟩ := Bumps.exhaustion
  obtain ⟨w,ha,hw⟩ := exhaust hd hr hf hf₂ hv he ht
  constructor
  · apply (Submodule.mem_orthogonal gradients v).mpr
    intro g hg
    exact tendsto_nhds_unique_of_eventuallyEq (hw g) tendsto_const_nhds
      (Eventually.of_forall fun n => Submodule.inner_right_of_mem_orthogonal hg
        (approx_sol (ha n)))
  · intro m u hu hi
    have hlim := truncate_pairing (m := m) hi hf.continuous
      (fun n => (he n).1.continuous) (fun n => (he n).2.2.1) ht
    exact tendsto_nhds_unique_of_eventuallyEq (hw u) hlim
      (Eventually.of_forall fun n => test_pair hu (ha n))

end MeasureCurl

end Vortex
end

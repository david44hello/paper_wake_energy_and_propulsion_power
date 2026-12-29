-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Solenoidal
public import Vortex.SphereTest

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open scoped ContDiff
namespace MeasureCurl

variable {o : X} {R : ℝ} {u v : Flow} {m : Polar} {f : X → X}

theorem test_pair (hu : IsCurl m u) (ha : Approximable f v) :
    ⟪u,v⟫_ℝ = pairing m f := by
  obtain ⟨g,w,s,C,hs,hg,hg',hw⟩ := ha
  let := m.localFinite
  have hB : Integrable (s.indicator (fun _ => C)) m.mass :=
    (integrable_indicator_iff hs.measurableSet).mpr (integrableOn_const hs.measure_lt_top.ne)
  have hlim : Tendsto (fun n => pairing m (g n)) atTop (𝓝 (pairing m f)) := by
    apply tendsto_integral_of_dominated_convergence _ _ hB
    · intro n
      filter_upwards [m.unit] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hx, mul_one]; exact (hg n).2.2.2 x)
    · exact ae_of_all _ fun x => (hg' x).inner tendsto_const_nhds
    · intro n
      exact (hg n).1.continuous.aestronglyMeasurable.inner m.measurable.aestronglyMeasurable
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.inner hw) hlim
  refine Eventually.of_forall fun n => ?_
  change ⟪u,w n⟫_ℝ = pairing m (g n)
  rw [← hu _ (hg n).1 (hg n).2.1, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hg n).2.2.1] with x hx
  rw [hx]

theorem split_mul (h : SplitSmooth o R f) {η : X → ℝ} (hη : ContDiff ℝ ∞ η) :
    SplitSmooth o R (fun x => η x • f x) := by
  obtain ⟨hc,⟨g,hg,eg⟩,⟨k,hk,ek⟩⟩ := h
  have he : ContDiff ℝ 1 η := hη.of_le (by simp)
  exact ⟨he.continuous.smul hc, ⟨_, he.smul hg, fun x hx => congrArg (η x • ·) (eg hx)⟩,
    ⟨_, he.contDiffOn.smul hk, fun x hx => congrArg (η x • ·) (ek hx)⟩⟩

theorem split_diff (hr : 0 < R) (h : SplitSmooth o R f) {x : X} (hx : ‖x-o‖ ≠ R) :
    DifferentiableAt ℝ f x := by
  rcases lt_or_gt_of_ne hx with hl | hl
  · obtain ⟨g,hg,he⟩ := h.inner
    have hi : x ∈ Metric.ball o R := by simpa [Metric.mem_ball,dist_eq_norm]
    exact (hg.differentiable one_ne_zero x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hi)
        (fun _ hy => he (Metric.ball_subset_closedBall hy)))
  · obtain ⟨g,hg,he⟩ := h.outer
    have hi : x ∈ (Metric.closedBall o R)ᶜ := by
      simpa [Metric.mem_closedBall,dist_eq_norm]
    have hxo : x ∈ ({o} : Set X)ᶜ := by
      intro hz
      have heq : x = o := hz
      subst x
      simp only [sub_self, norm_zero] at hl
      exact (not_lt_of_ge hr.le) hl
    exact ((hg.differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hxo)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hi)
        (fun _ hy => he (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall hy)))

end MeasureCurl

end Vortex
end

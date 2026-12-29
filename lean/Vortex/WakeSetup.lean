-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.CurlTests
public import Vortex.WeightedCS
public import Vortex.Optimizer
public import Vortex.RadiusIntegral
public import Vortex.WakeLimit

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Wake

variable {p ρ R : ℝ} {o : X} {w : Flow}

theorem weight_pos (p : ℝ) (hR : 0 < R) (o x : X) : 0 < weight p R o x := by
  unfold weight
  positivity

theorem norm_integrable (w : Flow) : Integrable (fun x => ‖w x‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)

theorem weight_expand (p : ℝ) (hR : 0 < R) (o : X) (w : Flow) :
    (fun x => weight p R o x * ‖w x‖ ^ 2) =
      (fun x => ‖w x‖^2) + fun x => momentDensity p o w x / R^(2*p) := by
  funext x
  simp only [weight, momentDensity, Pi.add_apply, Real.div_rpow (norm_nonneg _) hR.le]
  ring

theorem weight_integrable (hm : Integrable (momentDensity p o w)) (hR : 0 < R) :
    Integrable (fun x => weight p R o x * ‖w x‖^2) := by
  rw [weight_expand p hR]
  exact (norm_integrable w).add (hm.div_const _)

theorem weight_integral (hm : Integrable (momentDensity p o w)) (hR : 0 < R) :
    (∫ x, weight p R o x * ‖w x‖^2) = enstrophy w + moment p o w / R^(2*p) := by
  rw [weight_expand p hR, integral_add' (norm_integrable w) (hm.div_const _),
    integral_div, enstrophy, sq_integral]
  rfl

theorem moment_positive (hm : Integrable (momentDensity p o w)) (hw : w ≠ 0) :
    0 < moment p o w := by
  have hn (x : X) : 0 ≤ momentDensity p o w x := by unfold momentDensity; positivity
  refine (integral_nonneg hn).lt_of_ne' fun he => hw ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hm).mp he
  apply Lp.ext
  filter_upwards [hz, Measure.ae_ne volume o, Lp.coeFn_zero X 2 (volume : Measure X)]
    with x h hx h0
  have he' : ‖x-o‖^(2*p) * ‖w x‖^2 = 0 := h
  have hn' := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hx) (2*p)
  rw [h0]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he').resolve_left hn'.ne'))

theorem reflection_pos (hp : 5/2 < p) :
    0 < sin (5 * π / (2*p)) := by
  apply sin_pos_of_pos_of_lt_pi
  · exact div_pos (by positivity) (by linarith)
  · rw [div_lt_iff₀ (by linarith : 0 < 2*p)]
    nlinarith [Real.pi_pos]

theorem weight_radial_pos (hp : 5/2 < p) (hR : 0 < R) :
    0 < ∫ r in Set.Ioi (0:ℝ), r^4 / (1 + (r/R)^(2*p)) := by
  rw [wake_integral hp hR]
  have hs := reflection_pos hp
  have h : 0 < p := by linarith
  positivity

theorem weight_radial_mem (hp : 5/2 < p) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => r^4 * (1 + (r/R)^(2*p))⁻¹) (Set.Ioi 0) := by
  simp_rw [← div_eq_mul_inv]
  exact Integrable.of_integral_ne_zero (weight_radial_pos hp hR).ne'

theorem cross_pair (b x y : X) : ⟪b,cross x y⟫_ℝ = ⟪cross b x,y⟫_ℝ := by
  simp [cross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, cross_apply]
  ring

theorem cross_bound (a b : X) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hh : ‖cross a b‖^2 = ‖a‖^2 * ‖b‖^2 - ⟪a,b⟫_ℝ^2 := by
    simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, cross, cross_dot_cross]
    rw [dotProduct_comm b.ofLp a.ofLp, sq]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖a‖*‖b‖), hh, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem cross_mem (ha : Integrable (fun x => ‖x-o‖ * ‖w x‖)) :
    Integrable (fun x => cross (x-o) (w x)) := by
  apply ha.mono'
  · have hc : Continuous (fun z : X × X => cross z.1 z.2) := by
      simp only [← CurlTests.crossB_apply]
      fun_prop
    exact hc.comp_aestronglyMeasurable
      ((continuous_id.sub continuous_const).aestronglyMeasurable.prodMk
        (Lp.aestronglyMeasurable w))
  · exact ae_of_all _ fun _ => cross_bound _ _

theorem impulse_pairing (ha : Integrable (fun x => ‖x-o‖ * ‖w x‖))
    (ρ : ℝ) (e : X) :
    ⟪e, globalImpulse ρ o w⟫_ℝ = ρ/2 * ∫ x, ⟪cross e (x-o),w x⟫_ℝ := by
  rw [globalImpulse, real_inner_smul_right, ← integral_inner (cross_mem ha)]
  simp_rw [cross_pair]

end Wake

end Vortex
end

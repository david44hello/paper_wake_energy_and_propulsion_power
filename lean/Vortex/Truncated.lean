-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Sheet
public import Vortex.SheetDecay

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open MeasureCurl SphereTest SheetDecay Metric
namespace Truncated

variable {o : X} {R ρ : ℝ} {m : Polar} {u : Flow}

def field (hR : 0 < R) (o b : X) : Flow :=
  (translated_mem (sheet_memLp hR b) o).toLp _

theorem representative (hR : 0 < R) (o b : X) :
    ⇑(field hR o b) =ᵐ[volume] fun x => sheet R b (x-o) := MemLp.coeFn_toLp _

def meanImpulse (ρ R : ℝ) (o : X) (u : Flow) : X :=
  (3*ρ/2) • ∫ x in ball o R, u x

theorem kernel_integrable (hR : 0 < R) (hm : finiteVariation m o) :
    Integrable (fun x => weight R (x-o) • cross (x-o) (m.dir x)) m.mass := by
  obtain ⟨C,_,hc⟩ := weight_decay hR
  have hcros : Continuous (fun p : X × X => cross p.1 p.2) := by
    simp only [← CurlTests.crossB_apply]
    fun_prop
  apply (Integrable.const_mul (show Integrable _ _ from hm) C).mono'
  · have h := (continuous_weight hR).comp (continuous_id.sub (continuous_const (y := o)))
    exact (h.measurable.smul (hcros.measurable.comp
      ((continuous_id.sub continuous_const).measurable.prodMk m.measurable))).aestronglyMeasurable
  · filter_upwards [m.unit] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hR _)]
    refine le_trans (mul_le_mul_of_nonneg_left (Wake.cross_bound _ _) (weight_nonneg hR _)) ?_
    rw [hx,mul_one]
    exact hc _

theorem sheet_duality (hd : CompactDensity) (hR : 0 < R) (o b : X) :
    field hR o b ∈ sol ∧
    ∀ (m : Polar) (u : Flow), IsCurl m u → finiteVariation m o →
      ⟪u,field hR o b⟫_ℝ = pairing m (fun x => A R b (x-o)) := by
  have h := full_pairing hd hR (split_A hR b o) (translated_mem (A_memLp hR b) o)
    ((representative hR o b).trans (curl_rep hR b o))
  refine ⟨h.1,fun m u hu hm => h.2 m u hu ?_⟩
  obtain ⟨C,_,hc⟩ := A_decay hR b
  have he := (split_A hR b o).continuous.norm
  exact (Integrable.const_mul (show Integrable _ _ from hm) C).mono'
    he.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [norm_norm]
      exact hc (x-o))

theorem measure_duality (hd : CompactDensity) (hR : 0 < R) (hm : finiteVariation m o)
    (hu : IsCurl m u) (ρ : ℝ) (b : X) :
    ⟪b,eff ρ R o m⟫_ℝ = ρ * ⟪u,field hR o b⟫_ℝ := by
  rw [eff, real_inner_smul_right, ← integral_inner (kernel_integrable hR hm),
    (sheet_duality hd hR o b).2 m u hu hm, pairing]
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [real_inner_smul_right, Wake.cross_pair, A, real_inner_smul_left]
    ring

theorem volume_duality (hd : ScalarDensity) (hR : 0 < R) (o : X)
    (hu : u ∈ sol) (ρ : ℝ) (b : X) :
    ⟪b,meanImpulse ρ R o u⟫_ℝ = ρ * ⟪u,field hR o b⟫_ℝ := by
  rw [meanImpulse, real_inner_smul_right,
    volume_pair hd hR b o (patched_memLp hR b) hu (representative hR o b)]
  ring

theorem effective_eq (hd : CompactDensity) (hs : ScalarDensity) (hR : 0 < R)
    (hm : finiteVariation m o) (hu : IsCurl m u) (hsol : u ∈ sol) (ρ : ℝ) :
    eff ρ R o m = meanImpulse ρ R o u := by
  apply ext_inner_left ℝ
  intro b
  rw [measure_duality hd hR hm hu, volume_duality hs hR o hsol]

theorem field_integral (hR : 0 < R) (o b : X) :
    (∫ x in ball o R, field hR o b x) = (4*π*R^3/3) • b := by
  have h : ⇑(field hR o b) =ᵐ[volume.restrict (ball o R)] fun _ => b := by
    filter_upwards [ae_restrict_of_ae (representative hR o b),
      ae_restrict_mem measurableSet_ball] with x hx hxo
    rw [hx, sheet, ite_eq_left (by simpa only [mem_ball,dist_eq_norm] using hxo)]
  rw [integral_congr_ae h, setIntegral_const]
  have hv : volume.real (ball o R) = 4*π*R^3/3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hv]

theorem norm_sq (hd : CompactDensity) (hs : ScalarDensity) (hR : 0 < R) (o b : X) :
    ‖field hR o b‖^2 = 2*π*R^3 * ‖b‖^2 := by
  rw [← real_inner_self_eq_norm_sq,
    volume_pair hs hR b o (patched_memLp hR b) (sheet_duality hd hR o b).1
      (representative hR o b),
    field_integral, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

end Truncated

end Vortex
end

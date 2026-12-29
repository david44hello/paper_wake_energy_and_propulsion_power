-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.MeasureCurl
public import Vortex.Dissipation

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.CurlIBP

set_option autoImplicit false

open CurlTests

private theorem scalar_parts {u v : X → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) (b : X) :
    Integrable (fun x => u x * fderiv ℝ v x b) volume ∧
    (∫ x, u x * fderiv ℝ v x b) = -(∫ x, v x * fderiv ℝ u x b) := by
  have du : Continuous (fun x => fderiv ℝ u x b) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have dv : Continuous (fun x => fderiv ℝ v x b) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have h : Integrable (fun x => u x * fderiv ℝ v x b) volume :=
    (hu.continuous.mul dv).integrable_of_hasCompactSupport hc.mul_right
  have e : (∫ x, v x * fderiv ℝ u x b) = ∫ x, fderiv ℝ u x b * v x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  rw [e]
  refine ⟨h, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := u) (g := v) (v := b) ?_ h ?_
    (fun x _ => hu.differentiable (by simp) x)
    (fun x _ => hv.differentiable (by simp) x)⟩
  · exact (du.mul hv.continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ b).mul_right
  · exact (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hc.mul_right

private def coordIntegral (f g : X → X) (i j k : Axis) : ℝ :=
  ∫ x, f x i * fderiv ℝ g x (unitVec j) k

private theorem coordinate_parts {f g : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (i j k : Axis) :
    Integrable (fun x => f x i * fderiv ℝ g x (unitVec j) k) volume ∧
    coordIntegral f g i j k = -coordIntegral g f k j i := by
  let P (l : Axis) : X →L[ℝ] ℝ := EuclideanSpace.proj l
  have d (p : X → X) (hp : ContDiff ℝ ∞ p) (l : Axis) (x : X) :
      fderiv ℝ (P l ∘ p) x (unitVec j) = fderiv ℝ p x (unitVec j) l := by
    have hd := (P l).hasFDerivAt.comp x (hp.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : X →L[ℝ] ℝ => L (unitVec j)) hd.fderiv
  have h := scalar_parts ((P i).contDiff.comp hf) (hc.comp_left (map_zero (P i)))
    ((P k).contDiff.comp hg) (unitVec j)
  simp only [d f hf i, d g hg k] at h
  exact h

private theorem curl_expansion {f g : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) :
    (∫ x, ⟪f x, curl g x⟫_ℝ) =
      (coordIntegral f g 0 1 2 - coordIntegral f g 2 1 0) +
      (coordIntegral f g 1 2 0 - coordIntegral f g 0 2 1) +
      (coordIntegral f g 2 0 1 - coordIntegral f g 1 0 2) := by
  let P (i j k : Axis) (x : X) :=
    f x i * fderiv ℝ g x (unitVec j) k -
    f x k * fderiv ℝ g x (unitVec j) i
  have hP (i j k : Axis) :
      Integrable (P i j k) volume ∧
      (∫ x, P i j k x) = coordIntegral f g i j k - coordIntegral f g k j i := by
    have h₁ := (coordinate_parts hf hc hg i j k).1
    have h₂ := (coordinate_parts hf hc hg k j i).1
    exact ⟨h₁.sub h₂, integral_sub h₁ h₂⟩
  calc
    _ = ∫ x, (P 0 1 2 + P 1 2 0 + P 2 0 1) x := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp +decide [P, curl, PiLp.inner_apply, Fin.sum_univ_three,
        cross0, cross1, cross2, unit_coord]
      ring
    _ = _ := by
      obtain ⟨h₀, e₀⟩ := hP 0 1 2
      obtain ⟨h₁, e₁⟩ := hP 1 2 0
      obtain ⟨h₂, e₂⟩ := hP 2 0 1
      rw [integral_add' (h₀.add h₁) h₂, integral_add' h₀ h₁, e₀, e₁, e₂]

theorem smooth (f g : X → X) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x, ⟪f x, curl g x⟫_ℝ) = ∫ x, ⟪curl f x, g x⟫_ℝ := by
  calc
    _ = ∫ x, ⟪g x, curl f x⟫_ℝ := by
      rw [curl_expansion hf hfc hg, curl_expansion hg hgc hf]
      have h (i j k : Axis) := (coordinate_parts hf hfc hg i j k).2
      simp only [h]
      ring
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => real_inner_comm _ _

theorem weak {f : X → X} {u v : Flow} (hf : ⇑u =ᵐ[volume] f)
    (ha : MeasureCurl.Approximable f v) (hs : u ∈ sol) : HasVorticity u v := by
  refine ⟨hs, ?_⟩
  intro g hg hgc
  obtain ⟨a, w, s, C, hK, h, hlim, hw⟩ := ha
  have hgm : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hcm : MemLp (curl g) 2 volume := curl_mem hg hgc
  have hb : MemLp (s.indicator (fun _ => C)) 2 volume :=
    memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet C
      (Or.inr hK.measure_lt_top.ne)
  have hB : Integrable (fun x => s.indicator (fun _ => C) x * ‖curl g x‖) volume :=
    hb.integrable_mul hcm.norm
  have hL : Tendsto (fun n => ∫ x, ⟪a n x, curl g x⟫_ℝ) atTop
      (𝓝 (∫ x, ⟪u x, curl g x⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ hB ?_ ?_
    · intro n
      exact (h n).1.continuous.aestronglyMeasurable.inner hcm.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((h n).2.2.2 x) (norm_nonneg _))
    · filter_upwards [hf] with x hx
      rw [hx]
      exact (hlim x).inner tendsto_const_nhds
  let G : Flow := hgm.toLp g
  have hG : ⇑G =ᵐ[volume] g := MemLp.coeFn_toLp _
  have pair (z : Flow) : (∫ x, ⟪z x, g x⟫_ℝ) = ⟪z, G⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    rw [hx]
  rw [pair v]
  apply tendsto_nhds_unique_of_eventuallyEq hL (hw.inner tendsto_const_nhds)
  refine Eventually.of_forall fun n => ?_
  change (∫ x, ⟪a n x, curl g x⟫_ℝ) = ⟪w n, G⟫_ℝ
  rw [smooth (a n) g (h n).1 (h n).2.1 hg hgc, ← pair (w n)]
  apply integral_congr_ae
  filter_upwards [(h n).2.2.1] with x hx
  rw [hx]

end Vortex.CurlIBP
end

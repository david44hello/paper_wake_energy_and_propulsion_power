-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Cutoff

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Solenoidal

set_option autoImplicit false

open CurlTests

private theorem scalar_parts {u v : X → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) (b : X) :
    Integrable (fun x => u x * fderiv ℝ v x b) volume ∧
    (∫ x, u x * fderiv ℝ v x b) = -(∫ x, fderiv ℝ u x b * v x) := by
  have du : Continuous (fun x => fderiv ℝ u x b) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have dv : Continuous (fun x => fderiv ℝ v x b) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have h : Integrable (fun x => u x * fderiv ℝ v x b) volume :=
    (hu.continuous.mul dv).integrable_of_hasCompactSupport hc.mul_right
  refine ⟨h, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := u) (g := v) (v := b) ?_ h ?_
    (fun x _ => hu.differentiable (by simp) x)
    (fun x _ => hv.differentiable (by simp) x)⟩
  · exact (du.mul hv.continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ b).mul_right
  · exact (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hc.mul_right

private theorem transfer {f : X → X} {φ : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a b : X) (k : Axis) :
    Integrable (fun x => fderiv ℝ φ x a * fderiv ℝ f x b k) volume ∧
    (∫ x, fderiv ℝ φ x a * fderiv ℝ f x b k) =
      -(∫ x, fderiv ℝ (fderiv ℝ φ) x b a * f x k) := by
  let A := ContinuousLinearMap.apply ℝ ℝ a
  let P : X →L[ℝ] ℝ := EuclideanSpace.proj k
  let u : X → ℝ := A ∘ fderiv ℝ φ
  let v : X → ℝ := P ∘ f
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.mp hφ).2
  have hu : ContDiff ℝ ∞ u := A.contDiff.comp hd
  have hv : ContDiff ℝ ∞ v := P.contDiff.comp hf
  have huc : HasCompactSupport u := hc.fderiv_apply ℝ a
  have du (x : X) : fderiv ℝ u x b = fderiv ℝ (fderiv ℝ φ) x b a := by
    have h := A.hasFDerivAt.comp x (hd.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : X →L[ℝ] ℝ => L b) h.fderiv
  have dv (x : X) : fderiv ℝ v x b = fderiv ℝ f x b k := by
    have h := P.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : X →L[ℝ] ℝ => L b) h.fderiv
  have h := scalar_parts hu huc hv b
  simp only [du, dv] at h
  exact h

private theorem grad_curl_integral {f : X → X} {φ : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, ⟪grad φ x, curl f x⟫_ℝ) = 0 := by
  have hs (x : X) : IsSymmSndFDerivAt ℝ φ x := by
    apply hφ.contDiffAt.isSymmSndFDerivAt
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  let P (i j k : Axis) (x : X) :=
    fderiv ℝ φ x (unitVec i) * fderiv ℝ f x (unitVec j) k -
    fderiv ℝ φ x (unitVec j) * fderiv ℝ f x (unitVec i) k
  have hP (i j k : Axis) :
      Integrable (P i j k) volume ∧ (∫ x, P i j k x) = 0 := by
    obtain ⟨h₁, e₁⟩ := transfer hf hφ hc (unitVec i) (unitVec j) k
    obtain ⟨h₂, e₂⟩ := transfer hf hφ hc (unitVec j) (unitVec i) k
    refine ⟨h₁.sub h₂, (integral_sub h₁ h₂).trans ?_⟩
    rw [sub_eq_zero, e₁, e₂]
    apply congrArg (fun r : ℝ => -r)
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      congrArg (fun r : ℝ => r * f x k) (hs x (unitVec j) (unitVec i))
  calc
    _ = ∫ x, (P 0 1 2 + P 1 2 0 + P 2 0 1) x := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp +decide [P, grad, curl, PiLp.inner_apply,
        Fin.sum_univ_three, cross0, cross1, cross2, unit_coord]
      ring
    _ = 0 := by
      obtain ⟨h₀, e₀⟩ := hP 0 1 2
      obtain ⟨h₁, e₁⟩ := hP 1 2 0
      obtain ⟨h₂, e₂⟩ := hP 2 0 1
      rw [integral_add' (h₀.add h₁) h₂, integral_add' h₀ h₁,
        e₀, e₁, e₂, add_zero, add_zero]

theorem div_curl : DivCurl := by
  intro f hf _ g hg
  have h : gradients ≤ (Submodule.span ℝ {g})ᗮ := by
    unfold gradients
    apply Submodule.span_le.mpr
    rintro v ⟨φ, hφ, hc, hv⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [L2.inner_def]
    calc
      _ = ∫ x, ⟪grad φ x, curl f x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [hv, hg] with x hvx hgx
        rw [hvx, hgx]
      _ = 0 := grad_curl_integral hf hφ hc
  exact (Submodule.mem_orthogonal gradients g).mpr fun v hv =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h hv)

end Vortex.Solenoidal
end

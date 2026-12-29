-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.CurlIBP
public import Vortex.Swirl

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Strain

set_option autoImplicit false

open CurlTests

private theorem transfer {u v : X → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) (a b : X) :
    (∫ x, fderiv ℝ u x a * fderiv ℝ v x b) =
      -(∫ x, fderiv ℝ (fderiv ℝ u) x b a * v x) := by
  let A := ContinuousLinearMap.apply ℝ ℝ a
  let p : X → ℝ := A ∘ fderiv ℝ u
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.mp hu).2
  have hp : ContDiff ℝ ∞ p := A.contDiff.comp hd
  have hpc : HasCompactSupport p := hc.fderiv_apply ℝ a
  have e (x : X) : fderiv ℝ p x b = fderiv ℝ (fderiv ℝ u) x b a := by
    have h := A.hasFDerivAt.comp x (hd.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : X →L[ℝ] ℝ => L b) h.fderiv
  have dp : Continuous (fun x => fderiv ℝ p x b) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have dv : Continuous (fun x => fderiv ℝ v x b) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have h : (∫ x, p x * fderiv ℝ v x b) = -(∫ x, fderiv ℝ p x b * v x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := p) (g := v) (v := b)
      ((dp.mul hv.continuous).integrable_of_hasCompactSupport
        (hpc.fderiv_apply ℝ b).mul_right)
      ((hp.continuous.mul dv).integrable_of_hasCompactSupport hpc.mul_right)
      ((hp.continuous.mul hv.continuous).integrable_of_hasCompactSupport hpc.mul_right)
      (fun x _ => hp.differentiable (by simp) x)
      (fun x _ => hv.differentiable (by simp) x)
  simp only [e] at h
  exact h

/-- Two integrations by parts and symmetry of the second derivative. -/
theorem integral_mixed {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Axis) :
    (∫ x, derivEntry f i j x * derivEntry f j i x) =
      ∫ x, derivEntry f j j x * derivEntry f i i x := by
  let P (k : Axis) : X →L[ℝ] ℝ := EuclideanSpace.proj k
  have hp (k : Axis) : ContDiff ℝ ∞ (P k ∘ f) := (P k).contDiff.comp hf
  have hj : HasCompactSupport (P j ∘ f) := hc.comp_left (map_zero (P j))
  have e (k l : Axis) (x : X) :
      fderiv ℝ (P l ∘ f) x (unitVec k) = derivEntry f k l x := by
    have h := (P l).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : X →L[ℝ] ℝ => L (unitVec k)) h.fderiv
  have hs (x : X) : IsSymmSndFDerivAt ℝ (P j ∘ f) x := by
    apply (hp j).contDiffAt.isSymmSndFDerivAt
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have parts (a b : Axis) := transfer (hp j) hj (hp i) (unitVec a) (unitVec b)
  simp only [e] at parts
  rw [parts i j, parts j i]
  apply congrArg (fun r : ℝ => -r)
  apply integral_congr_ae
  exact Eventually.of_forall fun x =>
    congrArg (fun r : ℝ => r * (P i ∘ f) x) (hs x (unitVec j) (unitVec i))

private theorem scalar_sq {g : X → ℝ} (hg : MemLp g 2 volume) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, g x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, Real.inner_apply, pow_two]

/-- The correction to the squared strain entry has integral zero. -/
private def density (f : X → X) (i j : Axis) (x : X) : ℝ :=
  ((1 / 2 : ℝ) * (derivEntry f i j x + derivEntry f j i x)) ^ 2 -
    (derivEntry f i j x * derivEntry f j i x -
      derivEntry f j j x * derivEntry f i i x)

private theorem density_integral {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Axis) :
    Integrable (density f i j) volume ∧
    (∫ x, density f i j x) = ‖symPart (gradientL2 hf hc) i j‖ ^ 2 := by
  have hm := derivEntry_mem hf hc
  have hs := ((hm i j).add (hm j i)).const_smul (1 / 2 : ℝ)
  have h₁ : Integrable (fun x => derivEntry f i j x * derivEntry f j i x) volume :=
    (hm i j).integrable_mul (hm j i)
  have h₂ : Integrable (fun x => derivEntry f j j x * derivEntry f i i x) volume :=
    (hm j j).integrable_mul (hm i i)
  refine ⟨hs.integrable_sq.sub (h₁.sub h₂),
    (integral_sub hs.integrable_sq (h₁.sub h₂)).trans ?_⟩
  rw [integral_sub' h₁ h₂, integral_mixed hf hc i j, sub_self, sub_zero]
  exact (scalar_sq hs).symm

private theorem density_sum (f : X → X) (x : X) :
    2 * (∑ i, ∑ j, density f i j x) =
      ‖curl f x‖ ^ 2 + 2 * (Swirl.div f x) ^ 2 := by
  have hd : Swirl.div f x = ∑ i, derivEntry f i i x := rfl
  have hw : ‖curl f x‖ ^ 2 =
      (derivEntry f 1 2 x - derivEntry f 2 1 x) ^ 2 +
      (derivEntry f 2 0 x - derivEntry f 0 2 x) ^ 2 +
      (derivEntry f 0 1 x - derivEntry f 1 0 x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp +decide [derivEntry, curl, Fin.sum_univ_three,
      cross0, cross1, cross2, unit_coord]
    ring
  rw [hd, hw]
  simp only [density, Fin.sum_univ_three]
  ring

/-- Twice the squared L² norm of the symmetric gradient equals the
squared L² norm of curl for smooth compact divergence-free fields. -/
theorem smooth {f : X → X} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hd : ∀ x, Swirl.div f x = 0) :
    2 * (∑ i, ∑ j, ‖symPart (gradientL2 hf hc) i j‖ ^ 2) =
      ‖curlL2 hf hc‖ ^ 2 := by
  have h (i j : Axis) := density_integral hf hc i j
  have row (i : Axis) : Integrable (fun x => ∑ j, density f i j x) volume :=
    integrable_finsetSum Finset.univ (f := density f i) (fun j _ => (h i j).1)
  have hsum : (∫ x, ∑ i, ∑ j, density f i j x) =
      ∑ i, ∑ j, ‖symPart (gradientL2 hf hc) i j‖ ^ 2 := by
    rw [integral_finsetSum Finset.univ (f := fun i x => ∑ j, density f i j x)
      (fun i _ => row i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ (f := density f i) (fun j _ => (h i j).1)]
    exact Finset.sum_congr rfl fun j _ => (h i j).2
  have hw : ⇑(curlL2 hf hc) =ᵐ[volume] curl f := (curl_mem hf hc).coeFn_toLp
  rw [← hsum, ← integral_const_mul, sq_integral]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx, density_sum, hd x]
  ring

/-- The strain identity passes to the homogeneous H¹ closure. -/
theorem norm_identity {w : Flow} {G : DerivTensor} (h : Approximable w G) :
    2 * (∑ i, ∑ j, ‖symPart G i j‖ ^ 2) = ‖w‖ ^ 2 := by
  obtain ⟨f, hf, hc, hd, hG, hw⟩ := h
  have hs : Tendsto
      (fun n => ∑ i, ∑ j, ‖symPart (gradientL2 (hf n) (hc n)) i j‖ ^ 2)
      atTop (𝓝 (∑ i, ∑ j, ‖symPart G i j‖ ^ 2)) := by
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    exact (((hG i j).add (hG j i)).const_smul (1 / 2 : ℝ)).norm.pow 2
  exact tendsto_nhds_unique_of_eventuallyEq (hs.const_mul 2) (hw.norm.pow 2)
    (Eventually.of_forall fun n => smooth (hf n) (hc n) (hd n))

/-- Viscous strain dissipation equals viscosity times enstrophy. -/
theorem strainCost_eq_dissipation (μ : ℝ) {w : Flow} {G : DerivTensor}
    (h : Approximable w G) : strainCost μ G = dissipation μ w := by
  rw [strainCost, dissipation, enstrophy, mul_comm (2 : ℝ) μ, mul_assoc,
    norm_identity h]

end Vortex.Strain
end

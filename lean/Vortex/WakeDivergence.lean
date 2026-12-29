-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.WakeSetup
public import Vortex.Solenoidal

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.WakeDivergence

set_option autoImplicit false

open CurlTests

variable {p R : ℝ}

private def amplitude (p R c t : ℝ) : ℝ :=
  c / (1 + t ^ p / R ^ (2*p))

private theorem profileAt_eq (hR : 0 < R) (p c : ℝ) (o b : X) :
    Wake.profileAt p R c o b =
      fun x : X => amplitude p R c ⟪x-o,x-o⟫_ℝ • cross b (x-o) := by
  funext x
  unfold Wake.profileAt Wake.weight amplitude
  rw [Real.div_rpow (norm_nonneg _) hR.le, Real.rpow_mul (norm_nonneg _) 2 p,
    Real.rpow_two, real_inner_self_eq_norm_sq]

private theorem amplitude_contDiffAt (hp : 5/2 < p) (hR : 0 < R)
    (c : ℝ) (z : X) : ContDiffAt ℝ 1 (amplitude p R c) ⟪z,z⟫_ℝ := by
  have hpow : ContDiff ℝ 1 (fun t : ℝ => t ^ p) := by
    have h : ((1 : ℕ) : ℝ) ≤ p := by
      rw [Nat.cast_one]
      linarith
    simpa only [Nat.cast_one] using Real.contDiff_rpow_const_of_le (n := 1) h
  have hd : ContDiff ℝ 1 (fun t : ℝ => 1 + t ^ p / R ^ (2*p)) :=
    contDiff_const.add (hpow.div_const _)
  have hn : 1 + ⟪z,z⟫_ℝ ^ p / R ^ (2*p) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  exact (contDiffAt_const (c := c)).div hd.contDiffAt hn

theorem contDiff_profileAt (hp : 5/2 < p) (hR : 0 < R) (c : ℝ) (o b : X) :
    ContDiff ℝ 1 (Wake.profileAt p R c o b) := by
  rw [profileAt_eq hR]
  have hs : ContDiff ℝ 1 (fun y : X => y - o) :=
    contDiff_id.sub (contDiff_const (c := o))
  have ha : ContDiff ℝ 1 (fun y : X => amplitude p R c ⟪y-o,y-o⟫_ℝ) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      by
        have hh := (amplitude_contDiffAt hp hR c (y-o)).comp y
          ((hs.inner ℝ hs).contDiffAt (x := y))
        exact hh
  have hb : ContDiff ℝ 1 (fun y : X => cross b (y-o)) := by
    simp only [← crossB_apply]
    exact (crossB b).contDiff.comp hs
  exact ha.smul hb

theorem div_radial_cross (a : ℝ → ℝ) (o b x : X)
    (ha : DifferentiableAt ℝ a ⟪x-o,x-o⟫_ℝ) :
    div (fun y : X => a ⟪y-o,y-o⟫_ℝ • cross b (y-o)) x = 0 := by
  have hs := shift_deriv o x
  have da := ha.hasDerivAt.comp_hasFDerivAt
    (f := fun y : X => ⟪y-o,y-o⟫_ℝ) x (hs.inner ℝ hs)
  have h := da.smul (linear_deriv b o x)
  have df (v : X) :
      fderiv ℝ (fun y : X => a ⟪y-o,y-o⟫_ℝ • cross b (y-o)) x v =
        a ⟪x-o,x-o⟫_ℝ • cross b v +
          (deriv a ⟪x-o,x-o⟫_ℝ * (⟪x-o,v⟫_ℝ + ⟪v,x-o⟫_ℝ)) • cross b (x-o) := by
    exact congrArg (fun L : X →L[ℝ] X => L v) h.fderiv
  have hu (z : X) (i : Axis) :
      ⟪z,unitVec i⟫_ℝ + ⟪unitVec i,z⟫_ℝ = 2 * z i := by
    simp [unitVec, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      two_mul]
  simp only [div, df, hu]
  simp +decide [Fin.sum_univ_three, cross0, cross1, cross2, unit_coord, smul_eq_mul]
  ring

theorem div_profileAt (hp : 5/2 < p) (hR : 0 < R) (c : ℝ) (o b x : X) :
    div (Wake.profileAt p R c o b) x = 0 := by
  rw [profileAt_eq hR]
  exact div_radial_cross _ o b x
    ((amplitude_contDiffAt hp hR c (x-o)).differentiableAt (by simp))

private theorem scalar_parts {u φ : X → ℝ} (hu : ContDiff ℝ 1 u)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (b : X) :
    Integrable (fun x => u x * fderiv ℝ φ x b) volume ∧
    Integrable (fun x => fderiv ℝ u x b * φ x) volume ∧
    (∫ x, u x * fderiv ℝ φ x b) = -(∫ x, fderiv ℝ u x b * φ x) := by
  have du : Continuous (fun x => fderiv ℝ u x b) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have dφ : Continuous (fun x => fderiv ℝ φ x b) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₁ : Integrable (fun x => u x * fderiv ℝ φ x b) volume :=
    (hu.continuous.mul dφ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ b).mul_left
  have h₂ : Integrable (fun x => fderiv ℝ u x b * φ x) volume :=
    (du.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  exact ⟨h₁, h₂, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := u) (g := φ) (v := b) h₂ h₁
    ((hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hu.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)⟩

theorem integral_inner_grad {f : X → X} {φ : X → ℝ}
    (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, ⟪grad φ x,f x⟫_ℝ) = -(∫ x, div f x * φ x) := by
  let A (i : Axis) (x : X) := f x i * fderiv ℝ φ x (unitVec i)
  let B (i : Axis) (x : X) := fderiv ℝ f x (unitVec i) i * φ x
  have parts (i : Axis) :
      Integrable (A i) volume ∧ Integrable (B i) volume ∧
      (∫ x, A i x) = -(∫ x, B i x) := by
    let P : X →L[ℝ] ℝ := EuclideanSpace.proj i
    let u : X → ℝ := P ∘ f
    have hu : ContDiff ℝ 1 u := P.contDiff.comp hf
    have du (x : X) : fderiv ℝ u x (unitVec i) = fderiv ℝ f x (unitVec i) i := by
      have h := P.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
      exact congrArg (fun L : X →L[ℝ] ℝ => L (unitVec i)) h.fderiv
    have h := scalar_parts hu hφ hc (unitVec i)
    simp only [du] at h
    exact h
  calc
    _ = ∫ x, ∑ i : Axis, A i x := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        grad, A]
    _ = ∑ i : Axis, ∫ x, A i x :=
      integral_finsetSum Finset.univ (f := A) (fun i _ => (parts i).1)
    _ = ∑ i : Axis, -(∫ x, B i x) :=
      Finset.sum_congr rfl fun i _ => (parts i).2.2
    _ = -(∫ x, ∑ i : Axis, B i x) := by
      rw [Finset.sum_neg_distrib,
        integral_finsetSum Finset.univ (f := B) (fun i _ => (parts i).2.1)]
    _ = _ := by simp only [div, Finset.sum_mul, B]

theorem mem_sol_of_div_eq_zero {f : X → X} {v : Flow}
    (hf : ContDiff ℝ 1 f) (hd : ∀ x, div f x = 0)
    (hv : (v : X → X) =ᵐ[volume] f) : v ∈ sol := by
  have h : gradients ≤ (Submodule.span ℝ {v})ᗮ := by
    unfold gradients
    apply Submodule.span_le.mpr
    rintro g ⟨φ, hφ, hc, hg⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [L2.inner_def]
    have hφ₁ : ContDiff ℝ 1 φ :=
      hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    calc
      _ = ∫ x, ⟪grad φ x,f x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [hg, hv] with x hgx hvx
        rw [hgx, hvx]
      _ = 0 := by
        rw [integral_inner_grad hf hφ₁ hc]
        simp [hd]
  exact (Submodule.mem_orthogonal gradients v).mpr fun g hg =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h hg)

theorem profileAt_mem_sol (hp : 5/2 < p) (hR : 0 < R)
    {c : ℝ} {o b : X} {v : Flow}
    (hv : (v : X → X) =ᵐ[volume] Wake.profileAt p R c o b) : v ∈ sol :=
  mem_sol_of_div_eq_zero (contDiff_profileAt hp hR c o b)
    (div_profileAt hp hR c o b) hv

end Vortex.WakeDivergence
end

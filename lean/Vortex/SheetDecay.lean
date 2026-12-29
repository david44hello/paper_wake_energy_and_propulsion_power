-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.SphereTest
public import Vortex.WakeSetup
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.SheetDecay

set_option autoImplicit false

open SphereTest

variable {R : ℝ}

theorem weight_nonneg (hR : 0 < R) (x : X) : 0 ≤ weight R x := by
  unfold weight
  split <;> positivity

private theorem weight_bound (hR : 0 < R) (x : X) :
    weight R x * (1 + ‖x‖) ≤ (1 + R) ^ 3 * ((1 + ‖x‖)⁻¹) ^ 2 := by
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc,
    show (1 + ‖x‖) * (1 + ‖x‖) ^ 2 = (1 + ‖x‖) ^ 3 by ring, weight]
  by_cases hx : ‖x‖ ≤ R
  · rw [ite_eq_left hx, one_mul]
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hx) 3
  · have hn := lt_of_not_ge hx
    rw [ite_eq_right hx, ← div_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [div_mul_eq_mul_div, div_le_iff₀ (hR.trans hn), mul_add, add_mul,
      mul_one, one_mul]
    exact add_le_add hn.le le_rfl

theorem weight_decay (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X,
      weight R x * ‖x‖ ≤ C * ((1 + ‖x‖)⁻¹) ^ 2 := by
  refine ⟨(1 + R) ^ 3, by positivity, fun x => le_trans ?_ (weight_bound hR x)⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (weight_nonneg hR x)

private theorem half_weight_decay {E : Type*} [NormedAddCommGroup E]
    (hR : 0 < R) (b : X) {f : X → E}
    (hf : ∀ x, ‖f x‖ ≤ ‖weight R x / 2‖ * (‖b‖ * ‖x‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖f x‖ ≤ C * ((1 + ‖x‖)⁻¹) ^ 2 := by
  obtain ⟨C, hC, h⟩ := weight_decay hR
  refine ⟨‖b‖ / 2 * C, by positivity, fun x => ?_⟩
  calc
    ‖f x‖ ≤ ‖weight R x / 2‖ * (‖b‖ * ‖x‖) := hf x
    _ = ‖b‖ / 2 * (weight R x * ‖x‖) := by
      rw [Real.norm_of_nonneg (div_nonneg (weight_nonneg hR x) zero_le_two)]
      ring
    _ ≤ ‖b‖ / 2 * (C * ((1 + ‖x‖)⁻¹) ^ 2) :=
      mul_le_mul_of_nonneg_left (h x) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem A_decay (hR : 0 < R) (b : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X,
      ‖A R b x‖ ≤ C * ((1 + ‖x‖)⁻¹) ^ 2 := by
  refine half_weight_decay hR b (f := A R b) fun x => ?_
  rw [A, norm_smul]
  exact mul_le_mul_of_nonneg_left (Wake.cross_bound b x) (norm_nonneg _)

theorem patched_decay (hR : 0 < R) (b : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X,
      ‖patched R b x‖ ≤ C * ((1 + ‖x‖)⁻¹) ^ 2 := by
  refine half_weight_decay hR b (f := patched R b) fun x => ?_
  rw [patched, norm_mul, norm_neg]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) b x) (norm_nonneg _)

private theorem exterior_deriv (R : ℝ) {x : X} (hx : 0 < ‖x‖) :
    HasFDerivAt (fun y : X => R ^ 3 / (2 * ‖y‖ ^ 3))
      ((-3 * R ^ 3 / (2 * ‖x‖ ^ 5)) • innerSL ℝ x) x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hx.ne')
  have hs (y : X) : √(‖y‖ ^ 2) = ‖y‖ := Real.sqrt_sq (norm_nonneg y)
  simp only [hs] at hn
  have hg := (hasDerivAt_const ‖x‖ (R ^ 3)).fun_div
    ((hasDerivAt_pow 3 ‖x‖).const_mul 2)
    (show 2 * ‖x‖ ^ 3 ≠ 0 by positivity)
  refine (hg.comp_hasFDerivAt x hn).congr_fderiv ?_
  ext v
  norm_num [two_smul, smul_eq_mul]
  field_simp [hx.ne']
  ring

theorem grad_phi (R : ℝ) (b : X) {x : X} (hx : 0 < ‖x‖) :
    grad (phi R b) x =
      (-(R ^ 3 / (2 * ‖x‖ ^ 3))) • b +
        (⟪b,x⟫_ℝ * (3 * R ^ 3 / (2 * ‖x‖ ^ 5))) • x := by
  have hd := (exterior_deriv R hx).neg
  rw [neg_mul, neg_div, neg_smul, neg_neg] at hd
  have hp : HasFDerivAt (phi R b)
      ((-(R ^ 3 / (2 * ‖x‖ ^ 3))) • innerSL ℝ b +
        ⟪b,x⟫_ℝ • ((3 * R ^ 3 / (2 * ‖x‖ ^ 5)) • innerSL ℝ x)) x :=
    hd.mul (innerSL ℝ b).hasFDerivAt
  rw [smul_smul] at hp
  refine PiLp.ext fun (i : Axis) => ?_
  have hu (v : X) : ⟪v,unitVec i⟫_ℝ = v i := by
    simp [unitVec, EuclideanSpace.inner_single_right]
  change fderiv ℝ (phi R b) x (unitVec i) =
    -(R ^ 3 / (2 * ‖x‖ ^ 3)) * b i +
      (⟪b,x⟫_ℝ * (3 * R ^ 3 / (2 * ‖x‖ ^ 5))) * x i
  rw [hp.fderiv, ← hu b, ← hu x]
  rfl

theorem sheet_measurable (hR : 0 < R) (b : X) : Measurable (sheet R b) := by
  have he : sheet R b = fun x : X =>
      if ‖x‖ < R then b else
        (-(R ^ 3 / (2 * ‖x‖ ^ 3))) • b +
          (⟪b,x⟫_ℝ * (3 * R ^ 3 / (2 * ‖x‖ ^ 5))) • x := by
    funext x
    unfold sheet
    split_ifs with hx
    · rfl
    · exact grad_phi R b (hR.trans_le (le_of_not_gt hx))
  rw [he]
  refine Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
    measurable_const ?_
  fun_prop

theorem sheet_bound (hR : 0 < R) (b x : X) :
    ‖sheet R b x‖ ≤ 2 * ‖b‖ * weight R x := by
  by_cases hi : ‖x‖ < R
  · rw [sheet, ite_eq_left hi, weight, ite_eq_left hi.le, mul_one, two_mul]
    exact le_add_of_nonneg_right (norm_nonneg b)
  have hx : R ≤ ‖x‖ := le_of_not_gt hi
  have hn := hR.trans_le hx
  have hw : weight R x = R ^ 3 / ‖x‖ ^ 3 := by
    unfold weight
    split
    · rename_i h
      rw [le_antisymm h hx, div_self (pow_ne_zero 3 hR.ne')]
    · rfl
  have h₁ : 0 ≤ R ^ 3 / (2 * ‖x‖ ^ 3) := by positivity
  have h₂ : 0 ≤ 3 * R ^ 3 / (2 * ‖x‖ ^ 5) := by positivity
  rw [sheet, ite_eq_right hi, grad_phi R b hn, hw]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg h₁,
    norm_mul, Real.norm_of_nonneg h₂]
  calc
    _ ≤ R ^ 3 / (2 * ‖x‖ ^ 3) * ‖b‖ +
        (‖b‖ * ‖x‖ * (3 * R ^ 3 / (2 * ‖x‖ ^ 5))) * ‖x‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℝ) b x) h₂)
        (norm_nonneg x))
    _ = _ := by
      field_simp [hn.ne']
      ring

theorem sheet_decay (hR : 0 < R) (b : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X,
      ‖sheet R b x‖ ≤ C * ((1 + ‖x‖)⁻¹) ^ 2 := by
  refine ⟨2 * ‖b‖ * (1 + R) ^ 3, by positivity, fun x => ?_⟩
  rw [mul_assoc (2 * ‖b‖)]
  refine (sheet_bound hR b x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (weight_bound hR x)
  exact le_mul_of_one_le_right (weight_nonneg hR x)
    (le_add_of_nonneg_right (norm_nonneg x))

private theorem memLp_of_decay {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : AEStronglyMeasurable f volume)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X,
      ‖f x‖ ≤ C * ((1 + ‖x‖)⁻¹) ^ 2) :
    MemLp f 2 volume := by
  obtain ⟨C, _, hC⟩ := h
  have hm : Measurable (fun x : X => ((1 + ‖x‖)⁻¹) ^ 2) := by fun_prop
  have hd : MemLp (fun x : X => ((1 + ‖x‖)⁻¹) ^ 2) 2 volume := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    have hi := integrable_one_add_norm (E := X) (μ := volume) (r := 4)
      (by norm_num [X, Axis])
    refine hi.congr (ae_of_all _ fun x => ?_)
    change (1 + ‖x‖) ^ (-(4 : ℝ)) = (((1 + ‖x‖)⁻¹) ^ 2) ^ 2
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, ← pow_mul,
      show (2 : ℕ) * 2 = 4 by rfl, inv_pow]
  exact (hd.const_mul C).mono' hf (ae_of_all _ hC)

theorem A_memLp (hR : 0 < R) (b : X) : MemLp (A R b) 2 volume :=
  memLp_of_decay (continuous_A hR b).aestronglyMeasurable (A_decay hR b)

theorem sheet_memLp (hR : 0 < R) (b : X) : MemLp (sheet R b) 2 volume :=
  memLp_of_decay (sheet_measurable hR b).aestronglyMeasurable (sheet_decay hR b)

theorem patched_memLp (hR : 0 < R) (b : X) : MemLp (patched R b) 2 volume :=
  memLp_of_decay (continuous_patched hR b).aestronglyMeasurable (patched_decay hR b)

end Vortex.SheetDecay
end

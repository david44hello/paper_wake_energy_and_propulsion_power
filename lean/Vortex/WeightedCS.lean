-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Fields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.WeightedCS

set_option autoImplicit false

private theorem weighted_young (a b k : ℝ) (hk : 0 < k) :
    a * b ≤ (a ^ 2 / k + k * b ^ 2) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← sub_le_iff_le_add, le_div_iff₀ hk]
  calc
    _ = a ^ 2 - (a - k * b) ^ 2 := by ring
    _ ≤ a ^ 2 := sub_le_self _ (sq_nonneg _)

private theorem excess_eq (u v : X) (k c : ℝ) (hk : 0 < k) :
    k * ‖v - (c / k) • u‖ ^ 2 =
      k * ‖v‖ ^ 2 - 2 * c * ⟪u,v⟫_ℝ + c ^ 2 * (‖u‖ ^ 2 / k) := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u v,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hk.ne']

private theorem quadratic_bound (A B P : ℝ) (hA : 0 < A) (R : ℝ → Prop)
    (h : ∀ c : ℝ, 0 ≤ B - 2 * c * P + c ^ 2 * A ∧
      (B - 2 * c * P + c ^ 2 * A = 0 ↔ R c)) :
    P ^ 2 ≤ A * B ∧ (P ^ 2 = A * B ↔ ∃ c : ℝ, R c) := by
  have hsq (c : ℝ) :
      A * (B - 2 * c * P + c ^ 2 * A) =
        A * B - P ^ 2 + (A * c - P) ^ 2 := by ring
  have hmin := hsq (P / A)
  rw [mul_div_cancel₀ P hA.ne', sub_self, zero_pow two_ne_zero, add_zero] at hmin
  have hle : P ^ 2 ≤ A * B := by
    rw [← sub_nonneg, ← hmin]
    exact mul_nonneg hA.le (h (P / A)).1
  refine ⟨hle, ?_⟩
  constructor
  · intro he
    refine ⟨P / A, (h (P / A)).2.mp ?_⟩
    rw [← he, sub_self] at hmin
    exact (mul_eq_zero.mp hmin).resolve_left hA.ne'
  · rintro ⟨c, hc⟩
    have hz := hsq c
    rw [(h c).2.mpr hc, mul_zero] at hz
    apply le_antisymm hle
    rw [← sub_nonpos]
    exact (le_add_of_nonneg_right (sq_nonneg (A * c - P))).trans hz.ge

theorem weighted_cs (f w : X → X) (K : X → ℝ)
    (hK : ∀ x, 0 < K x) (_hm : Measurable K)
    (hf : AEStronglyMeasurable f volume)
    (hw : AEStronglyMeasurable w volume)
    (hi : Integrable (fun x => ‖f x‖ ^ 2 / K x))
    (hj : Integrable (fun x => K x * ‖w x‖ ^ 2))
    (hpos : 0 < ∫ x, ‖f x‖ ^ 2 / K x) :
    Integrable (fun x => ‖f x‖ * ‖w x‖) ∧
    Integrable (fun x => ⟪f x,w x⟫_ℝ) ∧
    (∫ x, ⟪f x,w x⟫_ℝ) ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 / K x) * (∫ x, K x * ‖w x‖ ^ 2) ∧
    ((∫ x, ⟪f x,w x⟫_ℝ) ^ 2 =
      (∫ x, ‖f x‖ ^ 2 / K x) * (∫ x, K x * ‖w x‖ ^ 2) ↔
      ∃ c : ℝ, ∀ᵐ x ∂volume, w x = (c / K x) • f x) := by
  have hn : Integrable (fun x => ‖f x‖ * ‖w x‖) := by
    refine ((hi.add hj).div_const 2).mono' (hf.norm.mul hw.norm) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact weighted_young ‖f x‖ ‖w x‖ (K x) (hK x)
  have hp : Integrable (fun x => ⟪f x,w x⟫_ℝ) := by
    refine hn.mono' (hf.inner hw) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm (f x) (w x)
  refine ⟨hn, hp, quadratic_bound _ _ _ hpos
    (fun c => ∀ᵐ x ∂volume, w x = (c / K x) • f x) ?_⟩
  intro c
  let e : X → ℝ := fun x => K x * ‖w x - (c / K x) • f x‖ ^ 2
  have he : e = fun x =>
      K x * ‖w x‖ ^ 2 - 2 * c * ⟪f x,w x⟫_ℝ + c ^ 2 * (‖f x‖ ^ 2 / K x) :=
    funext fun x => excess_eq (f x) (w x) (K x) c (hK x)
  have hsub := hj.sub' (hp.const_mul (2 * c))
  have hsq := hi.const_mul (c ^ 2)
  have hei : Integrable e := by
    rw [he]
    exact hsub.add hsq
  have hen : 0 ≤ᵐ[volume] e :=
    Eventually.of_forall fun x => mul_nonneg (hK x).le (sq_nonneg _)
  have hez : (∫ x, e x) = 0 ↔ ∀ᵐ x ∂volume, w x = (c / K x) • f x := by
    rw [integral_eq_zero_iff_of_nonneg_ae hen hei, Filter.EventuallyEq]
    apply eventually_congr
    filter_upwards with x
    change K x * ‖w x - (c / K x) • f x‖ ^ 2 = 0 ↔ _
    simp only [mul_eq_zero, (hK x).ne', false_or, sq_eq_zero_iff,
      norm_eq_zero, sub_eq_zero]
  have h := And.intro (integral_nonneg_of_ae hen) hez
  rw [he, integral_add hsub hsq, integral_sub hj (hp.const_mul (2 * c)),
    integral_const_mul (2 * c), integral_const_mul (c ^ 2)] at h
  exact h

end Vortex.WeightedCS
end

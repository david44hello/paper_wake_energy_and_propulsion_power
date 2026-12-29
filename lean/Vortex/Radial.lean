-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import Vortex.Imports

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Vortex.Radial

open Real MeasureTheory
open scoped InnerProductSpace

/-- Standard three-dimensional Euclidean space `ℝ³` with the `L²` inner product and volume. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- Cross-product linear field `x ↦ u × x` on `E = EuclideanSpace ℝ (Fin 3)`. -/
def V (u x : E) : E := WithLp.toLp 2 (crossProduct u.ofLp x.ofLp)

@[simp]
theorem V_ofLp (u x : E) : (V u x).ofLp = crossProduct u.ofLp x.ofLp := rfl

theorem V_apply_zero (u x : E) : V u x 0 = u 1 * x 2 - u 2 * x 1 := rfl

theorem V_apply_one (u x : E) : V u x 1 = u 2 * x 0 - u 0 * x 2 := rfl

theorem V_apply_two (u x : E) : V u x 2 = u 0 * x 1 - u 1 * x 0 := rfl

theorem inner_eq_sum_three (u v : E) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

theorem norm_sq_eq_sum_three (x : E) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Lagrange (Binet-Cauchy) identity for `V u x = u × x` and `V v x = v × x` on `E`. -/
theorem inner_V_V (u v x : E) :
    ⟪V u x, V v x⟫_ℝ = ⟪u, v⟫_ℝ * ‖x‖ ^ 2 - ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ := by
  rw [inner_eq_sum_three (V u x) (V v x), inner_eq_sum_three u v,
    inner_eq_sum_three u x, inner_eq_sum_three v x, norm_sq_eq_sum_three x,
    V_apply_zero, V_apply_one, V_apply_two, V_apply_zero, V_apply_one, V_apply_two]
  ring

theorem norm_V_sq (u x : E) :
    ‖V u x‖ ^ 2 = ‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪u, x⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (V u x), inner_V_V, real_inner_self_eq_norm_sq u]
  ring

theorem norm_V_le (u x : E) : ‖V u x‖ ≤ ‖u‖ * ‖x‖ := by
  have h1 : ‖V u x‖ ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 := by
    rw [norm_V_sq, mul_pow]
    linarith [sq_nonneg ⟪u, x⟫_ℝ]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1

@[simp]
theorem inner_V_left (u x : E) : ⟪u, V u x⟫_ℝ = 0 := by
  rw [inner_eq_sum_three, V_apply_zero, V_apply_one, V_apply_two]
  ring

@[simp]
theorem inner_V_right (u x : E) : ⟪x, V u x⟫_ℝ = 0 := by
  rw [inner_eq_sum_three, V_apply_zero, V_apply_one, V_apply_two]
  ring

theorem finrank_E : Module.finrank ℝ E = 3 := by
  simp [E]

theorem volume_unitBall : volume (Metric.ball (0 : E) 1) = ENNReal.ofReal (4 * π / 3) := by
  rw [EuclideanSpace.volume_ball_fin_three]
  simp [mul_comm π 4]

theorem volumeReal_unitBall : volume.real (Metric.ball (0 : E) 1) = 4 * π / 3 := by
  rw [Measure.real, volume_unitBall, ENNReal.toReal_ofReal (by positivity)]

theorem toSphere_real_univ : (volume : Measure E).toSphere.real Set.univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, finrank_E, volumeReal_unitBall]
  norm_num
  ring

/-- Linear isometry flipping the sign of coordinate `k` on `E` and fixing the other coordinates. -/
def flipCoord (k : Fin 3) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

@[simp]
theorem flipCoord_apply_self (k : Fin 3) (x : E) : flipCoord k x k = -x k := by
  change (if k = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x k) = -x k
  simp

theorem flipCoord_apply_of_ne {k i : Fin 3} (h : i ≠ k) (x : E) : flipCoord k x i = x i := by
  change (if i = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x i) = x i
  simp [h]

/-- Linear isometry permuting coordinates of `E` by `σ : Equiv.Perm (Fin 3)`. -/
def permCoord (σ : Equiv.Perm (Fin 3)) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

@[simp]
theorem permCoord_apply (σ : Equiv.Perm (Fin 3)) (x : E) (i : Fin 3) :
    permCoord σ x i = x (σ.symm i) := rfl

/-! ### Whole-space radial and angular integration -/

/-- Exact integrability characterization for `x ↦ ‖x‖ ^ 2 * f ‖x‖` on `E = ℝ³`. -/
theorem integrable_norm_sq_mul_radial_iff (f : ℝ → ℝ) :
    Integrable (fun x : E => ‖x‖ ^ 2 * f ‖x‖) ↔
      IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0) := by
  have h := integrable_fun_norm_addHaar (E := E) (μ := volume) (f := fun r : ℝ => r ^ 2 * f r)
  rw [finrank_E] at h
  refine h.trans (integrableOn_congr_fun (fun r _ => ?_) measurableSet_Ioi)
  simp only [smul_eq_mul]
  ring

/-- Integrability of `x ↦ ‖x‖ ^ 2 * f ‖x‖` on `E` from `IntegrableOn (fun r => r^4 * f r) (Ioi 0)`. -/
theorem integrable_norm_sq_mul_radial {f : ℝ → ℝ}
    (hf : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0)) :
    Integrable (fun x : E => ‖x‖ ^ 2 * f ‖x‖) :=
  (integrable_norm_sq_mul_radial_iff f).mpr hf

/-- Exact radial integration identity `∫ x : E, ‖x‖^2 * f ‖x‖ = 4 * π * ∫ r in Ioi 0, r^4 * f r`. -/
theorem integral_norm_sq_mul_radial (f : ℝ → ℝ) :
    ∫ x : E, ‖x‖ ^ 2 * f ‖x‖ = 4 * π * (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * f r) := by
  have h := integral_fun_norm_addHaar (E := E) (μ := volume) (fun r : ℝ => r ^ 2 * f r)
  rw [h, finrank_E, volumeReal_unitBall, nsmul_eq_mul, smul_eq_mul]
  have hcongr : ∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • (r ^ 2 * f r) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 4 * f r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [hcongr]
  ring

/-- Integrability of `x ↦ x i * x j * f ‖x‖` on `E` for measurable `f` with `r^4 * f r`
integrable on `(0, ∞)`. -/
theorem integrable_coord_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (i j : Fin 3) :
    Integrable (fun x : E => x i * x j * f ‖x‖) := by
  refine (integrable_norm_sq_mul_radial hf_int).mono ?_ ?_
  · exact (((PiLp.continuous_apply 2 _ i).measurable.mul
      (PiLp.continuous_apply 2 _ j).measurable).mul
      (hf_meas.comp measurable_norm)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    calc
      |x i| * |x j| ≤ ‖x‖ * ‖x‖ :=
        mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
      _ = ‖x‖ ^ 2 := (sq ‖x‖).symm

/-- Mixed coordinate integrals `∫ x : E, x i * x j * f ‖x‖` vanish for `i ≠ j` by sign-flip
linear isometry invariance. -/
theorem integral_coord_mul_radial_eq_zero_of_ne (f : ℝ → ℝ) {i j : Fin 3} (h : i ≠ j) :
    ∫ x : E, x i * x j * f ‖x‖ = 0 := by
  have hcomp := MeasureTheory.integral_comp (flipCoord i) (fun x : E => x i * x j * f ‖x‖)
  have hneg : (fun x : E => flipCoord i x i * flipCoord i x j * f ‖flipCoord i x‖) =
      fun x : E => -(x i * x j * f ‖x‖) := by
    ext x
    rw [flipCoord_apply_self, flipCoord_apply_of_ne h.symm, LinearIsometryEquiv.norm_map]
    ring
  rw [hneg, integral_neg] at hcomp
  linarith

/-- Diagonal coordinate integrals `∫ x : E, (x i)^2 * f ‖x‖` all coincide by coordinate-permutation
linear isometry invariance. -/
theorem integral_coord_sq_mul_radial_eq (f : ℝ → ℝ) (i j : Fin 3) :
    ∫ x : E, (x i) ^ 2 * f ‖x‖ = ∫ x : E, (x j) ^ 2 * f ‖x‖ := by
  have hcomp := MeasureTheory.integral_comp (permCoord (Equiv.swap i j))
    (fun x : E => (x i) ^ 2 * f ‖x‖)
  have hswap : (fun x : E => (permCoord (Equiv.swap i j) x i) ^ 2 *
      f ‖permCoord (Equiv.swap i j) x‖) = fun x : E => (x j) ^ 2 * f ‖x‖ := by
    ext x
    rw [permCoord_apply, Equiv.symm_swap, Equiv.swap_apply_left, LinearIsometryEquiv.norm_map]
  rw [hswap] at hcomp
  exact hcomp.symm

private theorem integrable_add_fn {g₁ g₂ : E → ℝ} (h₁ : Integrable g₁) (h₂ : Integrable g₂) :
    Integrable (fun x : E => g₁ x + g₂ x) :=
  h₁.add h₂

private theorem integral_add_fn {g₁ g₂ : E → ℝ} (h₁ : Integrable g₁) (h₂ : Integrable g₂) :
    (∫ x : E, g₁ x + g₂ x) = (∫ x : E, g₁ x) + (∫ x : E, g₂ x) :=
  integral_add h₁ h₂

private theorem integrable_sum_three {g : Fin 3 → E → ℝ}
    (h : ∀ k : Fin 3, Integrable (g k)) :
    Integrable (fun x : E => g 0 x + g 1 x + g 2 x) :=
  integrable_add_fn (integrable_add_fn (h 0) (h 1)) (h 2)

private theorem integral_sum_three {g : Fin 3 → E → ℝ}
    (h : ∀ k : Fin 3, Integrable (g k)) :
    (∫ x : E, g 0 x + g 1 x + g 2 x) =
      (∫ x : E, g 0 x) + (∫ x : E, g 1 x) + (∫ x : E, g 2 x) := by
  rw [integral_add_fn (integrable_add_fn (h 0) (h 1)) (h 2), integral_add_fn (h 0) (h 1)]

/-- Each diagonal coordinate integral `∫ x : E, (x i)^2 * f ‖x‖` equals
`(4 * π / 3) * ∫ r in Ioi 0, r^4 * f r`. -/
theorem integral_coord_sq_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (i : Fin 3) :
    ∫ x : E, (x i) ^ 2 * f ‖x‖ = (4 * π / 3) * (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * f r) := by
  have hint : ∀ k : Fin 3, Integrable (fun x : E => (x k) ^ 2 * f ‖x‖) := by
    intro k
    simpa only [sq] using integrable_coord_mul_radial hf_meas hf_int k k
  have hsum_fn : (fun x : E => ‖x‖ ^ 2 * f ‖x‖) =
      fun x : E => (x 0) ^ 2 * f ‖x‖ + (x 1) ^ 2 * f ‖x‖ + (x 2) ^ 2 * f ‖x‖ := by
    ext x
    rw [norm_sq_eq_sum_three]
    ring
  have hsum_int : ∫ x : E, ‖x‖ ^ 2 * f ‖x‖ =
      (∫ x : E, (x 0) ^ 2 * f ‖x‖) + (∫ x : E, (x 1) ^ 2 * f ‖x‖) +
        (∫ x : E, (x 2) ^ 2 * f ‖x‖) := by
    rw [hsum_fn, integral_sum_three hint]
  rw [integral_coord_sq_mul_radial_eq f 0 i,
    integral_coord_sq_mul_radial_eq f 1 i,
    integral_coord_sq_mul_radial_eq f 2 i,
    integral_norm_sq_mul_radial] at hsum_int
  linarith

/-- Full second-moment coordinate tensor identity on `E`:
`∫ x : E, x i * x j * f ‖x‖ = (4 * π / 3) * δ_{ij} * ∫ r in Ioi 0, r^4 * f r`. -/
theorem integral_coord_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (i j : Fin 3) :
    ∫ x : E, x i * x j * f ‖x‖ =
      if i = j then (4 * π / 3) * (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * f r) else 0 := by
  split_ifs with h
  · subst h
    simpa only [sq] using integral_coord_sq_mul_radial hf_meas hf_int i
  · exact integral_coord_mul_radial_eq_zero_of_ne f h

private theorem inner_mul_inner_mul_radial_eq (f : ℝ → ℝ) (u v x : E) :
    ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ * f ‖x‖ =
      ((u 0 * v 0) * (x 0 * x 0 * f ‖x‖) +
        (u 0 * v 1) * (x 0 * x 1 * f ‖x‖) +
        (u 0 * v 2) * (x 0 * x 2 * f ‖x‖)) +
      ((u 1 * v 0) * (x 1 * x 0 * f ‖x‖) +
        (u 1 * v 1) * (x 1 * x 1 * f ‖x‖) +
        (u 1 * v 2) * (x 1 * x 2 * f ‖x‖)) +
      ((u 2 * v 0) * (x 2 * x 0 * f ‖x‖) +
        (u 2 * v 1) * (x 2 * x 1 * f ‖x‖) +
        (u 2 * v 2) * (x 2 * x 2 * f ‖x‖)) := by
  rw [inner_eq_sum_three u x, inner_eq_sum_three v x]
  ring

/-- Integrability of `x ↦ ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ * f ‖x‖` on `E`. -/
theorem integrable_inner_mul_inner_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (u v : E) :
    Integrable (fun x : E => ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ * f ‖x‖) := by
  have hrow : ∀ i : Fin 3, Integrable (fun x : E =>
      (u i * v 0) * (x i * x 0 * f ‖x‖) +
      (u i * v 1) * (x i * x 1 * f ‖x‖) +
      (u i * v 2) * (x i * x 2 * f ‖x‖)) := fun i =>
    integrable_sum_three (g := fun j x => (u i * v j) * (x i * x j * f ‖x‖)) fun j =>
      (integrable_coord_mul_radial hf_meas hf_int i j).const_mul (u i * v j)
  refine (integrable_sum_three hrow).congr ?_
  exact Filter.Eventually.of_forall fun x => (inner_mul_inner_mul_radial_eq f u v x).symm

/-- Exact angular-radial integral of `⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ * f ‖x‖` on `E`:
coefficient `4 * π / 3`. -/
theorem integral_inner_mul_inner_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (u v : E) :
    ∫ x : E, ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ * f ‖x‖ =
      (4 * π / 3) * ⟪u, v⟫_ℝ * (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * f r) := by
  have hterm : ∀ i j : Fin 3,
      Integrable (fun x : E => (u i * v j) * (x i * x j * f ‖x‖)) := fun i j =>
    (integrable_coord_mul_radial hf_meas hf_int i j).const_mul (u i * v j)
  have hrow : ∀ i : Fin 3, Integrable (fun x : E =>
      (u i * v 0) * (x i * x 0 * f ‖x‖) +
      (u i * v 1) * (x i * x 1 * f ‖x‖) +
      (u i * v 2) * (x i * x 2 * f ‖x‖)) := fun i =>
    integrable_sum_three (g := fun j x => (u i * v j) * (x i * x j * f ‖x‖)) (hterm i)
  have hexp : (fun x : E => ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ * f ‖x‖) = fun x : E =>
      ((u 0 * v 0) * (x 0 * x 0 * f ‖x‖) +
        (u 0 * v 1) * (x 0 * x 1 * f ‖x‖) +
        (u 0 * v 2) * (x 0 * x 2 * f ‖x‖)) +
      ((u 1 * v 0) * (x 1 * x 0 * f ‖x‖) +
        (u 1 * v 1) * (x 1 * x 1 * f ‖x‖) +
        (u 1 * v 2) * (x 1 * x 2 * f ‖x‖)) +
      ((u 2 * v 0) * (x 2 * x 0 * f ‖x‖) +
        (u 2 * v 1) * (x 2 * x 1 * f ‖x‖) +
        (u 2 * v 2) * (x 2 * x 2 * f ‖x‖)) := by
    ext x
    exact inner_mul_inner_mul_radial_eq f u v x
  rw [hexp,
    integral_sum_three (g := fun i x =>
      (u i * v 0) * (x i * x 0 * f ‖x‖) +
      (u i * v 1) * (x i * x 1 * f ‖x‖) +
      (u i * v 2) * (x i * x 2 * f ‖x‖)) hrow,
    integral_sum_three (g := fun j x => (u 0 * v j) * (x 0 * x j * f ‖x‖)) (hterm 0),
    integral_sum_three (g := fun j x => (u 1 * v j) * (x 1 * x j * f ‖x‖)) (hterm 1),
    integral_sum_three (g := fun j x => (u 2 * v j) * (x 2 * x j * f ‖x‖)) (hterm 2)]
  simp_rw [integral_const_mul, integral_coord_mul_radial hf_meas hf_int]
  rw [inner_eq_sum_three u v]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

/-- Integrability of `x ↦ ⟪V u x, V v x⟫_ℝ * f ‖x‖` on `E = EuclideanSpace ℝ (Fin 3)`
for any measurable radial weight `f` with `IntegrableOn (fun r => r^4 * f r) (Set.Ioi 0)`. -/
theorem integrable_inner_V_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (u v : E) :
    Integrable (fun x : E => ⟪V u x, V v x⟫_ℝ * f ‖x‖) := by
  have hsub := ((integrable_norm_sq_mul_radial hf_int).const_mul ⟪u, v⟫_ℝ).sub
    (integrable_inner_mul_inner_mul_radial hf_meas hf_int u v)
  refine hsub.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [Pi.sub_apply]
  rw [inner_V_V]
  ring

/-- Exact angular-radial integration identity on `E = EuclideanSpace ℝ (Fin 3)`:
`∫ x : E, ⟪V u x, V v x⟫_ℝ * f ‖x‖ = (8 * π / 3) * ⟪u, v⟫_ℝ * ∫ r in Set.Ioi 0, r^4 * f r`. -/
theorem integral_inner_V_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (u v : E) :
    ∫ x : E, ⟪V u x, V v x⟫_ℝ * f ‖x‖ =
      (8 * π / 3) * ⟪u, v⟫_ℝ * (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * f r) := by
  have hexp : (fun x : E => ⟪V u x, V v x⟫_ℝ * f ‖x‖) =
      fun x : E => ⟪u, v⟫_ℝ * (‖x‖ ^ 2 * f ‖x‖) - ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ * f ‖x‖ := by
    ext x
    rw [inner_V_V]
    ring
  rw [hexp, integral_sub ((integrable_norm_sq_mul_radial hf_int).const_mul ⟪u, v⟫_ℝ)
      (integrable_inner_mul_inner_mul_radial hf_meas hf_int u v),
    integral_const_mul, integral_norm_sq_mul_radial,
    integral_inner_mul_inner_mul_radial hf_meas hf_int u v]
  ring

/-- Integrability of `x ↦ ‖V u x‖^2 * f ‖x‖` on `E`. -/
theorem integrable_norm_V_sq_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (u : E) :
    Integrable (fun x : E => ‖V u x‖ ^ 2 * f ‖x‖) := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_inner_V_mul_radial hf_meas hf_int u u

/-- Exact angular-radial integration identity for `‖V u x‖^2 * f ‖x‖` on `E`. -/
theorem integral_norm_V_sq_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (u : E) :
    ∫ x : E, ‖V u x‖ ^ 2 * f ‖x‖ =
      (8 * π / 3) * ‖u‖ ^ 2 * (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * f r) := by
  simpa only [real_inner_self_eq_norm_sq] using integral_inner_V_mul_radial hf_meas hf_int u u

/-- Shifted-center whole-space integrability of `x ↦ ‖x - x₀‖^2 * f ‖x - x₀‖`. -/
theorem integrable_norm_sq_sub_mul_radial {f : ℝ → ℝ}
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (x₀ : E) :
    Integrable (fun x : E => ‖x - x₀‖ ^ 2 * f ‖x - x₀‖) :=
  (integrable_norm_sq_mul_radial hf_int).comp_sub_right x₀

/-- Shifted-center whole-space identity for `x ↦ ‖x - x₀‖^2 * f ‖x - x₀‖`. -/
theorem integral_norm_sq_sub_mul_radial (f : ℝ → ℝ) (x₀ : E) :
    ∫ x : E, ‖x - x₀‖ ^ 2 * f ‖x - x₀‖ =
      4 * π * (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * f r) := by
  rw [integral_sub_right_eq_self (fun x : E => ‖x‖ ^ 2 * f ‖x‖) x₀,
    integral_norm_sq_mul_radial f]

/-- Shifted-center whole-space integrability of `x ↦ ⟪V u (x - x₀), V v (x - x₀)⟫_ℝ * f ‖x - x₀‖`. -/
theorem integrable_inner_V_sub_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (u v x₀ : E) :
    Integrable (fun x : E => ⟪V u (x - x₀), V v (x - x₀)⟫_ℝ * f ‖x - x₀‖) :=
  (integrable_inner_V_mul_radial hf_meas hf_int u v).comp_sub_right x₀

/-- Shifted-center whole-space identity for `x ↦ ⟪V u (x - x₀), V v (x - x₀)⟫_ℝ * f ‖x - x₀‖`. -/
theorem integral_inner_V_sub_mul_radial {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioi 0))
    (u v x₀ : E) :
    ∫ x : E, ⟪V u (x - x₀), V v (x - x₀)⟫_ℝ * f ‖x - x₀‖ =
      (8 * π / 3) * ⟪u, v⟫_ℝ * (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * f r) := by
  rw [integral_sub_right_eq_self (fun x : E => ⟪V u x, V v x⟫_ℝ * f ‖x‖) x₀,
    integral_inner_V_mul_radial hf_meas hf_int u v]

/-! ### Ball radial and angular integration -/

private theorem indicator_ball_mul_radial (g : E → ℝ) (f : ℝ → ℝ) (R : ℝ) :
    (Metric.ball (0 : E) R).indicator (fun x : E => g x * f ‖x‖) =
      fun x : E => g x * (Set.Iio R).indicator f ‖x‖ := by
  funext x
  by_cases hx : ‖x‖ < R
  · have h1 : x ∈ Metric.ball (0 : E) R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h2 : ‖x‖ ∈ Set.Iio R := hx
    simp [h1, h2]
  · have h1 : x ∉ Metric.ball (0 : E) R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h2 : ‖x‖ ∉ Set.Iio R := hx
    simp [h1, h2]

private theorem mul_indicator_Iio_radial (f : ℝ → ℝ) (R : ℝ) :
    (fun r : ℝ => r ^ 4 * (Set.Iio R).indicator f r) =
      (Set.Iio R).indicator (fun r : ℝ => r ^ 4 * f r) := by
  funext r
  by_cases hr : r < R
  · have h : r ∈ Set.Iio R := hr
    simp [h]
  · have h : r ∉ Set.Iio R := hr
    simp [h]

private theorem integrableOn_Ioi_mul_indicator_Iio {f : ℝ → ℝ} {R : ℝ}
    (hf : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R)) :
    IntegrableOn (fun r : ℝ => r ^ 4 * (Set.Iio R).indicator f r) (Set.Ioi 0) := by
  rw [mul_indicator_Iio_radial, IntegrableOn, integrable_indicator_iff measurableSet_Iio,
    IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
  exact hf

private theorem setIntegral_Ioi_mul_indicator_Iio (f : ℝ → ℝ) (R : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 4 * (Set.Iio R).indicator f r =
      ∫ r in Set.Ioo (0 : ℝ) R, r ^ 4 * f r := by
  simp_rw [congrFun (mul_indicator_Iio_radial f R)]
  rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]

/-- Exact integrability characterization for `x ↦ ‖x‖ ^ 2 * f ‖x‖` on `Metric.ball (0 : E) R`. -/
theorem integrableOn_ball_norm_sq_mul_radial_iff (f : ℝ → ℝ) (R : ℝ) :
    IntegrableOn (fun x : E => ‖x‖ ^ 2 * f ‖x‖) (Metric.ball (0 : E) R) ↔
      IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R) := by
  have h := integrableOn_fun_norm_addHaar (E := E) (μ := volume)
    (f := fun r : ℝ => r ^ 2 * f r) (r := R)
  rw [finrank_E] at h
  refine h.trans (integrableOn_congr_fun (fun r _ => ?_) measurableSet_Ioo)
  simp only [smul_eq_mul]
  ring

/-- Integrability of `x ↦ ‖x‖ ^ 2 * f ‖x‖` on `Metric.ball (0 : E) R`. -/
theorem integrableOn_ball_norm_sq_mul_radial {f : ℝ → ℝ} {R : ℝ}
    (hf : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R)) :
    IntegrableOn (fun x : E => ‖x‖ ^ 2 * f ‖x‖) (Metric.ball (0 : E) R) :=
  (integrableOn_ball_norm_sq_mul_radial_iff f R).mpr hf

/-- Exact radial integration identity on `Metric.ball (0 : E) R`:
`∫ x in Metric.ball 0 R, ‖x‖^2 * f ‖x‖ = 4 * π * ∫ r in Set.Ioo 0 R, r^4 * f r`. -/
theorem setIntegral_ball_norm_sq_mul_radial (f : ℝ → ℝ) (R : ℝ) :
    ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ 2 * f ‖x‖ =
      4 * π * (∫ r in Set.Ioo (0 : ℝ) R, r ^ 4 * f r) := by
  rw [← integral_indicator measurableSet_ball,
    indicator_ball_mul_radial (fun x : E => ‖x‖ ^ 2) f R,
    integral_norm_sq_mul_radial, setIntegral_Ioi_mul_indicator_Iio]

/-- Interval-integral form of `setIntegral_ball_norm_sq_mul_radial` for `0 ≤ R`. -/
theorem setIntegral_ball_norm_sq_mul_radial_of_nonneg (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ 2 * f ‖x‖ =
      4 * π * (∫ r in (0 : ℝ)..R, r ^ 4 * f r) := by
  rw [setIntegral_ball_norm_sq_mul_radial, intervalIntegral.integral_of_le hR,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Integrability of `x ↦ x i * x j * f ‖x‖` on `Metric.ball (0 : E) R`. -/
theorem integrableOn_ball_coord_mul_radial {f : ℝ → ℝ} {R : ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (i j : Fin 3) :
    IntegrableOn (fun x : E => x i * x j * f ‖x‖) (Metric.ball (0 : E) R) := by
  rw [← integrable_indicator_iff measurableSet_ball,
    indicator_ball_mul_radial (fun x : E => x i * x j) f R]
  exact integrable_coord_mul_radial (hf_meas.indicator measurableSet_Iio)
    (integrableOn_Ioi_mul_indicator_Iio hf_int) i j

/-- Second-moment coordinate tensor identity on `Metric.ball (0 : E) R`:
`∫ x in Metric.ball 0 R, x i * x j * f ‖x‖ = (4 * π / 3) * δ_{ij} * ∫ r in Ioo 0 R, r^4 * f r`. -/
theorem setIntegral_ball_coord_mul_radial {f : ℝ → ℝ} {R : ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (i j : Fin 3) :
    ∫ x in Metric.ball (0 : E) R, x i * x j * f ‖x‖ =
      if i = j then (4 * π / 3) * (∫ r in Set.Ioo (0 : ℝ) R, r ^ 4 * f r) else 0 := by
  rw [← integral_indicator measurableSet_ball,
    indicator_ball_mul_radial (fun x : E => x i * x j) f R,
    integral_coord_mul_radial (hf_meas.indicator measurableSet_Iio)
      (integrableOn_Ioi_mul_indicator_Iio hf_int) i j,
    setIntegral_Ioi_mul_indicator_Iio]

/-- Integrability of `x ↦ ⟪V u x, V v x⟫_ℝ * f ‖x‖` on `Metric.ball (0 : E) R`
for any measurable radial weight `f` with `IntegrableOn (fun r => r^4 * f r) (Set.Ioo 0 R)`. -/
theorem integrableOn_ball_inner_V_mul_radial {f : ℝ → ℝ} {R : ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (u v : E) :
    IntegrableOn (fun x : E => ⟪V u x, V v x⟫_ℝ * f ‖x‖) (Metric.ball (0 : E) R) := by
  rw [← integrable_indicator_iff measurableSet_ball,
    indicator_ball_mul_radial (fun x : E => ⟪V u x, V v x⟫_ℝ) f R]
  exact integrable_inner_V_mul_radial (hf_meas.indicator measurableSet_Iio)
    (integrableOn_Ioi_mul_indicator_Iio hf_int) u v

/-- Exact angular-radial integration identity on `Metric.ball (0 : E) R`:
`∫ x in Metric.ball 0 R, ⟪V u x, V v x⟫_ℝ * f ‖x‖ = (8 * π / 3) * ⟪u, v⟫_ℝ * ∫ r in Set.Ioo 0 R, r^4 * f r`. -/
theorem setIntegral_ball_inner_V_mul_radial {f : ℝ → ℝ} {R : ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (u v : E) :
    ∫ x in Metric.ball (0 : E) R, ⟪V u x, V v x⟫_ℝ * f ‖x‖ =
      (8 * π / 3) * ⟪u, v⟫_ℝ * (∫ r in Set.Ioo (0 : ℝ) R, r ^ 4 * f r) := by
  rw [← integral_indicator measurableSet_ball,
    indicator_ball_mul_radial (fun x : E => ⟪V u x, V v x⟫_ℝ) f R,
    integral_inner_V_mul_radial (hf_meas.indicator measurableSet_Iio)
      (integrableOn_Ioi_mul_indicator_Iio hf_int) u v,
    setIntegral_Ioi_mul_indicator_Iio]

/-- Interval-integral form of `setIntegral_ball_inner_V_mul_radial` for `0 ≤ R`:
`∫ x in Metric.ball 0 R, ⟪V u x, V v x⟫_ℝ * f ‖x‖ = (8 * π / 3) * ⟪u, v⟫_ℝ * ∫ r in 0..R, r^4 * f r`. -/
theorem setIntegral_ball_inner_V_mul_radial_of_nonneg {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (u v : E) :
    ∫ x in Metric.ball (0 : E) R, ⟪V u x, V v x⟫_ℝ * f ‖x‖ =
      (8 * π / 3) * ⟪u, v⟫_ℝ * (∫ r in (0 : ℝ)..R, r ^ 4 * f r) := by
  rw [setIntegral_ball_inner_V_mul_radial hf_meas hf_int u v,
    intervalIntegral.integral_of_le hR, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Integrability of `x ↦ ‖V u x‖^2 * f ‖x‖` on `Metric.ball (0 : E) R`. -/
theorem integrableOn_ball_norm_V_sq_mul_radial {f : ℝ → ℝ} {R : ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (u : E) :
    IntegrableOn (fun x : E => ‖V u x‖ ^ 2 * f ‖x‖) (Metric.ball (0 : E) R) := by
  simpa only [real_inner_self_eq_norm_sq] using
    integrableOn_ball_inner_V_mul_radial hf_meas hf_int u u

/-- Exact angular-radial integration identity for `‖V u x‖^2 * f ‖x‖` on `Metric.ball (0 : E) R`. -/
theorem setIntegral_ball_norm_V_sq_mul_radial {f : ℝ → ℝ} {R : ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (u : E) :
    ∫ x in Metric.ball (0 : E) R, ‖V u x‖ ^ 2 * f ‖x‖ =
      (8 * π / 3) * ‖u‖ ^ 2 * (∫ r in Set.Ioo (0 : ℝ) R, r ^ 4 * f r) := by
  simpa only [real_inner_self_eq_norm_sq] using
    setIntegral_ball_inner_V_mul_radial hf_meas hf_int u u

/-- Interval-integral form of `setIntegral_ball_norm_V_sq_mul_radial` for `0 ≤ R`. -/
theorem setIntegral_ball_norm_V_sq_mul_radial_of_nonneg {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (u : E) :
    ∫ x in Metric.ball (0 : E) R, ‖V u x‖ ^ 2 * f ‖x‖ =
      (8 * π / 3) * ‖u‖ ^ 2 * (∫ r in (0 : ℝ)..R, r ^ 4 * f r) := by
  simpa only [real_inner_self_eq_norm_sq] using
    setIntegral_ball_inner_V_mul_radial_of_nonneg hR hf_meas hf_int u u

private theorem indicator_ball_sub_center (h : E → ℝ) (x₀ : E) (R : ℝ) :
    (Metric.ball x₀ R).indicator (fun x : E => h (x - x₀)) =
      fun x : E => (Metric.ball (0 : E) R).indicator h (x - x₀) := by
  funext x
  by_cases hx : ‖x - x₀‖ < R
  · have h1 : x ∈ Metric.ball x₀ R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h2 : x - x₀ ∈ Metric.ball (0 : E) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hx
    simp [h1, h2]
  · have h1 : x ∉ Metric.ball x₀ R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h2 : x - x₀ ∉ Metric.ball (0 : E) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hx
    simp [h1, h2]

/-- Shifted-ball integrability of `x ↦ ‖x - x₀‖^2 * f ‖x - x₀‖` on `Metric.ball x₀ R`. -/
theorem integrableOn_ball_center_norm_sq_mul_radial {f : ℝ → ℝ} {R : ℝ}
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (x₀ : E) :
    IntegrableOn (fun x : E => ‖x - x₀‖ ^ 2 * f ‖x - x₀‖) (Metric.ball x₀ R) := by
  rw [← integrable_indicator_iff measurableSet_ball,
    indicator_ball_sub_center (fun x : E => ‖x‖ ^ 2 * f ‖x‖) x₀ R]
  exact ((integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_ball_norm_sq_mul_radial hf_int)).comp_sub_right x₀

/-- Shifted-ball integration identity for `x ↦ ‖x - x₀‖^2 * f ‖x - x₀‖` on `Metric.ball x₀ R`. -/
theorem setIntegral_ball_center_norm_sq_mul_radial (f : ℝ → ℝ) (x₀ : E) (R : ℝ) :
    ∫ x in Metric.ball x₀ R, ‖x - x₀‖ ^ 2 * f ‖x - x₀‖ =
      4 * π * (∫ r in Set.Ioo (0 : ℝ) R, r ^ 4 * f r) := by
  rw [← integral_indicator measurableSet_ball,
    indicator_ball_sub_center (fun x : E => ‖x‖ ^ 2 * f ‖x‖) x₀ R,
    integral_sub_right_eq_self _ x₀, integral_indicator measurableSet_ball,
    setIntegral_ball_norm_sq_mul_radial]

/-- Shifted-ball integrability of `x ↦ ⟪V u (x - x₀), V v (x - x₀)⟫_ℝ * f ‖x - x₀‖`
on `Metric.ball x₀ R`. -/
theorem integrableOn_ball_center_inner_V_mul_radial {f : ℝ → ℝ} {R : ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (u v x₀ : E) :
    IntegrableOn (fun x : E => ⟪V u (x - x₀), V v (x - x₀)⟫_ℝ * f ‖x - x₀‖)
      (Metric.ball x₀ R) := by
  rw [← integrable_indicator_iff measurableSet_ball,
    indicator_ball_sub_center (fun x : E => ⟪V u x, V v x⟫_ℝ * f ‖x‖) x₀ R]
  exact ((integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_ball_inner_V_mul_radial hf_meas hf_int u v)).comp_sub_right x₀

/-- Shifted-ball angular-radial integration identity on `Metric.ball x₀ R`. -/
theorem setIntegral_ball_center_inner_V_mul_radial {f : ℝ → ℝ} {R : ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (u v x₀ : E) :
    ∫ x in Metric.ball x₀ R, ⟪V u (x - x₀), V v (x - x₀)⟫_ℝ * f ‖x - x₀‖ =
      (8 * π / 3) * ⟪u, v⟫_ℝ * (∫ r in Set.Ioo (0 : ℝ) R, r ^ 4 * f r) := by
  rw [← integral_indicator measurableSet_ball,
    indicator_ball_sub_center (fun x : E => ⟪V u x, V v x⟫_ℝ * f ‖x‖) x₀ R,
    integral_sub_right_eq_self _ x₀, integral_indicator measurableSet_ball,
    setIntegral_ball_inner_V_mul_radial hf_meas hf_int u v]

/-- Interval-integral form of `setIntegral_ball_center_inner_V_mul_radial` for `0 ≤ R`. -/
theorem setIntegral_ball_center_inner_V_mul_radial_of_nonneg {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ => r ^ 4 * f r) (Set.Ioo 0 R))
    (u v x₀ : E) :
    ∫ x in Metric.ball x₀ R, ⟪V u (x - x₀), V v (x - x₀)⟫_ℝ * f ‖x - x₀‖ =
      (8 * π / 3) * ⟪u, v⟫_ℝ * (∫ r in (0 : ℝ)..R, r ^ 4 * f r) := by
  rw [setIntegral_ball_center_inner_V_mul_radial hf_meas hf_int u v x₀,
    intervalIntegral.integral_of_le hR, MeasureTheory.integral_Ioc_eq_integral_Ioo]

end Vortex.Radial

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions

public import Vortex.Imports

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Vortex.Swirl

open scoped RealInnerProductSpace Gradient

/-- Curl of a vector field `f : E → E` defined via `fderiv`. -/
def curl (f : E → E) (x : E) : E :=
  ∑ i : Fin 3, V (EuclideanSpace.single i 1) (fderiv ℝ f x (EuclideanSpace.single i 1))

/-- Scalar potential `ψ(x) = (1/5)(‖x‖² - 3R²)⟪b, x⟫` on `E`. -/
def ψ (R : ℝ) (b x : E) : ℝ :=
  (1 / 5 : ℝ) * (‖x‖ ^ 2 - 3 * R ^ 2) * ⟪b, x⟫

/-- Double cross-product field `g(x) = (b × x) × x`. -/
def g (b x : E) : E :=
  V (V b x) x

/-- Divergence-free projected swirl vorticity basis field
`q(x) = (3/5)(⟪b, x⟫ • x + (R² - 2‖x‖²) • b)`. -/
def q (R : ℝ) (b x : E) : E :=
  (3 / 5 : ℝ) • (⟪b, x⟫ • x + (R ^ 2 - 2 * ‖x‖ ^ 2) • b)

/-! ### Basic cross-product properties on `E` -/

@[simp]
lemma ofLp_V (u x : E) : (V u x).ofLp = crossProduct u.ofLp x.ofLp := rfl

lemma inner_eq_dotProduct (u v : E) : ⟪u, v⟫ = dotProduct u.ofLp v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

lemma dotProduct_self_eq_norm_sq (x : E) : dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
  rw [← inner_eq_dotProduct, real_inner_self_eq_norm_sq]

@[simp]
lemma V_self (u : E) : V u u = 0 := by
  apply WithLp.ofLp_injective
  simp [ofLp_V]

lemma V_anticomm (u x : E) : V u x = -V x u := by
  apply WithLp.ofLp_injective
  simp [ofLp_V]

@[simp]
lemma inner_self_V (u x : E) : ⟪u, V u x⟫ = 0 := by
  rw [inner_eq_dotProduct, ofLp_V, dot_self_cross]

@[simp]
lemma inner_V_self (u x : E) : ⟪x, V u x⟫ = 0 := by
  rw [inner_eq_dotProduct, ofLp_V, dot_cross_self]

/-- Continuous linear map `x ↦ V u x` for fixed `u : E`. -/
def VCLM (u : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘ₗ
      crossProduct u.ofLp ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap)

@[simp]
lemma VCLM_apply (u x : E) : VCLM u x = V u x := rfl

lemma V_add_right (u x y : E) : V u (x + y) = V u x + V u y :=
  map_add (VCLM u) x y

lemma V_sub_right (u x y : E) : V u (x - y) = V u x - V u y :=
  map_sub (VCLM u) x y

lemma V_smul_right (u : E) (c : ℝ) (x : E) : V u (c • x) = c • V u x :=
  map_smul (VCLM u) c x

lemma hasFDerivAt_V_right (u x : E) : HasFDerivAt (V u) (VCLM u) x :=
  (VCLM u).hasFDerivAt

lemma differentiable_V_right (u : E) : Differentiable ℝ (V u) :=
  (VCLM u).differentiable

/-- Vector triple-product expansion `g b x = (b × x) × x = ⟪b, x⟫ • x - ‖x‖² • b`. -/
lemma g_eq (b x : E) : g b x = ⟪b, x⟫ • x - ‖x‖ ^ 2 • b := by
  apply WithLp.ofLp_injective
  change crossProduct (crossProduct b.ofLp x.ofLp) x.ofLp =
    (⟪b, x⟫ • x - ‖x‖ ^ 2 • b).ofLp
  rw [cross_cross_eq_smul_sub_smul, ← inner_eq_dotProduct, ← dotProduct_self_eq_norm_sq]
  rfl

@[simp]
lemma inner_g_self (b x : E) : ⟪g b x, x⟫ = 0 := by
  rw [g, real_inner_comm, inner_V_self]

/-- Lagrange identity `‖u × x‖² = ‖u‖² ‖x‖² - ⟪u, x⟫²`. -/
lemma norm_V_sq (u x : E) : ‖V u x‖ ^ 2 = ‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2 := by
  rw [← dotProduct_self_eq_norm_sq (V u x), ofLp_V, cross_dot_cross,
    dotProduct_self_eq_norm_sq, dotProduct_self_eq_norm_sq, ← inner_eq_dotProduct,
    ← inner_eq_dotProduct, real_inner_comm x u]
  ring

/-- Norm bound `‖u × x‖ ≤ ‖u‖ * ‖x‖`. -/
lemma norm_V_le (u x : E) : ‖V u x‖ ≤ ‖u‖ * ‖x‖ := by
  have hsq : ‖V u x‖ ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 := by
    rw [norm_V_sq, mul_pow]
    nlinarith [sq_nonneg ⟪u, x⟫]
  by_contra! hlt
  nlinarith [hsq, mul_nonneg (norm_nonneg u) (norm_nonneg x)]

/-! ### 1. Interior gradient formula for `ψ` via `fderiv` -/

lemma innerSL_eq_toDual (v : E) : innerSL ℝ v = InnerProductSpace.toDual ℝ E v := by
  ext y
  rfl

/-- Fréchet derivative of `ψ R b` at `x` is inner product with `g b x - q R b x`. -/
theorem hasFDerivAt_ψ (R : ℝ) (b x : E) :
    HasFDerivAt (ψ R b) (innerSL ℝ (g b x - q R b x)) x := by
  unfold ψ
  have h1 : HasFDerivAt (fun z : E => ‖z‖ ^ 2 - 3 * R ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (3 * R ^ 2)
  have h2 : HasFDerivAt (fun z : E => (1 / 5 : ℝ) * (‖z‖ ^ 2 - 3 * R ^ 2))
      ((1 / 5 : ℝ) • (2 • innerSL ℝ x)) x :=
    h1.const_mul (1 / 5 : ℝ)
  have h3 : HasFDerivAt (fun z : E => ⟪b, z⟫) (innerSL ℝ b) x :=
    (innerSL ℝ b).hasFDerivAt
  refine (h2.fun_mul h3).congr_fderiv ?_
  ext y
  simp [g_eq, q]
  ring

theorem differentiable_ψ (R : ℝ) (b : E) : Differentiable ℝ (ψ R b) :=
  fun x => (hasFDerivAt_ψ R b x).differentiableAt

theorem fderiv_ψ (R : ℝ) (b x : E) :
    fderiv ℝ (ψ R b) x = innerSL ℝ (g b x - q R b x) :=
  (hasFDerivAt_ψ R b x).fderiv

theorem fderiv_ψ_apply (R : ℝ) (b x y : E) :
    fderiv ℝ (ψ R b) x y = ⟪g b x - q R b x, y⟫ := by
  rw [fderiv_ψ, innerSL_apply_apply]

theorem hasGradientAt_ψ (R : ℝ) (b x : E) :
    HasGradientAt (ψ R b) (g b x - q R b x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, ← innerSL_eq_toDual]
  exact hasFDerivAt_ψ R b x

theorem gradient_ψ (R : ℝ) (b x : E) :
    gradient (ψ R b) x = g b x - q R b x :=
  (hasGradientAt_ψ R b x).gradient

theorem gradient_ψ_eq (R : ℝ) (b : E) :
    gradient (ψ R b) = fun x => g b x - q R b x :=
  funext (gradient_ψ R b)

theorem q_eq_g_sub_gradient_ψ (R : ℝ) (b x : E) :
    q R b x = g b x - gradient (ψ R b) x := by
  rw [gradient_ψ, sub_sub_cancel]

/-! ### 2. Divergence-free and boundary tangency properties of `q` -/

/-- Continuous linear map representing `fderiv ℝ (q R b) x`. -/
def qFDeriv (b x : E) : E →L[ℝ] E :=
  (3 / 5 : ℝ) •
    ((innerSL ℝ b).smulRight x + ⟪b, x⟫ • ContinuousLinearMap.id ℝ E -
      ((4 : ℝ) • innerSL ℝ x).smulRight b)

@[simp]
lemma qFDeriv_apply (b x y : E) :
    qFDeriv b x y =
      (3 / 5 : ℝ) • (⟪b, y⟫ • x + ⟪b, x⟫ • y - (4 * ⟪x, y⟫) • b) := by
  simp [qFDeriv, mul_smul]

theorem hasFDerivAt_q (R : ℝ) (b x : E) :
    HasFDerivAt (q R b) (qFDeriv b x) x := by
  unfold q
  have h1 : HasFDerivAt (fun z : E => ⟪b, z⟫ • z)
      (⟪b, x⟫ • ContinuousLinearMap.id ℝ E + (innerSL ℝ b).smulRight x) x :=
    (innerSL ℝ b).hasFDerivAt.fun_smul (hasFDerivAt_id x)
  have h2 : HasFDerivAt (fun z : E => R ^ 2 - 2 * ‖z‖ ^ 2)
      (-((2 : ℝ) • (2 • innerSL ℝ x))) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2 : ℝ)).const_sub (R ^ 2)
  have h3 : HasFDerivAt (fun z : E => (R ^ 2 - 2 * ‖z‖ ^ 2) • b)
      ((-((2 : ℝ) • (2 • innerSL ℝ x))).smulRight b) x :=
    h2.smul_const b
  refine ((h1.fun_add h3).const_smul (3 / 5 : ℝ)).congr_fderiv ?_
  ext y i
  simp
  ring

theorem differentiable_q (R : ℝ) (b : E) : Differentiable ℝ (q R b) :=
  fun x => (hasFDerivAt_q R b x).differentiableAt

theorem fderiv_q (R : ℝ) (b x : E) :
    fderiv ℝ (q R b) x = qFDeriv b x :=
  (hasFDerivAt_q R b x).fderiv

theorem fderiv_q_apply (R : ℝ) (b x y : E) :
    fderiv ℝ (q R b) x y =
      (3 / 5 : ℝ) • (⟪b, y⟫ • x + ⟪b, x⟫ • y - (4 * ⟪x, y⟫) • b) := by
  rw [fderiv_q, qFDeriv_apply]

/-- `q R b` is divergence-free everywhere on `E`. -/
theorem div_q (R : ℝ) (b x : E) : div (q R b) x = 0 := by
  unfold div
  simp_rw [fderiv_q_apply]
  rw [Fin.sum_univ_three]
  simp [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.single, PiLp.single_apply]
  ring

/-- Radial inner product `⟪q R b x, x⟫ = (3/5)(R² - ‖x‖²)⟪b, x⟫`. -/
lemma inner_q_self (R : ℝ) (b x : E) :
    ⟪q R b x, x⟫ = (3 / 5 : ℝ) * (R ^ 2 - ‖x‖ ^ 2) * ⟪b, x⟫ := by
  simp only [q, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
  ring

/-- `q R b` is tangent to the sphere `‖x‖ = R`. -/
theorem q_tangent_of_norm_eq (R : ℝ) (b : E) {x : E} (hx : ‖x‖ = R) :
    ⟪q R b x, x⟫ = 0 := by
  rw [inner_q_self, hx, sub_self, mul_zero, zero_mul]

/-- `q R b` is tangent on `Metric.sphere 0 R`. -/
theorem q_tangent_sphere (R : ℝ) (b : E) {x : E} (hx : x ∈ Metric.sphere (0 : E) R) :
    ⟪q R b x, x⟫ = 0 :=
  q_tangent_of_norm_eq R b (by simpa [Metric.mem_sphere, dist_zero_right] using hx)

/-- `q R b` is orthogonal to the unit normal `R⁻¹ • x` on `‖x‖ = R`. -/
theorem q_tangent_unit_normal (R : ℝ) (b : E) {x : E} (hx : ‖x‖ = R) :
    ⟪q R b x, R⁻¹ • x⟫ = 0 := by
  rw [real_inner_smul_right, q_tangent_of_norm_eq R b hx, mul_zero]

/-- Pointwise inner product `⟪g b x, q R b x⟫ = (3/5)(2‖x‖² - R²)‖b × x‖²`. -/
lemma inner_g_q (R : ℝ) (b x : E) :
    ⟪g b x, q R b x⟫ = (3 / 5 : ℝ) * (2 * ‖x‖ ^ 2 - R ^ 2) * ‖V b x‖ ^ 2 := by
  rw [norm_V_sq, q, g_eq, real_inner_smul_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x b]
  ring

/-- Continuous linear map representing `fderiv ℝ (g b) x`. -/
def gFDeriv (b x : E) : E →L[ℝ] E :=
  (innerSL ℝ b).smulRight x + ⟪b, x⟫ • ContinuousLinearMap.id ℝ E -
    ((2 : ℝ) • innerSL ℝ x).smulRight b

@[simp]
lemma gFDeriv_apply (b x y : E) :
    gFDeriv b x y = ⟪b, y⟫ • x + ⟪b, x⟫ • y - (2 * ⟪x, y⟫) • b := by
  simp [gFDeriv, mul_smul]

theorem hasFDerivAt_g (b x : E) :
    HasFDerivAt (g b) (gFDeriv b x) x := by
  have hgeq : g b = fun z : E => ⟪b, z⟫ • z - ‖z‖ ^ 2 • b := funext (g_eq b)
  rw [hgeq]
  have h1 : HasFDerivAt (fun z : E => ⟪b, z⟫ • z)
      (⟪b, x⟫ • ContinuousLinearMap.id ℝ E + (innerSL ℝ b).smulRight x) x :=
    (innerSL ℝ b).hasFDerivAt.fun_smul (hasFDerivAt_id x)
  have h2 : HasFDerivAt (fun z : E => ‖z‖ ^ 2 • b)
      ((2 • innerSL ℝ x).smulRight b) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.smul_const b
  refine (h1.fun_sub h2).congr_fderiv ?_
  ext y i
  simp
  ring

theorem fderiv_g_apply (b x y : E) :
    fderiv ℝ (g b) x y = ⟪b, y⟫ • x + ⟪b, x⟫ • y - (2 * ⟪x, y⟫) • b := by
  rw [(hasFDerivAt_g b x).fderiv, gFDeriv_apply]

/-- Divergence of `g b` is `2 * ⟪b, x⟫`. -/
theorem div_g (b x : E) : div (g b) x = 2 * ⟪b, x⟫ := by
  unfold div
  simp_rw [fderiv_g_apply]
  rw [Fin.sum_univ_three]
  simp [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.single, PiLp.single_apply]
  ring

/-! ### 3. Curl and divergence of `t(x) = (R² - ‖x‖²) • (b × x)` -/

/-- Continuous linear map representing `fderiv ℝ (t R b) x`. -/
def tFDeriv (R : ℝ) (b x : E) : E →L[ℝ] E :=
  ((-2 : ℝ) • innerSL ℝ x).smulRight (V b x) + (R ^ 2 - ‖x‖ ^ 2) • VCLM b

@[simp]
lemma tFDeriv_apply (R : ℝ) (b x y : E) :
    tFDeriv R b x y = (-2 * ⟪x, y⟫) • V b x + (R ^ 2 - ‖x‖ ^ 2) • V b y := by
  simp [tFDeriv]

theorem hasFDerivAt_t (R : ℝ) (b x : E) :
    HasFDerivAt (t R b) (tFDeriv R b x) x := by
  unfold t
  have h1 : HasFDerivAt (fun z : E => R ^ 2 - ‖z‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (R ^ 2)
  have h2 : HasFDerivAt (V b) (VCLM b) x := hasFDerivAt_V_right b x
  refine (h1.fun_smul h2).congr_fderiv ?_
  ext y i
  simp
  ring

theorem differentiable_t (R : ℝ) (b : E) : Differentiable ℝ (t R b) :=
  fun x => (hasFDerivAt_t R b x).differentiableAt

theorem fderiv_t (R : ℝ) (b x : E) :
    fderiv ℝ (t R b) x = tFDeriv R b x :=
  (hasFDerivAt_t R b x).fderiv

theorem fderiv_t_apply (R : ℝ) (b x y : E) :
    fderiv ℝ (t R b) x y = (-2 * ⟪x, y⟫) • V b x + (R ^ 2 - ‖x‖ ^ 2) • V b y := by
  rw [fderiv_t, tFDeriv_apply]

/-- `t R b` vanishes on the boundary `‖x‖ = R`. -/
theorem t_eq_zero_of_norm_eq (R : ℝ) (b : E) {x : E} (hx : ‖x‖ = R) :
    t R b x = 0 := by
  simp [t, hx]

/-- `curl (t R b) = (10 / 3) • q R b` everywhere on `E`. -/
theorem curl_t (R : ℝ) (b x : E) :
    curl (t R b) x = (10 / 3 : ℝ) • q R b x := by
  have hnorm : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
    rw [← dotProduct_self_eq_norm_sq, dotProduct, Fin.sum_univ_three]
    ring
  unfold curl q
  simp_rw [fderiv_t_apply]
  ext j
  fin_cases j <;>
  · rw [Fin.sum_univ_three]
    simp [V, cross_apply, PiLp.inner_apply, Fin.sum_univ_three,
      EuclideanSpace.single, PiLp.single_apply]
    rw [hnorm]
    ring

/-- `t R b` is divergence-free everywhere on `E`. -/
theorem div_t (R : ℝ) (b x : E) : div (t R b) x = 0 := by
  unfold div
  simp_rw [fderiv_t_apply]
  rw [Fin.sum_univ_three]
  simp [V, cross_apply, PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
  ring

/-- `t R b` is pointwise orthogonal to `q R b` (zero self-helicity density). -/
@[simp]
theorem inner_t_q (R : ℝ) (b x : E) : ⟪t R b x, q R b x⟫ = 0 := by
  rw [t, q, real_inner_smul_left, real_inner_smul_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right,
    real_inner_comm x (V b x), inner_V_self,
    real_inner_comm b (V b x), inner_self_V]
  ring

/-- `t R b` is pointwise orthogonal to `curl (t R b)`. -/
@[simp]
theorem inner_t_curl_t (R : ℝ) (b x : E) : ⟪t R b x, curl (t R b) x⟫ = 0 := by
  rw [curl_t, real_inner_smul_right, inner_t_q, mul_zero]

/-! ### 4. Global Lipschitz continuity of `(Metric.ball 0 R).indicator (t R b)` for `R > 0` -/

/-- For `R > 0`, the open-ball indicator `(Metric.ball 0 R).indicator (t R b)` coincides globally
with `x ↦ max 0 (R² - ‖x‖²) • V b x`. -/
theorem indicator_t_eq_max {R : ℝ} (hR : 0 < R) (b x : E) :
    (Metric.ball (0 : E) R).indicator (t R b) x = max 0 (R ^ 2 - ‖x‖ ^ 2) • V b x := by
  by_cases hx : x ∈ Metric.ball (0 : E) R
  · have hnorm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hnonneg : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := by
      nlinarith [norm_nonneg x]
    simp [hx, t, max_eq_right hnonneg]
  · have hnorm : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hnonpos : R ^ 2 - ‖x‖ ^ 2 ≤ 0 := by
      nlinarith
    simp [hx, max_eq_left hnonpos]

private lemma max_rad_eq_inside {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    max 0 (R ^ 2 - ‖x‖ ^ 2) = R ^ 2 - ‖x‖ ^ 2 :=
  max_eq_right (by nlinarith [norm_nonneg x])

private lemma max_rad_eq_outside {R : ℝ} (hR : 0 < R) {x : E} (hx : R ≤ ‖x‖) :
    max 0 (R ^ 2 - ‖x‖ ^ 2) = 0 :=
  max_eq_left (by nlinarith)

private lemma norm_max_t_sub_le_inside {R : ℝ} (hR : 0 < R) (b : E) {x y : E}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖max 0 (R ^ 2 - ‖x‖ ^ 2) • V b x - max 0 (R ^ 2 - ‖y‖ ^ 2) • V b y‖ ≤
      (3 * R ^ 2 * ‖b‖) * ‖x - y‖ := by
  rw [max_rad_eq_inside hR hx, max_rad_eq_inside hR hy]
  have hdecomp :
      (R ^ 2 - ‖x‖ ^ 2) • V b x - (R ^ 2 - ‖y‖ ^ 2) • V b y =
        (‖y‖ ^ 2 - ‖x‖ ^ 2) • V b x + (R ^ 2 - ‖y‖ ^ 2) • V b (x - y) := by
    rw [V_sub_right]
    module
  rw [hdecomp]
  have htri :
      ‖(‖y‖ ^ 2 - ‖x‖ ^ 2) • V b x + (R ^ 2 - ‖y‖ ^ 2) • V b (x - y)‖ ≤
        |‖y‖ ^ 2 - ‖x‖ ^ 2| * ‖V b x‖ + |R ^ 2 - ‖y‖ ^ 2| * ‖V b (x - y)‖ := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, le_refl]
  have hdiff_sq : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * R * ‖x - y‖ := by
    have hfac : ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) := by ring
    have habs : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
      simpa [norm_sub_rev] using abs_norm_sub_norm_le y x
    have hsum_nonneg : 0 ≤ ‖y‖ + ‖x‖ := add_nonneg (norm_nonneg y) (norm_nonneg x)
    have hsum_le : ‖y‖ + ‖x‖ ≤ 2 * R := by linarith
    rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
    calc
      |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) ≤ ‖x - y‖ * (2 * R) := by
        gcongr
      _ = 2 * R * ‖x - y‖ := by ring
  have hVx : ‖V b x‖ ≤ ‖b‖ * R :=
    (norm_V_le b x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg b))
  have hterm1 : |‖y‖ ^ 2 - ‖x‖ ^ 2| * ‖V b x‖ ≤ (2 * R ^ 2 * ‖b‖) * ‖x - y‖ := by
    calc
      |‖y‖ ^ 2 - ‖x‖ ^ 2| * ‖V b x‖ ≤ (2 * R * ‖x - y‖) * (‖b‖ * R) := by
        gcongr
      _ = (2 * R ^ 2 * ‖b‖) * ‖x - y‖ := by ring
  have hry_nonneg : 0 ≤ R ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hry_le : |R ^ 2 - ‖y‖ ^ 2| ≤ R ^ 2 := by
    rw [abs_of_nonneg hry_nonneg]
    nlinarith [sq_nonneg ‖y‖]
  have hVxy : ‖V b (x - y)‖ ≤ ‖b‖ * ‖x - y‖ := norm_V_le b (x - y)
  have hterm2 : |R ^ 2 - ‖y‖ ^ 2| * ‖V b (x - y)‖ ≤ (R ^ 2 * ‖b‖) * ‖x - y‖ := by
    calc
      |R ^ 2 - ‖y‖ ^ 2| * ‖V b (x - y)‖ ≤ R ^ 2 * (‖b‖ * ‖x - y‖) := by
        gcongr
      _ = (R ^ 2 * ‖b‖) * ‖x - y‖ := by ring
  calc
    ‖(‖y‖ ^ 2 - ‖x‖ ^ 2) • V b x + (R ^ 2 - ‖y‖ ^ 2) • V b (x - y)‖
        ≤ |‖y‖ ^ 2 - ‖x‖ ^ 2| * ‖V b x‖ + |R ^ 2 - ‖y‖ ^ 2| * ‖V b (x - y)‖ := htri
    _ ≤ (2 * R ^ 2 * ‖b‖) * ‖x - y‖ + (R ^ 2 * ‖b‖) * ‖x - y‖ := add_le_add hterm1 hterm2
    _ = (3 * R ^ 2 * ‖b‖) * ‖x - y‖ := by ring

private lemma norm_max_t_sub_le_cross {R : ℝ} (hR : 0 < R) (b : E) {x y : E}
    (hx : ‖x‖ ≤ R) (hy : R ≤ ‖y‖) :
    ‖max 0 (R ^ 2 - ‖x‖ ^ 2) • V b x - max 0 (R ^ 2 - ‖y‖ ^ 2) • V b y‖ ≤
      (3 * R ^ 2 * ‖b‖) * ‖x - y‖ := by
  rw [max_rad_eq_inside hR hx, max_rad_eq_outside hR hy, zero_smul, sub_zero,
    norm_smul, Real.norm_eq_abs]
  have hrx_nonneg : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [abs_of_nonneg hrx_nonneg]
  have hsub_le : R - ‖x‖ ≤ ‖x - y‖ := by
    have h1 : R - ‖x‖ ≤ ‖y‖ - ‖x‖ := sub_le_sub_right hy ‖x‖
    have h2 : ‖y‖ - ‖x‖ ≤ |‖y‖ - ‖x‖| := le_abs_self _
    have h3 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
      simpa [norm_sub_rev] using abs_norm_sub_norm_le y x
    exact h1.trans (h2.trans h3)
  have hsum_le : R + ‖x‖ ≤ 2 * R := by linarith
  have hrad_le : R ^ 2 - ‖x‖ ^ 2 ≤ 2 * R * ‖x - y‖ := by
    have hfac : R ^ 2 - ‖x‖ ^ 2 = (R - ‖x‖) * (R + ‖x‖) := by ring
    have hsub_nonneg : 0 ≤ R - ‖x‖ := sub_nonneg.mpr hx
    have hsum_nonneg : 0 ≤ R + ‖x‖ := add_nonneg hR.le (norm_nonneg x)
    rw [hfac]
    calc
      (R - ‖x‖) * (R + ‖x‖) ≤ ‖x - y‖ * (2 * R) := by
        gcongr
      _ = 2 * R * ‖x - y‖ := by ring
  have hVx : ‖V b x‖ ≤ ‖b‖ * R :=
    (norm_V_le b x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg b))
  calc
    (R ^ 2 - ‖x‖ ^ 2) * ‖V b x‖ ≤ (2 * R * ‖x - y‖) * (‖b‖ * R) := by
      gcongr
    _ = (2 * R ^ 2 * ‖b‖) * ‖x - y‖ := by ring
    _ ≤ (3 * R ^ 2 * ‖b‖) * ‖x - y‖ := by
      gcongr
      norm_num

/-- Global norm-difference Lipschitz estimate for `(Metric.ball 0 R).indicator (t R b)` (`R > 0`),
established via `max 0` and splitting across the boundary `‖z‖ = R`. -/
theorem norm_indicator_t_sub_le {R : ℝ} (hR : 0 < R) (b x y : E) :
    ‖(Metric.ball (0 : E) R).indicator (t R b) x -
        (Metric.ball (0 : E) R).indicator (t R b) y‖ ≤
      (3 * R ^ 2 * ‖b‖) * ‖x - y‖ := by
  rw [indicator_t_eq_max hR b x, indicator_t_eq_max hR b y]
  rcases le_total ‖x‖ R with hx | hx <;> rcases le_total ‖y‖ R with hy | hy
  · exact norm_max_t_sub_le_inside hR b hx hy
  · exact norm_max_t_sub_le_cross hR b hx hy
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact norm_max_t_sub_le_cross hR b hy hx
  · simp only [max_rad_eq_outside hR hx, max_rad_eq_outside hR hy, zero_smul, sub_self, norm_zero]
    positivity

/-- `(Metric.ball 0 R).indicator (t R b)` is globally Lipschitz on `E` for `R > 0`
with constant `Real.toNNReal (3 * R ^ 2 * ‖b‖)`. -/
theorem lipschitzWith_indicator_t {R : ℝ} (hR : 0 < R) (b : E) :
    LipschitzWith (Real.toNNReal (3 * R ^ 2 * ‖b‖))
      ((Metric.ball (0 : E) R).indicator (t R b)) := by
  refine LipschitzWith.of_dist_le' fun x y => ?_
  simpa only [dist_eq_norm] using norm_indicator_t_sub_le hR b x y

/-- Global Lipschitz continuity of `(Metric.ball 0 R).indicator (t R b)` for `R > 0`
in existential form. -/
theorem exists_lipschitzWith_indicator_t {R : ℝ} (hR : 0 < R) (b : E) :
    ∃ K : NNReal, LipschitzWith K ((Metric.ball (0 : E) R).indicator (t R b)) :=
  ⟨Real.toNNReal (3 * R ^ 2 * ‖b‖), lipschitzWith_indicator_t hR b⟩

/-- Global continuity of `(Metric.ball 0 R).indicator (t R b)` for `R > 0`. -/
theorem continuous_indicator_t {R : ℝ} (hR : 0 < R) (b : E) :
    Continuous ((Metric.ball (0 : E) R).indicator (t R b)) :=
  (lipschitzWith_indicator_t hR b).continuous

end Vortex.Swirl

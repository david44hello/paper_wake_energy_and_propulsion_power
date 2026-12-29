-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Flux
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-- Weakly free of curl and divergence on an open set. -/
structure WeakHarmonic (h : X → X) (U : Set X) : Prop where
  curl : ∀ A : X → X, ContDiff ℝ ∞ A → HasCompactSupport A → tsupport A ⊆ U →
    ∫ x, ⟪h x, Vortex.curl A x⟫_ℝ = 0
  div : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x, ⟪h x, grad φ x⟫_ℝ = 0

/-- The scaled standard bump, of integral one. -/
def bump (s : ℝ) (x : X) : ℝ :=
  s⁻¹ ^ 3 * (∫ y : X, Real.smoothTransition (2 - 2 * ‖y‖ ^ 2))⁻¹ *
    Real.smoothTransition (2 - 2 * ‖s⁻¹ • x‖ ^ 2)

open Metric Vortex.CurlTests

private def radialProfile (v : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * v)

private def bumpMass : ℝ :=
  ∫ y : X, Real.smoothTransition (2 - 2 * ‖y‖ ^ 2)

private lemma profile_smooth : ContDiff ℝ ∞ radialProfile := by
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold radialProfile
  exact ht.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

private lemma bump_formula (r : ℝ) (z : X) :
    bump r z = r⁻¹ ^ 3 * bumpMass⁻¹ *
      radialProfile (r⁻¹ ^ 2 * ‖z‖ ^ 2) := by
  simp only [bump, bumpMass, radialProfile, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]

private lemma bump_smooth (r : ℝ) (c : X) :
    ContDiff ℝ ∞ (fun x : X => bump r (x - c)) := by
  have hq : ContDiff ℝ ∞ (fun x : X => ‖x - c‖ ^ 2) := by
    have hs : ContDiff ℝ ∞ (fun x : X => x - c) :=
      contDiff_id.sub contDiff_const
    simp only [← real_inner_self_eq_norm_sq]
    exact ((innerSL ℝ (E := X)).contDiff.comp hs).clm_apply hs
  simp only [bump_formula]
  exact contDiff_const.mul (profile_smooth.comp (contDiff_const.mul hq))

private lemma bump_zero {r : ℝ} (hr : 0 < r) {z : X} (hz : r ≤ ‖z‖) :
    bump r z = 0 := by
  have h : 1 ≤ ‖r⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_eq_div]
    exact (one_le_div hr).mpr hz
  have he : 2 - 2 * ‖r⁻¹ • z‖ ^ 2 ≤ 0 := by
    nlinarith
  unfold bump
  rw [Real.smoothTransition.zero_of_nonpos he, mul_zero]

private lemma bump_zero_outside {r : ℝ} (hr : 0 < r) {c x : X}
    (hx : x ∉ closedBall c r) : bump r (x - c) = 0 := by
  apply bump_zero hr
  rw [← dist_eq_norm]
  exact (lt_of_not_ge (fun h => hx (mem_closedBall.mpr h))).le

private lemma support_inside {E : Type*} [Zero E] {f : X → E}
    {c : X} {r : ℝ} (hf : ∀ x, x ∉ closedBall c r → f x = 0) :
    tsupport f ⊆ closedBall c r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra h
  exact hx (hf x h)

private lemma compact_inside {E : Type*} [Zero E] {f : X → E}
    {c : X} {r : ℝ} (hf : tsupport f ⊆ closedBall c r) :
    HasCompactSupport f := by
  exact (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport _) hf

private lemma bump_compact {r : ℝ} (hr : 0 < r) (c : X) :
    HasCompactSupport (fun x : X => bump r (x - c)) := by
  exact compact_inside (support_inside (fun _ hx => bump_zero_outside hr hx))

private lemma bump_integrable {r : ℝ} (hr : 0 < r) (c : X) :
    Integrable (fun x : X => bump r (x - c)) volume := by
  exact (bump_smooth r c).continuous.integrable_of_hasCompactSupport
    (bump_compact hr c)

private lemma bumpMass_pos : 0 < bumpMass := by
  let f : X → ℝ := fun x => Real.smoothTransition (2 - 2 * ‖x‖ ^ 2)
  have hcont : Continuous f := by
    change Continuous (fun x : X => radialProfile (‖x‖ ^ 2))
    exact profile_smooth.continuous.comp (continuous_norm.pow 2)
  have hcomp : HasCompactSupport f := by
    apply compact_inside (c := (0 : X)) (r := 1)
    apply support_inside
    intro x hx
    have h : 1 < ‖x‖ := by
      simpa [mem_closedBall] using hx
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hn : ∀ x, 0 ≤ f x := fun x => Real.smoothTransition.nonneg _
  have hsub : ball (0 : X) (1 / 2) ⊆ Function.support f := by
    intro x hx
    have h : ‖x‖ < 1 / 2 := by simpa [mem_ball] using hx
    have he : 1 ≤ 2 - 2 * ‖x‖ ^ 2 := by
      nlinarith [norm_nonneg x]
    show f x ≠ 0
    simp [f, Real.smoothTransition.one_of_one_le he]
  change 0 < ∫ x, f x
  rw [integral_pos_iff_support_of_nonneg hn
    (hcont.integrable_of_hasCompactSupport hcomp)]
  exact lt_of_lt_of_le
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by norm_num)⟩)
    (measure_mono hsub)

private lemma bump_nonneg {r : ℝ} (hr : 0 < r) (z : X) :
    0 ≤ bump r z := by
  rw [bump_formula]
  have hm := bumpMass_pos
  exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)

private lemma bump_le {r : ℝ} (hr : 0 < r) (z : X) :
    bump r z ≤ r⁻¹ ^ 3 * bumpMass⁻¹ := by
  rw [bump_formula]
  have hm := bumpMass_pos
  exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)

private lemma integrable_dominated_compact
    {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {h : X → X} (hh : LocallyIntegrable h volume)
    {K : Set X} (hK : IsCompact K) {g : X → G} (hg : Continuous g)
    (hz : ∀ x, x ∉ K → g x = 0)
    {f : X → E} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ x, ‖f x‖ ≤ ‖g x‖ * ‖h x‖) :
    Integrable f volume := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hi : Integrable (K.indicator (fun x => M * ‖h x‖)) volume := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact (hh.integrableOn_isCompact hK).norm.const_mul M
  refine hi.mono' hf (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    exact (hb x).trans (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))
  · rw [Set.indicator_of_notMem hx]
    simpa [hz x hx] using hb x

private lemma integrable_bump_smul {h : X → X}
    (hh : LocallyIntegrable h volume) {r : ℝ} (hr : 0 < r) (c : X) :
    Integrable (fun x => bump r (x - c) • h x) volume := by
  have hc := (bump_smooth r c).continuous
  exact integrable_dominated_compact hh (isCompact_closedBall c r) hc
    (fun _ hx => bump_zero_outside hr hx)
    (hc.aestronglyMeasurable.smul hh.aestronglyMeasurable)
    (fun x => le_of_eq (norm_smul _ _))

private lemma integrable_test_inner {h : X → X}
    (hh : LocallyIntegrable h volume) {g : X → X}
    (hg : Continuous g) {c : X} {r : ℝ}
    (hz : ∀ x, x ∉ closedBall c r → g x = 0) :
    Integrable (fun x => ⟪h x, g x⟫_ℝ) volume := by
  refine integrable_dominated_compact hh (isCompact_closedBall c r) hg hz
    (hh.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  intro x
  rw [mul_comm]
  exact norm_inner_le_norm _ _

private def radialCoeff (u : ℝ) (z : X) : ℝ :=
  u ^ 3 * bumpMass⁻¹ * deriv radialProfile (u ^ 2 * ‖z‖ ^ 2) * (2 * u ^ 2)

private def scaleRate (u : ℝ) (z : X) : ℝ :=
  -u * (3 * (u ^ 3 * bumpMass⁻¹ * radialProfile (u ^ 2 * ‖z‖ ^ 2)) +
    radialCoeff u z * ‖z‖ ^ 2)

private lemma rate_formula (r : ℝ) (z : X) :
    scaleRate r⁻¹ z =
      -r⁻¹ * (3 * bump r z + radialCoeff r⁻¹ z * ‖z‖ ^ 2) := by
  rw [bump_formula]
  rfl

private lemma coeff_continuous :
    Continuous (fun p : ℝ × X => radialCoeff p.1 p.2) := by
  have hd : Continuous (deriv radialProfile) :=
    profile_smooth.continuous_deriv (by simp)
  unfold radialCoeff
  fun_prop

private lemma rate_continuous :
    Continuous (fun p : ℝ × X => scaleRate p.1 p.2) := by
  have hp := profile_smooth.continuous
  have hd : Continuous (deriv radialProfile) :=
    profile_smooth.continuous_deriv (by simp)
  unfold scaleRate radialCoeff
  fun_prop

private lemma bump_time_deriv {r : ℝ} (hr : 0 < r) (z : X) :
    HasDerivAt (fun t : ℝ => bump t z) (scaleRate r⁻¹ z) r := by
  have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-(r⁻¹ ^ 2)) r := by
    convert (hasDerivAt_id' r).inv hr.ne' using 1
    simp [div_eq_mul_inv, inv_pow]
  have hp := (profile_smooth.differentiable (by simp)
    (r⁻¹ ^ 2 * ‖z‖ ^ 2)).hasDerivAt
  have hq := (hi.pow 2).mul_const (‖z‖ ^ 2)
  have hd := ((hi.pow 3).mul_const bumpMass⁻¹).mul (hp.comp r hq)
  simp only [bump_formula]
  unfold scaleRate radialCoeff
  convert hd using 1 <;> (try funext t) <;>
    simp [Function.comp_def]; ring

private lemma bump_space_deriv (r : ℝ) (c x v : X) :
    fderiv ℝ (fun y : X => bump r (y - c)) x v =
      radialCoeff r⁻¹ (x - c) * ⟪x - c, v⟫_ℝ := by
  let L : ℝ → X := fun t => x + t • v
  have hL0 : L 0 = x := by simp [L]
  have hL : HasDerivAt L v 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const v)
    simp only [one_smul, zero_add] at hd
    exact hd
  have hb := ((bump_smooth r c).differentiable (by simp) (L 0)).hasFDerivAt
  have hd := hb.comp_hasDerivAt (0 : ℝ) hL
  rw [hL0] at hd
  apply hd.unique
  have he (t : ℝ) :
      ‖L t - c‖ ^ 2 = ‖x - c‖ ^ 2 + t * (2 * ⟪x - c, v⟫_ℝ) +
        (t * t) * ‖v‖ ^ 2 := by
    rw [show L t - c = x - c + t • v by unfold L; abel]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm v (x - c)]
    ring
  have hn : HasDerivAt (fun t : ℝ => ‖L t - c‖ ^ 2)
      (2 * ⟪x - c, v⟫_ℝ) 0 := by
    simp only [he]
    have ht := hasDerivAt_id' (0 : ℝ)
    have hh := ((hasDerivAt_const (0 : ℝ) (‖x - c‖ ^ 2)).add
      (ht.mul_const (2 * ⟪x - c, v⟫_ℝ))).add
      ((ht.mul ht).mul_const (‖v‖ ^ 2))
    simp only [one_mul, mul_zero, zero_mul, add_zero, zero_add] at hh
    exact hh
  have hq := hn.const_mul (r⁻¹ ^ 2)
  have hp := (profile_smooth.differentiable (by simp)
    (r⁻¹ ^ 2 * ‖L 0 - c‖ ^ 2)).hasDerivAt
  have hf := (hp.comp (0 : ℝ) hq).const_mul (r⁻¹ ^ 3 * bumpMass⁻¹)
  simp only [Function.comp_def, bump_formula]
  convert hf using 1 <;> (try rfl)
  simp [hL0, radialCoeff]; ring

private lemma rate_zero_outside {r : ℝ} (hr : 0 < r) {z : X}
    (hz : r < ‖z‖) : scaleRate r⁻¹ z = 0 := by
  have he : (fun t : ℝ => bump t z) =ᶠ[𝓝 r] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hr hz] with t ht
    exact bump_zero ht.1 ht.2.le
  exact (bump_time_deriv hr z).unique
    ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq he)

private lemma inner_three (a b : X) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, Axis]; ring

private lemma inner_unit (a : X) (i : Axis) :
    ⟪a, unitVec i⟫_ℝ = a i := by
  fin_cases i <;> simp [inner_three, unit_coord]

private lemma radial_vector_identity (e z : X) (b a : ℝ) :
    (b • e + (a * ⟪e, z⟫_ℝ) • z) +
      (∑ i : Axis, cross (unitVec i)
        (b • cross e (unitVec i) + (a * z i) • cross e z)) =
      (3 * b + a * ‖z‖ ^ 2) • e := by
  rw [← real_inner_self_eq_norm_sq, inner_three, inner_three]
  simp only [Axis, Fin.sum_univ_three]
  apply ext3 <;>
    norm_num [cross0, cross1, cross2, unit_coord] <;> ring

private def radialScalarTest (r : ℝ) (c e x : X) : ℝ :=
  bump r (x - c) * ⟪e, x - c⟫_ℝ

private def radialCurlTest (r : ℝ) (c e x : X) : X :=
  bump r (x - c) • cross e (x - c)

private lemma scalarTest_smooth (r : ℝ) (c e : X) :
    ContDiff ℝ ∞ (radialScalarTest r c e) := by
  unfold radialScalarTest
  exact (bump_smooth r c).mul
    ((innerSL ℝ e).contDiff.comp (contDiff_id.sub contDiff_const))

private lemma curlTest_smooth (r : ℝ) (c e : X) :
    ContDiff ℝ ∞ (radialCurlTest r c e) := by
  unfold radialCurlTest
  simp only [← crossB_apply]
  exact (bump_smooth r c).smul
    ((crossB e).contDiff.comp (contDiff_id.sub contDiff_const))

private lemma grad_scalarTest (r : ℝ) (c e x : X) :
    grad (radialScalarTest r c e) x =
      bump r (x - c) • e +
        (radialCoeff r⁻¹ (x - c) * ⟪e, x - c⟫_ℝ) • (x - c) := by
  have hb := ((bump_smooth r c).differentiable (by simp) x).hasFDerivAt
  have he := (innerSL ℝ e).hasFDerivAt.comp x (shift_deriv c x)
  have hd := hb.mul he
  have hf (v : X) :
      fderiv ℝ (radialScalarTest r c e) x v =
        bump r (x - c) * ⟪e, v⟫_ℝ +
          (radialCoeff r⁻¹ (x - c) * ⟪x - c, v⟫_ℝ) * ⟪e, x - c⟫_ℝ := by
    unfold radialScalarTest
    refine (congrArg (fun T : X →L[ℝ] ℝ => T v) hd.fderiv).trans ?_
    simp [bump_space_deriv]; ring
  apply ext3 <;> simp [grad, hf, inner_unit] <;> ring

private lemma curl_curlTest (r : ℝ) (c e x : X) :
    Vortex.curl (radialCurlTest r c e) x =
      ∑ i : Axis, cross (unitVec i)
        (bump r (x - c) • cross e (unitVec i) +
          (radialCoeff r⁻¹ (x - c) * (x - c) i) • cross e (x - c)) := by
  have hb := ((bump_smooth r c).differentiable (by simp) x).hasFDerivAt
  have hd := hb.smul (linear_deriv e c x)
  unfold Vortex.curl
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold radialCurlTest
  refine (congrArg (fun T : X →L[ℝ] X => T (unitVec i)) hd.fderiv).trans ?_
  simp [ContinuousLinearMap.smulRight_apply, bump_space_deriv,
    inner_unit, crossB_apply]

private lemma radial_test_identity (r : ℝ) (c e x : X) :
    grad (radialScalarTest r c e) x + Vortex.curl (radialCurlTest r c e) x =
      (3 * bump r (x - c) + radialCoeff r⁻¹ (x - c) * ‖x - c‖ ^ 2) • e := by
  rw [grad_scalarTest, curl_curlTest]
  exact radial_vector_identity e (x - c) _ _

private lemma weak_rate_integral {h : X → X} {U : Set X}
    (hh : LocallyIntegrable h volume) (hw : WeakHarmonic h U)
    {r : ℝ} (hr : 0 < r) {c : X} (hU : closedBall c r ⊆ U)
    (hi : Integrable (fun x => scaleRate r⁻¹ (x - c) • h x) volume) :
    ∫ x, scaleRate r⁻¹ (x - c) • h x = 0 := by
  let q := ∫ x, scaleRate r⁻¹ (x - c) • h x
  suffices hq : ∀ e : X, ⟪e, q⟫_ℝ = 0 from inner_self_eq_zero.mp (hq q)
  intro e
  let φ := radialScalarTest r c e
  let A := radialCurlTest r c e
  have hφ : ContDiff ℝ ∞ φ := scalarTest_smooth r c e
  have hA : ContDiff ℝ ∞ A := curlTest_smooth r c e
  have hsφ : tsupport φ ⊆ closedBall c r := by
    apply support_inside
    intro x hx
    simp [φ, radialScalarTest, bump_zero_outside hr hx]
  have hsA : tsupport A ⊆ closedBall c r := by
    apply support_inside
    intro x hx
    simp [A, radialCurlTest, bump_zero_outside hr hx]
  have hg : Continuous (grad φ) := by
    have hc : Continuous (fun x : X => radialCoeff r⁻¹ (x - c)) :=
      coeff_continuous.comp
        (continuous_const.prodMk (continuous_id.sub continuous_const))
    have hb := (bump_smooth r c).continuous
    change Continuous (fun x => grad (radialScalarTest r c e) x)
    simp only [grad_scalarTest]
    fun_prop
  have ha : Continuous (Vortex.curl A) := by
    have hd := hA.continuous_fderiv (by simp)
    unfold Vortex.curl
    simp only [← crossB_apply]
    fun_prop
  have hig : Integrable (fun x => ⟪h x, grad φ x⟫_ℝ) volume := by
    apply integrable_test_inner hh hg (c := c) (r := r)
    intro x hx
    have hn : x ∉ tsupport φ := fun hmem => hx (hsφ hmem)
    simp [grad, fderiv_of_notMem_tsupport ℝ hn]; rfl
  have hia : Integrable (fun x => ⟪h x, Vortex.curl A x⟫_ℝ) volume := by
    apply integrable_test_inner hh ha (c := c) (r := r)
    intro x hx
    have hn : x ∉ tsupport A := fun hmem => hx (hsA hmem)
    simp [Vortex.curl, fderiv_of_notMem_tsupport ℝ hn, cross]
  have hdiv := hw.div φ hφ (compact_inside hsφ) (hsφ.trans hU)
  have hcurl := hw.curl A hA (compact_inside hsA) (hsA.trans hU)
  change (innerSL ℝ e) (∫ x, scaleRate r⁻¹ (x - c) • h x) = 0
  rw [← (innerSL ℝ e).integral_comp_comm hi]
  calc
    _ = ∫ x, -r⁻¹ *
        (⟪h x, grad φ x⟫_ℝ + ⟪h x, Vortex.curl A x⟫_ℝ) := by
      apply integral_congr_ae
      filter_upwards with x
      change ⟪e, scaleRate r⁻¹ (x - c) • h x⟫_ℝ = _
      rw [← inner_add_right]
      change _ = -r⁻¹ * ⟪h x, grad (radialScalarTest r c e) x +
        Vortex.curl (radialCurlTest r c e) x⟫_ℝ
      rw [radial_test_identity, rate_formula, real_inner_smul_right,
        real_inner_smul_right, real_inner_comm e (h x)]
      ring
    _ = 0 := by
      rw [integral_const_mul, integral_add hig hia, hdiv, hcurl]
      ring

private lemma bump_integral_deriv {h : X → X} {U : Set X}
    (hh : LocallyIntegrable h volume) (hw : WeakHarmonic h U)
    {r : ℝ} (hr : 0 < r) {c : X} (hU : closedBall c r ⊆ U) :
    HasDerivAt (fun t : ℝ => ∫ x, bump t (x - c) • h x) 0 r := by
  let I := Set.Icc (r / 2) (2 * r)
  let K := closedBall c (2 * r)
  let F : ℝ → X → X := fun t x => bump t (x - c) • h x
  let D : ℝ → X → X := fun t x => scaleRate t⁻¹ (x - c) • h x
  have hn : I ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have hpos (t : ℝ) (ht : t ∈ I) : 0 < t := by
    have := ht.1
    linarith
  have hK : IsCompact K := isCompact_closedBall _ _
  have hc : ContinuousOn
      (fun p : ℝ × X => scaleRate p.1⁻¹ (p.2 - c)) (I ×ˢ K) := by
    have hi : ContinuousOn (fun p : ℝ × X => p.1⁻¹) (I ×ˢ K) :=
      continuous_fst.continuousOn.inv₀ (fun p hp => (hpos p.1 hp.1).ne')
    exact rate_continuous.comp_continuousOn
      (hi.prodMk (continuous_snd.sub continuous_const).continuousOn)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  let bound := K.indicator (fun x => M * ‖h x‖)
  have hb : Integrable bound volume := by
    unfold bound
    rw [integrable_indicator_iff hK.measurableSet]
    exact (hh.integrableOn_isCompact hK).norm.const_mul M
  have hm : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (F t) volume := by
    filter_upwards [hn] with t ht
    exact (integrable_bump_smul hh (hpos t ht) c).aestronglyMeasurable
  have hdm : AEStronglyMeasurable (D r) volume := by
    have hcont : Continuous (fun x : X => scaleRate r⁻¹ (x - c)) :=
      rate_continuous.comp
        (continuous_const.prodMk (continuous_id.sub continuous_const))
    exact hcont.aestronglyMeasurable.smul hh.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ t ∈ I, ‖D t x‖ ≤ bound x := by
    filter_upwards with x t ht
    by_cases hx : x ∈ K
    · unfold D bound
      rw [Set.indicator_of_mem hx, norm_smul]
      exact mul_le_mul_of_nonneg_right (hM (t, x) ⟨ht, hx⟩) (norm_nonneg _)
    · have hx' : 2 * r < ‖x - c‖ := by
        simpa [K, mem_closedBall, dist_eq_norm] using hx
      have hz := rate_zero_outside (hpos t ht) (lt_of_le_of_lt ht.2 hx')
      simp [D, bound, hx, hz]
  have hd : ∀ᵐ x ∂volume, ∀ t ∈ I, HasDerivAt (fun u => F u x) (D t x) t := by
    filter_upwards with x t ht
    exact (bump_time_deriv (hpos t ht) (x - c)).smul_const (h x)
  obtain ⟨hi, hd'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := bound) hn hm
    (integrable_bump_smul hh hr c) hdm hbound hb hd
  have hz : (∫ x, D r x) = 0 := weak_rate_integral hh hw hr hU hi
  rw [hz] at hd'
  exact hd'

/-- The averages of a weakly harmonic field against the bump do not depend on the scale. -/
theorem bump_scale {h : X → X} {U : Set X} (hh : LocallyIntegrable h volume)
    (hw : WeakHarmonic h U) {c : X} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hU : Metric.closedBall c t ⊆ U) :
    ∫ x, bump s (x - c) • h x = ∫ x, bump t (x - c) • h x := by
  rcases eq_or_lt_of_le hst with he | hlt
  · rw [he]
  let Φ : ℝ → X := fun r => ∫ x, bump r (x - c) • h x
  have hd (r : ℝ) (hr : r ∈ Set.Icc s t) : HasDerivAt Φ 0 r := by
    exact bump_integral_deriv hh hw (hs.trans_le hr.1)
      ((closedBall_subset_closedBall hr.2).trans hU)
  have he (e : X) : ⟪e, Φ s⟫_ℝ = ⟪e, Φ t⟫_ℝ := by
    let g : ℝ → ℝ := fun r => (innerSL ℝ e) (Φ r)
    have hg (r : ℝ) (hr : r ∈ Set.Icc s t) : HasDerivAt g 0 r := by
      have hcomp := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt r (hd r hr)
      simpa [g, Function.comp_def] using hcomp
    have hcont : ContinuousOn g (Set.Icc s t) :=
      fun r hr => (hg r hr).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Set.Ioo s t) :=
      fun r hr => (hg r ⟨hr.1.le, hr.2.le⟩).differentiableAt.differentiableWithinAt
    obtain ⟨r, hr, hder⟩ := exists_deriv_eq_slope g hlt hcont hdiff
    rw [(hg r ⟨hr.1.le, hr.2.le⟩).deriv] at hder
    have hz : g t - g s = 0 :=
      (div_eq_zero_iff.mp hder.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    exact (sub_eq_zero.mp hz).symm
  change Φ s = Φ t
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [inner_sub_right, he, sub_self]

private lemma scaled_integral (f : X → ℝ) {r : ℝ} (hr : 0 < r) (c : X) :
    (∫ x : X, f (r⁻¹ • (x - c))) = r ^ 3 * ∫ x, f x := by
  have hshift := integral_add_right_eq_self
    (μ := (volume : Measure X)) (fun x : X => f (r⁻¹ • x)) (-c)
  simp only [← sub_eq_add_neg] at hshift
  rw [hshift, Measure.integral_comp_smul]
  simp [X, Axis, inv_pow, abs_of_pos (pow_pos hr 3)]

private lemma bump_integral_one {r : ℝ} (hr : 0 < r) (c : X) :
    (∫ x : X, bump r (x - c)) = 1 := by
  let f : X → ℝ := fun z => Real.smoothTransition (2 - 2 * ‖z‖ ^ 2)
  change (∫ x : X, r⁻¹ ^ 3 * bumpMass⁻¹ * f (r⁻¹ • (x - c))) = 1
  rw [integral_const_mul, scaled_integral f hr c]
  change r⁻¹ ^ 3 * bumpMass⁻¹ * (r ^ 3 * bumpMass) = 1
  have hm := bumpMass_pos.ne'
  field_simp

private def unitVolume : ℝ :=
  (volume : Measure X).real (closedBall (0 : X) 1)

private lemma unitVolume_pos : 0 < unitVolume := by
  have hp : 0 < (volume : Measure X) (closedBall (0 : X) 1) :=
    lt_of_lt_of_le
      (isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by norm_num : (0 : ℝ) < 1)⟩)
      (measure_mono ball_subset_closedBall)
  exact ENNReal.toReal_pos hp.ne' (isCompact_closedBall _ _).measure_lt_top.ne

private lemma closedBall_volume {r : ℝ} (hr : 0 < r) (c : X) :
    (volume : Measure X).real (closedBall c r) = r ^ 3 * unitVolume := by
  let f : X → ℝ := (closedBall (0 : X) 1).indicator (fun _ => 1)
  have he : (fun x : X => f (r⁻¹ • (x - c))) =
      (closedBall c r).indicator (fun _ => (1 : ℝ)) := by
    funext x
    have hmem : r⁻¹ • (x - c) ∈ closedBall (0 : X) 1 ↔ x ∈ closedBall c r := by
      rw [mem_closedBall, mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div,
        div_le_iff₀ hr, one_mul, dist_eq_norm]
    by_cases hx : x ∈ closedBall c r
    · simp [f, hx, hmem.mpr hx]
    · simp [f, hx, mt hmem.mp hx]
  have hi := scaled_integral f hr c
  rw [he] at hi
  simpa [f, unitVolume, integral_indicator measurableSet_closedBall,
    setIntegral_const] using hi

private lemma norm_bump_integral_le {f : X → X} {r : ℝ} (hr : 0 < r)
    (y : X) (hf : IntegrableOn f (closedBall y r) volume) :
    ‖∫ x, bump r (x - y) • f x‖ ≤
      r⁻¹ ^ 3 * bumpMass⁻¹ * ∫ x in closedBall y r, ‖f x‖ := by
  let g : X → X := fun x => bump r (x - y) • f x
  have he : (closedBall y r).indicator g = g := by
    funext x
    by_cases hx : x ∈ closedBall y r
    · exact Set.indicator_of_mem hx _
    · simp [g, hx, bump_zero_outside hr hx]
  have hi : (∫ x, g x) = ∫ x in closedBall y r, g x := by
    rw [← integral_indicator measurableSet_closedBall, he]
  change ‖∫ x, g x‖ ≤ _
  rw [hi, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul _)
  filter_upwards with x
  unfold g
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg hr _)]
  exact mul_le_mul_of_nonneg_right (bump_le hr _) (norm_nonneg _)

private lemma bump_difference {h : X → X} (hh : LocallyIntegrable h volume)
    {r : ℝ} (hr : 0 < r) (y : X) :
    (∫ x, bump r (x - y) • h x) - h y =
      ∫ x, bump r (x - y) • (h x - h y) := by
  have hi := integrable_bump_smul hh hr y
  have hj := (bump_integrable hr y).smul_const (h y)
  simp only [smul_sub]
  rw [integral_sub hi hj, integral_smul_const, bump_integral_one hr y, one_smul]

private lemma bump_error_le {h : X → X} (hh : LocallyIntegrable h volume)
    {r : ℝ} (hr : 0 < r) (y : X) :
    ‖(∫ x, bump r (x - y) • h x) - h y‖ ≤
      (unitVolume * bumpMass⁻¹) *
        (⨍ x in closedBall y r, ‖h x - h y‖) := by
  have hi : IntegrableOn (fun x => h x - h y) (closedBall y r) volume :=
    (hh.integrableOn_isCompact (isCompact_closedBall y r)).sub
      (continuous_const.continuousOn.integrableOn_compact
        (isCompact_closedBall y r))
  rw [bump_difference hh hr y]
  apply (norm_bump_integral_le hr y hi).trans
  rw [setAverage_eq, smul_eq_mul, closedBall_volume hr y]
  have hv := unitVolume_pos.ne'
  have hm := bumpMass_pos.ne'
  apply le_of_eq
  field_simp

private lemma ae_average_error {h : X → X} (hh : LocallyIntegrable h volume) :
    ∀ᵐ y ∂volume, Tendsto
      (fun r : ℝ => ⨍ x in closedBall y r, ‖h x - h y‖)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure X)) (K := 1) hh] with y hy
  exact hy (w := fun _ : ℝ => y) (δ := fun r : ℝ => r) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    simp [hr'.le])

private lemma ae_bump_limit {h : X → X} (hh : LocallyIntegrable h volume) :
    ∀ᵐ y ∂volume, Tendsto
      (fun r : ℝ => ∫ x, bump r (x - y) • h x)
      (𝓝[>] 0) (𝓝 (h y)) := by
  filter_upwards [ae_average_error hh] with y hy
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := hy.const_mul (unitVolume * bumpMass⁻¹)
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact bump_error_le hh hr y

private lemma small_closedBall_subset {c y : X} {s : ℝ}
    (hs : 0 < s) (hy : y ∈ ball c (s / 2)) :
    closedBall y (s / 4) ⊆ ball c s := by
  intro x hx
  rw [mem_ball] at hy ⊢
  rw [mem_closedBall] at hx
  exact lt_of_le_of_lt (dist_triangle x y c) (by linarith)

/-- Inside a ball where it is weakly harmonic, a field equals its bump average almost
everywhere. -/
theorem weakHarmonic_ae {h : X → X} {c : X} {s : ℝ} (hs : 0 < s)
    (hh : LocallyIntegrable h volume) (hw : WeakHarmonic h (Metric.ball c s)) :
    ∀ᵐ y ∂volume, y ∈ Metric.ball c (s / 2) →
      h y = ∫ x, bump (s / 4) (x - y) • h x := by
  filter_upwards [ae_bump_limit hh] with y hy hym
  have hsub := small_closedBall_subset hs hym
  have he : (fun t : ℝ => ∫ x, bump t (x - y) • h x) =ᶠ[𝓝[>] 0]
      (fun _ => ∫ x, bump (s / 4) (x - y) • h x) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < s / 4 by positivity))]
      with t ht ht'
    exact bump_scale hh hw ht (le_of_lt ht') hsub
  exact tendsto_nhds_unique hy (tendsto_const_nhds.congr' he.symm)

private lemma closedBall_subset_large_ball (y : X) {r : ℝ}
    (hr : ‖y‖ + 1 ≤ r) :
    closedBall y r ⊆ ball (0 : X) (2 * r) := by
  intro x hx
  rw [mem_closedBall] at hx
  rw [mem_ball]
  have hy : dist y 0 = ‖y‖ := dist_zero_right y
  exact lt_of_le_of_lt (dist_triangle x y 0) (by linarith)

private lemma energy_on_closedBall {h : X → X} {C : ℝ}
    (h2 : ∀ R : ℝ, 1 ≤ R → MemLp h 2 (volume.restrict (ball 0 R)) ∧
      ∫ x in ball 0 R, ‖h x‖ ^ 2 ≤ C * R)
    (y : X) {r : ℝ} (hr : ‖y‖ + 1 ≤ r) :
    IntegrableOn (fun x => ‖h x‖ ^ 2) (closedBall y r) volume ∧
      ∫ x in closedBall y r, ‖h x‖ ^ 2 ≤ C * (2 * r) := by
  have hsub := closedBall_subset_large_ball y hr
  obtain ⟨hm, hb⟩ := h2 (2 * r) (by linarith [norm_nonneg y])
  have hi : IntegrableOn (fun x => ‖h x‖ ^ 2) (ball 0 (2 * r)) volume :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  refine ⟨hi.mono_set hsub, le_trans ?_ hb⟩
  exact setIntegral_mono_set hi (Eventually.of_forall (fun x => sq_nonneg _))
    (Eventually.of_forall (fun _ hx => hsub hx))

private lemma young_norm_bound {r : ℝ} (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) :
    a ≤ r⁻¹ + r * a ^ 2 := by
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [mul_add, mul_inv_cancel₀ hr.ne']
  nlinarith [sq_nonneg (r * a - 1), mul_nonneg hr.le ha]

private lemma integral_norm_growth {h : X → X}
    (hh : LocallyIntegrable h volume) {C : ℝ}
    (h2 : ∀ R : ℝ, 1 ≤ R → MemLp h 2 (volume.restrict (ball 0 R)) ∧
      ∫ x in ball 0 R, ‖h x‖ ^ 2 ≤ C * R)
    (y : X) {r : ℝ} (hr : ‖y‖ + 1 ≤ r) :
    (∫ x in closedBall y r, ‖h x‖) ≤
      r ^ 3 * unitVolume * r⁻¹ + r * (C * (2 * r)) := by
  have hr' : 0 < r := by linarith [norm_nonneg y]
  obtain ⟨hi, hb⟩ := energy_on_closedBall h2 y hr
  have hc : IntegrableOn (fun _ : X => r⁻¹) (closedBall y r) volume :=
    continuous_const.continuousOn.integrableOn_compact
      (isCompact_closedBall y r)
  have hh' := (hh.integrableOn_isCompact (isCompact_closedBall y r)).norm
  calc
    _ ≤ ∫ x in closedBall y r, (r⁻¹ + r * ‖h x‖ ^ 2) := by
      apply integral_mono hh' (hc.add (hi.const_mul r))
      intro x
      exact young_norm_bound hr' _ (norm_nonneg _)
    _ = r ^ 3 * unitVolume * r⁻¹ +
        r * (∫ x in closedBall y r, ‖h x‖ ^ 2) := by
      rw [integral_add hc (hi.const_mul r), setIntegral_const,
        integral_const_mul, closedBall_volume hr' y, smul_eq_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hb hr'.le) _

private lemma large_bump_bound {h : X → X}
    (hh : LocallyIntegrable h volume) {C : ℝ}
    (h2 : ∀ R : ℝ, 1 ≤ R → MemLp h 2 (volume.restrict (ball 0 R)) ∧
      ∫ x in ball 0 R, ‖h x‖ ^ 2 ≤ C * R)
    (y : X) {r : ℝ} (hr : ‖y‖ + 1 ≤ r) :
    ‖∫ x, bump r (x - y) • h x‖ ≤
      (bumpMass⁻¹ * (unitVolume + 2 * C)) / r := by
  have hr' : 0 < r := by linarith [norm_nonneg y]
  have hm := bumpMass_pos
  have hi := hh.integrableOn_isCompact (isCompact_closedBall y r)
  apply (norm_bump_integral_le hr' y hi).trans
  calc
    _ ≤ r⁻¹ ^ 3 * bumpMass⁻¹ *
        (r ^ 3 * unitVolume * r⁻¹ + r * (C * (2 * r))) :=
      mul_le_mul_of_nonneg_left (integral_norm_growth hh h2 y hr) (by positivity)
    _ = _ := by field_simp

private lemma all_bump_averages_zero {h : X → X}
    (hh : LocallyIntegrable h volume) (hw : WeakHarmonic h Set.univ) {C : ℝ}
    (h2 : ∀ R : ℝ, 1 ≤ R → MemLp h 2 (volume.restrict (ball 0 R)) ∧
      ∫ x in ball 0 R, ‖h x‖ ^ 2 ≤ C * R)
    (y : X) {s : ℝ} (hs : 0 < s) :
    (∫ x, bump s (x - y) • h x) = 0 := by
  let a := ‖∫ x, bump s (x - y) • h x‖
  let D := bumpMass⁻¹ * (unitVolume + 2 * C)
  apply norm_eq_zero.mp
  change a = 0
  have ha : 0 ≤ a := norm_nonneg _
  by_contra hne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  obtain ⟨r, hr⟩ := exists_gt (max (max s (‖y‖ + 1)) (D / a))
  have hsr : s ≤ r := (le_max_left _ _).trans
    ((le_max_left _ _).trans hr.le)
  have hyr : ‖y‖ + 1 ≤ r := (le_max_right _ _).trans
    ((le_max_left _ _).trans hr.le)
  have hr' := hs.trans_le hsr
  have hDr : D / a < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hsmall : D / r < a := by
    apply (div_lt_iff₀ hr').mpr
    rw [mul_comm]
    exact (div_lt_iff₀ ha').mp hDr
  have hlarge : a ≤ D / r := by
    unfold a D
    rw [bump_scale hh hw hs hsr (Set.subset_univ _)]
    exact large_bump_bound hh h2 y hyr
  exact (not_lt_of_ge hlarge) hsmall

/-- A square integrable field on balls with linear growth of its energy that is weakly free of
curl and divergence vanishes. -/
theorem liouville {h : X → X} (hh : LocallyIntegrable h volume)
    (hw : WeakHarmonic h Set.univ) {C : ℝ}
    (h2 : ∀ R : ℝ, 1 ≤ R → MemLp h 2 (volume.restrict (Metric.ball 0 R)) ∧
      ∫ x in Metric.ball 0 R, ‖h x‖ ^ 2 ≤ C * R) :
    h =ᵐ[volume] 0 := by
  filter_upwards [ae_bump_limit hh] with y hy
  have he : (fun r : ℝ => ∫ x, bump r (x - y) • h x) =ᶠ[𝓝[>] 0]
      (fun _ => (0 : X)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact all_bump_averages_zero hh hw h2 y hr
  exact tendsto_nhds_unique hy (tendsto_const_nhds.congr' he.symm)

/-- A weakly harmonic field is bounded inside by its energy on the ball. -/
theorem weakHarmonic_sup : ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : X → X) (c : X) (s : ℝ), 0 < s →
    LocallyIntegrable h volume → WeakHarmonic h (ball c s) →
    MemLp h 2 ((volume : Measure X).restrict (ball c s)) →
    ∀ᵐ y ∂(volume : Measure X), y ∈ ball c (s / 2) →
      ‖h y‖ ^ 2 ≤ C * s⁻¹ ^ 3 * ∫ x in ball c s, ‖h x‖ ^ 2 := by
  have hm := bumpMass_pos
  have hu := unitVolume_pos
  refine ⟨64 * bumpMass⁻¹ ^ 2 * unitVolume, by positivity, fun h c s hs hh hw h2 => ?_⟩
  filter_upwards [weakHarmonic_ae hs hh hw] with y hy hyb
  have hr : 0 < s / 4 := by linarith
  have hsub : closedBall y (s / 4) ⊆ ball c s := fun x hx => by
    rw [mem_ball] at hyb ⊢
    rw [mem_closedBall] at hx
    linarith [dist_triangle x y c]
  have hii : IntegrableOn h (closedBall y (s / 4)) volume :=
    hh.integrableOn_isCompact (isCompact_closedBall _ _)
  have h1 := norm_bump_integral_le hr y hii
  rw [← hy hyb] at h1
  have hsq : IntegrableOn (fun x => ‖h x‖ ^ 2) (ball c s) volume :=
    h2.integrable_norm_pow (by norm_num)
  have : IsFiniteMeasure ((volume : Measure X).restrict (closedBall y (s / 4))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have h3 : (∫ x in closedBall y (s / 4), ‖h x‖) ^ 2 ≤
      ((s / 4) ^ 3 * unitVolume) * ∫ x in ball c s, ‖h x‖ ^ 2 := by
    have hone : MemLp (fun _ : X => (1 : ℝ)) 2
        ((volume : Measure X).restrict (closedBall y (s / 4))) := memLp_const 1
    have hhm : MemLp (fun x => ‖h x‖) 2 ((volume : Measure X).restrict (closedBall y (s / 4))) :=
      (h2.mono_measure (Measure.restrict_mono hsub le_rfl)).norm
    have h4 := cauchy_schwarz hone hhm
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ] at h4
    rw [closedBall_volume hr] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact setIntegral_mono_set hsq (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall hsub)
  have h0 : 0 ≤ ∫ x in closedBall y (s / 4), ‖h x‖ := integral_nonneg fun x => norm_nonneg _
  calc ‖h y‖ ^ 2 ≤ ((s / 4)⁻¹ ^ 3 * bumpMass⁻¹ * ∫ x in closedBall y (s / 4), ‖h x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ((s / 4)⁻¹ ^ 3 * bumpMass⁻¹) ^ 2 * (∫ x in closedBall y (s / 4), ‖h x‖) ^ 2 := mul_pow _ _ _
    _ ≤ ((s / 4)⁻¹ ^ 3 * bumpMass⁻¹) ^ 2 *
          (((s / 4) ^ 3 * unitVolume) * ∫ x in ball c s, ‖h x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by field_simp; norm_num; ring

end Wake
end

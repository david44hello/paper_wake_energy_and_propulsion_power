-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Harmonic
public import Wake.EndDomain
public import Wake.Plane
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### The Poincaré inequality on a shell -/

/-- The shell between the spheres of radius one and two. -/
def shell : Set X := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}

theorem shell_open : IsOpen shell :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem shell_bounded : Bornology.IsBounded shell :=
  (Metric.isBounded_ball (x := (0 : X)) (r := 2)).subset fun x hx => by
    rw [mem_ball_zero_iff]; exact hx.2

theorem shell_connected : IsConnected shell := by
  have hrank : 1 < Module.rank ℝ X := by
    rw [← Module.finrank_eq_rank]; simp
  have h1 : IsConnected (Metric.sphere (0 : X) 1) := isConnected_sphere hrank 0 zero_le_one
  have h2 : IsConnected (Set.Ioo (1 : ℝ) 2) := isConnected_Ioo (by norm_num)
  have h3 : shell = (fun p : ℝ × X => p.1 • p.2) '' (Set.Ioo (1 : ℝ) 2 ×ˢ Metric.sphere 0 1) := by
    ext x
    constructor
    · rintro ⟨h4, h5⟩
      have h6 : ‖x‖ ≠ 0 := by linarith
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h4, h5⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h6]
      · simp only [smul_smul, mul_inv_cancel₀ h6, one_smul]
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hy
      have h4 : ‖t • y‖ = t := by
        rw [norm_smul, hy, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
      exact ⟨by rw [h4]; exact ht.1, by rw [h4]; exact ht.2⟩
  rw [h3]
  exact (h2.prod h1).image _ (by fun_prop)

theorem shell_closure {x : X} (hx : x ∈ closure shell) : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  have hc : IsClosed {x : X | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hsub : shell ⊆ {x : X | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := fun y hy => ⟨hy.1.le, hy.2.le⟩
  exact closure_minimal hsub hc hx

theorem step_norm (y z : X) (t : ℝ) :
    ‖y + t • z‖ ^ 2 = ‖y‖ ^ 2 + 2 * t * ⟪y, z⟫_ℝ + t ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

theorem shell_cone : LocalCone shell := by
  intro p hp
  have hpc := shell_closure (frontier_subset_closure hp)
  have hpn : p ∉ shell := fun h => by
    rw [shell_open.frontier_eq] at hp; exact hp.2 h
  have hcase : ‖p‖ = 1 ∨ ‖p‖ = 2 := by
    by_contra hh
    rw [not_or] at hh
    exact hpn ⟨lt_of_le_of_ne hpc.1 (Ne.symm hh.1), lt_of_le_of_ne hpc.2 hh.2⟩
  have hpp : ⟪p, p⟫_ℝ = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
  rcases hcase with h1 | h2
  · refine ⟨p, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
    rintro y ⟨hy, hyb⟩ t ⟨ht0, ht1⟩ z hz
    rw [mem_ball_iff_norm] at hyb hz
    have hy1 := (shell_closure hy).1
    have hyn : ‖y‖ ≤ 5 / 4 := by
      have := norm_add_le p (y - p); rw [add_sub_cancel, h1] at this; linarith
    have hzn : ‖z‖ ≤ 5 / 4 := by
      have := norm_add_le p (z - p); rw [add_sub_cancel, h1] at this; linarith
    have hin : 1 / 4 ≤ ⟪y, z⟫_ℝ := by
      have e1 : ⟪y, z⟫_ℝ = ⟪p, p⟫_ℝ + ⟪y - p, p⟫_ℝ + ⟪y, z - p⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]; ring
      have e2 := abs_le.1 (abs_real_inner_le_norm (y - p) p)
      have e3 := abs_le.1 (abs_real_inner_le_norm y (z - p))
      have e4 : ‖y - p‖ * ‖p‖ ≤ 1 / 4 := by rw [h1]; linarith
      have e5 : ‖y‖ * ‖z - p‖ ≤ 5 / 4 * (1 / 4) :=
        mul_le_mul hyn hz.le (norm_nonneg _) (by norm_num)
      rw [e1, hpp, h1]; linarith [e2.1, e3.1]
    constructor
    · have h3 : 1 < ‖y + t • z‖ ^ 2 := by
        rw [step_norm]
        nlinarith [sq_nonneg (t * ‖z‖), mul_pos ht0 (by linarith : 0 < ⟪y, z⟫_ℝ)]
      nlinarith [norm_nonneg (y + t • z)]
    · calc ‖y + t • z‖ ≤ ‖y‖ + ‖t • z‖ := norm_add_le _ _
        _ = ‖y‖ + t * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
        _ < 2 := by nlinarith [norm_nonneg z]
  · refine ⟨-p, 1 / 4, 1 / 4, 1 / 8, by norm_num, by norm_num, by norm_num, ?_⟩
    rintro y ⟨hy, hyb⟩ t ⟨ht0, ht1⟩ z hz
    rw [mem_ball_iff_norm] at hyb hz
    rw [sub_neg_eq_add] at hz
    have hy2 := (shell_closure hy).2
    have hyn : 7 / 4 ≤ ‖y‖ := by
      have := norm_sub_norm_le p (p - y)
      rw [sub_sub_cancel, h2, norm_sub_rev] at this; linarith
    have hzn : ‖z‖ ≤ 9 / 4 := by
      have := norm_sub_le (z + p) p; rw [add_sub_cancel_right, h2] at this; linarith
    have hin : ⟪y, z⟫_ℝ ≤ -3 := by
      have e1 : ⟪y, z⟫_ℝ = -⟪p, p⟫_ℝ - ⟪y - p, p⟫_ℝ + ⟪y, z + p⟫_ℝ := by
        rw [inner_sub_left, inner_add_right]; ring
      have e2 := abs_le.1 (abs_real_inner_le_norm (y - p) p)
      have e3 := abs_le.1 (abs_real_inner_le_norm y (z + p))
      have e4 : ‖y - p‖ * ‖p‖ ≤ 1 / 2 := by rw [h2]; linarith
      have e5 : ‖y‖ * ‖z + p‖ ≤ 2 * (1 / 4) :=
        mul_le_mul hy2 hz.le (norm_nonneg _) (by norm_num)
      rw [e1, hpp, h2]; linarith [e2.1, e3.2]
    have hz2 : ‖z‖ ^ 2 ≤ 6 := by nlinarith [norm_nonneg z]
    constructor
    · have h3 : ‖y‖ - ‖t • z‖ ≤ ‖y + t • z‖ := by
        have := norm_sub_norm_le y (-(t • z)); rwa [norm_neg, sub_neg_eq_add] at this
      rw [norm_smul, Real.norm_of_nonneg ht0.le] at h3
      nlinarith [norm_nonneg z]
    · have h3 : ‖y + t • z‖ ^ 2 < 4 := by
        rw [step_norm]
        have h4 : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
        have h5 : t ^ 2 * ‖z‖ ^ 2 ≤ t * 1 := by
          have : t ^ 2 ≤ t * (1 / 8) := by rw [sq]; exact mul_le_mul_of_nonneg_left ht1.le ht0.le
          nlinarith [sq_nonneg ‖z‖]
        nlinarith
      nlinarith [norm_nonneg (y + t • z)]

/-! ### Scaling -/

/-- The point in units of the radius `r` around `c`. -/
def unscale (c : X) (r : ℝ) (x : X) : X := r⁻¹ • (x - c)

theorem unscale_norm {r : ℝ} (hr : 0 < r) (c x : X) : ‖unscale c r x‖ = ‖x - c‖ / r := by
  rw [unscale, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]

theorem unscale_continuous (c : X) (r : ℝ) : Continuous (unscale c r) := by
  unfold unscale; fun_prop

theorem integral_unscale (c : X) {r : ℝ} (hr : 0 < r) (F : X → ℝ) :
    ∫ x, F (unscale c r x) = r ^ 3 * ∫ x, F x := by
  have h1 := integral_add_right_eq_self (μ := (volume : Measure X))
    (fun x : X => F (r⁻¹ • x)) (-c)
  simp only [← sub_eq_add_neg] at h1
  change ∫ x, F (r⁻¹ • (x - c)) = _
  rw [h1, Measure.integral_comp_smul]
  simp [abs_of_pos hr]

theorem setIntegral_unscale (c : X) {r : ℝ} (hr : 0 < r) (F : X → ℝ) {S : Set X}
    (hS : MeasurableSet S) :
    ∫ x in unscale c r ⁻¹' S, F (unscale c r x) = r ^ 3 * ∫ x in S, F x := by
  rw [← integral_indicator ((unscale_continuous c r).measurable hS), ← integral_indicator hS,
    ← integral_unscale c hr]
  rfl

theorem grad_unscale {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : X) (r : ℝ) (x : X) :
    grad (fun x => φ (unscale c r x)) x = r⁻¹ • grad φ (unscale c r x) := by
  have h1 : HasFDerivAt (unscale c r) (r⁻¹ • ContinuousLinearMap.id ℝ X) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul r⁻¹
  have h2 := (hφ.differentiable (by simp) (unscale c r x)).hasFDerivAt.comp x h1
  refine ext_inner_right ℝ fun v => ?_
  rw [grad_inner, show fderiv ℝ (fun x => φ (unscale c r x)) x = _ from h2.fderiv,
    real_inner_smul_left, grad_inner]
  simp

/-- The Poincaré inequality on a shell of any size. -/
theorem shell_poincare : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : X) (r : ℝ), 0 < r → ∀ φ : X → ℝ,
    ContDiff ℝ ∞ φ → ∃ m : ℝ, ∫ x in unscale c r ⁻¹' shell, (φ x - m) ^ 2 ≤
      C * r ^ 2 * ∫ x in unscale c r ⁻¹' shell, ‖grad φ x‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := poincare_wirtinger shell_open shell_bounded shell_connected shell_cone
  refine ⟨C, hC, fun c r hr φ hφ => ?_⟩
  set ψ : X → ℝ := fun z => φ (c + r • z) with hψ
  have hψs : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.add (contDiff_id.const_smul r))
  have hback (x : X) : c + r • unscale c r x = x := by
    rw [unscale, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hφψ : φ = fun x => ψ (unscale c r x) := by funext x; rw [hψ]; simp only [hback]
  obtain ⟨m, hm⟩ := h ψ hψs
  refine ⟨m, ?_⟩
  have hS := shell_open.measurableSet
  have e1 := setIntegral_unscale c hr (fun z => (ψ z - m) ^ 2) hS
  have e2 := setIntegral_unscale c hr (fun z => ‖grad ψ z‖ ^ 2) hS
  have e3 : ∫ x in unscale c r ⁻¹' shell, ‖grad φ x‖ ^ 2 =
      r⁻¹ ^ 2 * ∫ x in unscale c r ⁻¹' shell, ‖grad ψ (unscale c r x)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    conv_lhs => rw [hφψ]
    rw [grad_unscale hψs, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hr.le]
  have e4 : ∫ x in unscale c r ⁻¹' shell, (φ x - m) ^ 2 =
      ∫ x in unscale c r ⁻¹' shell, (ψ (unscale c r x) - m) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    conv_lhs => rw [hφψ]
  rw [e4, e1, e3, e2]
  calc r ^ 3 * ∫ z in shell, (ψ z - m) ^ 2 ≤ r ^ 3 * (C * ∫ z in shell, ‖grad ψ z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp

/-! ### A cutoff on the shell -/

/-- One inside the unit ball and zero outside the ball of radius two. -/
def shellCutoff (z : X) : ℝ := Real.smoothTransition (3 - ‖z‖ ^ 2)

theorem shellCutoff_smooth : ContDiff ℝ ∞ shellCutoff := by
  have h : ContDiff ℝ ∞ fun z : X => ‖z‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub h)

theorem shellCutoff_one {z : X} (h : ‖z‖ ^ 2 ≤ 2) : shellCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem shellCutoff_zero {z : X} (h : 3 ≤ ‖z‖ ^ 2) : shellCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem shellCutoff_compact : HasCompactSupport shellCutoff := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) 2)
    fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  by_contra hh
  exact hz (shellCutoff_zero (by nlinarith [not_le.1 hh]))

theorem shellCutoff_grad {z : X} (h : z ∉ shell) : grad shellCutoff z = 0 := by
  have hcase : ‖z‖ ^ 2 < 2 ∨ 3 < ‖z‖ ^ 2 := by
    by_contra hh
    rw [not_or, not_lt, not_lt] at hh
    refine h ⟨?_, ?_⟩
    · nlinarith [norm_nonneg z]
    · nlinarith [norm_nonneg z]
  have hn : Continuous fun z : X => ‖z‖ ^ 2 := by fun_prop
  have hconst : ∃ a : ℝ, shellCutoff =ᶠ[𝓝 z] fun _ => a := by
    rcases hcase with h1 | h1
    · refine ⟨1, ?_⟩
      filter_upwards [(isOpen_lt hn continuous_const).mem_nhds h1] with y hy
      exact shellCutoff_one (le_of_lt hy)
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_lt continuous_const hn).mem_nhds h1] with y hy
      exact shellCutoff_zero (le_of_lt hy)
  obtain ⟨a, ha⟩ := hconst
  ext i
  change fderiv ℝ shellCutoff z (unitVec i) = 0
  rw [ha.fderiv_eq]; simp

theorem shellCutoff_grad_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖grad shellCutoff z‖ ≤ C := by
  have hc : HasCompactSupport (grad shellCutoff) := grad_compact shellCutoff_compact
  obtain ⟨C, hC⟩ := (grad_continuous' shellCutoff_smooth).bounded_above_of_compact_support hc
  exact ⟨max C 0, le_max_right _ _, fun z => (hC z).trans (le_max_left _ _)⟩

theorem shellCutoff_abs (z : X) : |shellCutoff z| ≤ 1 := by
  rw [shellCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

end Wake
end

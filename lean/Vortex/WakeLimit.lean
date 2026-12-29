-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Imports

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped RealInnerProductSpace Topology

namespace Vortex

theorem cpSq_pos {p : ℝ} (hp : 5/2 < p) : 0 < cpSq p := by
  unfold cpSq
  have hp0 : 0 < p := by linarith
  have hpi : 0 < π := Real.pi_pos
  have h2p5 : 0 < 2 * p - 5 := by linarith
  have hsin : 0 < sin (5 * π / (2 * p)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * p)]
      nlinarith
  have h5 : 0 < (5 : ℝ) ^ (5 / (2 * p)) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < (2 * p - 5) ^ (1 - 5 / (2 * p)) := Real.rpow_pos_of_pos h2p5 _
  positivity

private lemma tendsto_sin_div_nhdsNE_zero :
    Tendsto (fun t : ℝ => sin t / t) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
  rw [Real.cos_zero] at h
  exact h.congr (fun t => by
    rw [zero_add, Real.sin_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm])

private lemma tendsto_two_mul_atTop :
    Tendsto (fun p : ℝ => 2 * p) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  exact ⟨b / 2, fun p hp => by linarith⟩

private lemma tendsto_two_mul_sub_five_atTop :
    Tendsto (fun p : ℝ => 2 * p - 5) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  exact ⟨(b + 5) / 2, fun p hp => by linarith⟩

private lemma tendsto_five_div_two_mul :
    Tendsto (fun p : ℝ => 5 / (2 * p)) atTop (𝓝 0) :=
  (tendsto_const_nhds : Tendsto (fun _ : ℝ => (5 : ℝ)) atTop (𝓝 5)).div_atTop
    tendsto_two_mul_atTop

private lemma tendsto_five_pi_div_two_mul_nhdsNE_zero :
    Tendsto (fun p : ℝ => 5 * π / (2 * p)) atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => 5 * π) atTop (𝓝 (5 * π))).div_atTop
      tendsto_two_mul_atTop
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have hpi : 0 < π := Real.pi_pos
    exact ne_of_gt (by positivity)

private lemma tendsto_sin_factor :
    Tendsto (fun p : ℝ => sin (5 * π / (2 * p)) / (5 * π / (2 * p))) atTop (𝓝 1) :=
  tendsto_sin_div_nhdsNE_zero.comp tendsto_five_pi_div_two_mul_nhdsNE_zero

private lemma tendsto_ratio_factor :
    Tendsto (fun p : ℝ => (2 * p - 5) / (2 * p)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun p : ℝ => 1 - 5 / (2 * p)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
        tendsto_five_div_two_mul
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
  have h2p : (2 * p : ℝ) ≠ 0 := by linarith
  rw [sub_div, div_self h2p]

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℝ => (4 : ℝ)) atTop (𝓝 4) := tendsto_const_nhds
  have h4 : Tendsto (fun t : ℝ => (4 : ℝ) / Real.log t) atTop (𝓝 0) :=
    hc.div_atTop Real.tendsto_log_atTop
  have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h4 ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
    have hlog : 0 < Real.log t := Real.log_pos ht
    have ht0 : 0 < t := by linarith
    positivity
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hlog : 0 < Real.log t := Real.log_pos ht
    have h1 : Real.log t / 2 ≤ Real.exp (Real.log t / 2) := by
      linarith [Real.add_one_le_exp (Real.log t / 2)]
    have h2 : Real.exp (Real.log t / 2) * Real.exp (Real.log t / 2) = t := by
      rw [← Real.exp_add, add_halves, Real.exp_log ht0]
    have hmul : Real.log t / 2 * (Real.log t / 2) ≤ t :=
      (mul_le_mul h1 h1 (by linarith) (by linarith)).trans_eq h2
    have h3 : Real.log t * Real.log t ≤ 4 * t := by
      have heq : Real.log t * Real.log t = 4 * (Real.log t / 2 * (Real.log t / 2)) := by ring
      linarith
    rw [div_le_div_iff₀ ht0 hlog]
    exact h3

private lemma tendsto_five_rpow_factor :
    Tendsto (fun p : ℝ => (5 : ℝ) ^ (5 / (2 * p))) atTop (𝓝 1) := by
  have hmul : Tendsto (fun p : ℝ => Real.log 5 * (5 / (2 * p))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_five_div_two_mul.const_mul (Real.log 5)
  have hexp0 : Tendsto (Real.exp ∘ fun p : ℝ => Real.log 5 * (5 / (2 * p)))
      atTop (𝓝 (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hmul
  rw [Real.exp_zero] at hexp0
  refine hexp0.congr (fun p => ?_)
  rw [Function.comp_apply]
  exact (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5) _).symm

private lemma tendsto_base_rpow_factor :
    Tendsto (fun p : ℝ => (2 * p - 5) ^ (5 / (2 * p))) atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun p : ℝ => Real.log (2 * p - 5) / (2 * p - 5)) atTop (𝓝 0) :=
    tendsto_log_div_self_atTop.comp tendsto_two_mul_sub_five_atTop
  have harg : Tendsto (fun p : ℝ => Real.log (2 * p - 5) * (5 / (2 * p))) atTop (𝓝 0) := by
    have hprod : Tendsto
        (fun p : ℝ => 5 * (Real.log (2 * p - 5) / (2 * p - 5)) * ((2 * p - 5) / (2 * p)))
        atTop (𝓝 0) := by
      have h1 := hlog_div.const_mul (5 : ℝ)
      have h2 := h1.mul tendsto_ratio_factor
      simpa only [mul_zero, zero_mul] using h2
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop ((5 : ℝ) / 2)] with p hp
    have h2p5 : (2 * p - 5 : ℝ) ≠ 0 := by linarith
    calc 5 * (Real.log (2 * p - 5) / (2 * p - 5)) * ((2 * p - 5) / (2 * p))
        = (5 * Real.log (2 * p - 5) / (2 * p)) * ((2 * p - 5) / (2 * p - 5)) := by ring
      _ = (5 * Real.log (2 * p - 5) / (2 * p)) * 1 := by rw [div_self h2p5]
      _ = Real.log (2 * p - 5) * (5 / (2 * p)) := by ring
  have hexp0 : Tendsto
      (Real.exp ∘ fun p : ℝ => Real.log (2 * p - 5) * (5 / (2 * p)))
      atTop (𝓝 (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp harg
  rw [Real.exp_zero] at hexp0
  refine hexp0.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop ((5 : ℝ) / 2)] with p hp
  rw [Function.comp_apply]
  exact (Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 2 * p - 5) _).symm

theorem cpSq_limit : Tendsto cpSq atTop (𝓝 (2 * π / 15)) := by
  have hdenom : Tendsto (fun p : ℝ =>
      3 * sin (5 * π / (2 * p)) * (5 : ℝ) ^ (5 / (2 * p)) * (2 * p - 5) ^ (1 - 5 / (2 * p)))
      atTop (𝓝 (15 * π)) := by
    have hprod : Tendsto (fun p : ℝ =>
        15 * π * (sin (5 * π / (2 * p)) / (5 * π / (2 * p))) * ((2 * p - 5) / (2 * p)) *
        (5 : ℝ) ^ (5 / (2 * p)) / (2 * p - 5) ^ (5 / (2 * p)))
        atTop (𝓝 (15 * π)) := by
      have h1 := tendsto_sin_factor.const_mul (15 * π)
      have h2 := h1.mul tendsto_ratio_factor
      have h3 := h2.mul tendsto_five_rpow_factor
      have h4 := h3.div tendsto_base_rpow_factor one_ne_zero
      simp only [mul_one, div_one] at h4
      refine h4.congr (fun p => ?_)
      simp only [Pi.div_apply]
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop ((5 : ℝ) / 2)] with p hp
    have h2p5 : 0 < 2 * p - 5 := by linarith
    have h5pi_ne : (5 * π / (2 * p) : ℝ) ≠ 0 := by
      have hp0 : 0 < p := by linarith
      have hpi : 0 < π := Real.pi_pos
      exact ne_of_gt (by positivity)
    rw [Real.rpow_sub h2p5, Real.rpow_one]
    calc 15 * π * (sin (5 * π / (2 * p)) / (5 * π / (2 * p))) * ((2 * p - 5) / (2 * p)) *
          (5 : ℝ) ^ (5 / (2 * p)) / (2 * p - 5) ^ (5 / (2 * p))
        = (3 * sin (5 * π / (2 * p)) * (5 : ℝ) ^ (5 / (2 * p)) *
            ((2 * p - 5) / (2 * p - 5) ^ (5 / (2 * p)))) *
          ((5 * π / (2 * p)) / (5 * π / (2 * p))) := by ring
      _ = (3 * sin (5 * π / (2 * p)) * (5 : ℝ) ^ (5 / (2 * p)) *
            ((2 * p - 5) / (2 * p - 5) ^ (5 / (2 * p)))) * 1 := by rw [div_self h5pi_ne]
      _ = 3 * sin (5 * π / (2 * p)) * (5 : ℝ) ^ (5 / (2 * p)) *
            ((2 * p - 5) / (2 * p - 5) ^ (5 / (2 * p))) := by ring
  have h15pi_ne : (15 * π : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)
  have hval : 2 * π ^ 2 / (15 * π) = 2 * π / 15 := by
    have hpi_ne : π ≠ 0 := ne_of_gt Real.pi_pos
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) hpi_ne) (by norm_num)]
    ring
  rw [← hval]
  change Tendsto (fun p : ℝ =>
    2 * π ^ 2 / (3 * sin (5 * π / (2 * p)) * (5 : ℝ) ^ (5 / (2 * p)) *
      (2 * p - 5) ^ (1 - 5 / (2 * p)))) atTop (𝓝 (2 * π ^ 2 / (15 * π)))
  exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => 2 * π ^ 2) atTop (𝓝 (2 * π ^ 2))).div
    hdenom h15pi_ne

end Vortex
end

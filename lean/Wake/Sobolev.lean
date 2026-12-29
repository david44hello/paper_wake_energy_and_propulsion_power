-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Definitions
public import Wake.Slices
public import Vortex.VelocityGradient
public import Vortex.WakeDivergence
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### The gradient, its symmetric part, the curl and the divergence -/

/-- `G` is the gradient of `u` on all of space, and both are square integrable: smooth fields of
compact support converge to `u`, and their gradients converge to `G`. -/
def HasGradient (u : Flow) (G : Strain.DerivTensor) : Prop :=
  ∃ (f : ℕ → X → X) (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n)),
    (∀ i j, Tendsto (fun n => Strain.gradientL2 (hf n) (hc n) i j) atTop (𝓝 (G i j))) ∧
    Tendsto (fun n => Strain.velocityL2 (hf n) (hc n)) atTop (𝓝 u)

open Strain in
private theorem mixed_smooth {f : X → X} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    0 ≤ ∑ i, ∑ j, ⟪gradientL2 hf hc i j, gradientL2 hf hc j i⟫_ℝ := by
  have hm := derivEntry_mem hf hc
  have h1 (i j : Axis) : ⟪gradientL2 hf hc i j, gradientL2 hf hc j i⟫_ℝ =
      ∫ x, derivEntry f j j x * derivEntry f i i x := by
    rw [← integral_mixed hf hc i j, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hm i j).coeFn_toLp, (hm j i).coeFn_toLp] with x h2 h3
    change ⟪(hm i j).toLp _ x, (hm j i).toLp _ x⟫_ℝ = _
    rw [h2, h3, Real.inner_apply]
  have hi (i j : Axis) : Integrable (fun x => derivEntry f j j x * derivEntry f i i x) volume :=
    (hm j j).integrable_mul (hm i i)
  simp only [h1]
  have h2 : ∑ i, ∑ j, ∫ x, derivEntry f j j x * derivEntry f i i x =
      ∫ x, ∑ i, ∑ j, derivEntry f j j x * derivEntry f i i x := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm
  rw [h2]
  refine integral_nonneg fun x => ?_
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_self_nonneg _

variable {u : Flow} {G : Strain.DerivTensor}

theorem HasGradient.mixed_nonneg (h : HasGradient u G) :
    0 ≤ ∑ i, ∑ j, ⟪G i j, G j i⟫_ℝ := by
  obtain ⟨f, hf, hc, hG, _⟩ := h
  have h1 : Tendsto (fun n => ∑ i, ∑ j, ⟪Strain.gradientL2 (hf n) (hc n) i j,
      Strain.gradientL2 (hf n) (hc n) j i⟫_ℝ) atTop (𝓝 (∑ i, ∑ j, ⟪G i j, G j i⟫_ℝ)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hG i j).inner (hG j i)
  exact ge_of_tendsto' h1 fun n => mixed_smooth (hf n) (hc n)

theorem symPart_sq (G : Strain.DerivTensor) (i j : Axis) : ‖Strain.symPart G i j‖ ^ 2 =
    1 / 4 * (‖G i j‖ ^ 2 + 2 * ⟪G i j, G j i⟫_ℝ + ‖G j i‖ ^ 2) := by
  rw [Strain.symPart, norm_smul, mul_pow, norm_add_sq_real]; norm_num

/-- The full gradient has at most twice the energy of its symmetric part. -/
theorem HasGradient.energy_le (h : HasGradient u G) :
    ∑ i, ∑ j, ‖G i j‖ ^ 2 ≤ 2 * ∑ i, ∑ j, ‖Strain.symPart G i j‖ ^ 2 := by
  have h0 := h.mixed_nonneg
  have h3 : ∑ i, ∑ j, ‖G j i‖ ^ 2 = ∑ i, ∑ j, ‖G i j‖ ^ 2 := Finset.sum_comm
  have h4 : 2 * ∑ i, ∑ j, ‖Strain.symPart G i j‖ ^ 2 =
      ∑ i, ∑ j, ‖G i j‖ ^ 2 + ∑ i, ∑ j, ⟪G i j, G j i⟫_ℝ := by
    simp only [symPart_sq, ← Finset.mul_sum, Finset.sum_add_distrib, h3]
    ring
  linarith

theorem axisField_inner (i j : Axis) (a b : Strain.ScalarL2) :
    ⟪Strain.axisField i a, Strain.axisField j b⟫_ℝ =
      ⟪(unitVec i : X), unitVec j⟫_ℝ * ⟪a, b⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Strain.axisField_rep i a, Strain.axisField_rep j b] with x h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right, Real.inner_apply]
  ring

theorem tensorCurl_sq (G : Strain.DerivTensor) : ‖Strain.tensorCurl G‖ ^ 2 =
    ‖G 1 2 - G 2 1‖ ^ 2 + ‖G 2 0 - G 0 2‖ ^ 2 + ‖G 0 1 - G 1 0‖ ^ 2 := by
  have he (i j : Axis) : ⟪(unitVec i : X), unitVec j⟫_ℝ = if i = j then 1 else 0 := by
    simp [unitVec, EuclideanSpace.inner_single_left]
  have hn (i : Axis) (a : Strain.ScalarL2) : ‖Strain.axisField i a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, axisField_inner, he, real_inner_self_eq_norm_sq]; simp
  rw [← real_inner_self_eq_norm_sq, Strain.tensorCurl]
  simp only [inner_add_left, inner_add_right, axisField_inner, he, real_inner_self_eq_norm_sq]
  simp +decide [hn]

/-- The curl has at most twice the energy of the strain. -/
theorem HasGradient.curl_le (h : HasGradient u G) :
    ‖Strain.tensorCurl G‖ ^ 2 ≤ 2 * ∑ i, ∑ j, ‖Strain.symPart G i j‖ ^ 2 := by
  have h0 := h.mixed_nonneg
  simp only [tensorCurl_sq, symPart_sq, norm_sub_sq_real, Fin.sum_univ_three,
    real_inner_self_eq_norm_sq] at h0 ⊢
  have c1 := real_inner_comm (G 1 2) (G 2 1)
  have c2 := real_inner_comm (G 2 0) (G 0 2)
  have c3 := real_inner_comm (G 0 1) (G 1 0)
  linarith

/-- The divergence, as the trace of the gradient. -/
def trace (G : Strain.DerivTensor) : Lp ℝ 2 (volume : Measure X) := ∑ i, G i i

theorem trace_sq (G : Strain.DerivTensor) :
    ‖trace G‖ ^ 2 ≤ 3 * ∑ i, ∑ j, ‖Strain.symPart G i j‖ ^ 2 := by
  have h1 : ‖trace G‖ ≤ ∑ i, ‖G i i‖ := norm_sum_le _ _
  have h2 : (∑ i, ‖G i i‖) ^ 2 ≤ 3 * ∑ i, ‖G i i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Axis)) (f := fun i => ‖G i i‖)
    simpa using this
  have h3 (i : Axis) : ‖G i i‖ ^ 2 ≤ ∑ j, ‖Strain.symPart G i j‖ ^ 2 := by
    have h4 : ‖G i i‖ ^ 2 = ‖Strain.symPart G i i‖ ^ 2 := by
      rw [symPart_sq, real_inner_self_eq_norm_sq]; ring
    rw [h4]
    exact Finset.single_le_sum (f := fun j => ‖Strain.symPart G i j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖trace G‖ ^ 2 ≤ (∑ i, ‖G i i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 3 * ∑ i, ‖G i i‖ ^ 2 := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h3 i) (by norm_num)

/-- The trace of the gradient is the weak divergence. -/
theorem HasGradient.weak_divergence (h : HasGradient u G) {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφm : MemLp φ 2 (volume : Measure X)) :
    ∫ x, ⟪u x, grad φ x⟫_ℝ = -⟪trace G, hφm.toLp φ⟫_ℝ := by
  obtain ⟨f, hf, hc, hG, hv⟩ := h
  have hgm := grad_memLp hφ hφc
  have h1 : Tendsto (fun n => ⟪Strain.velocityL2 (hf n) (hc n), hgm.toLp _⟫_ℝ) atTop
      (𝓝 ⟪u, hgm.toLp _⟫_ℝ) := hv.inner tendsto_const_nhds
  have h2 : Tendsto (fun n => -⟪trace (Strain.gradientL2 (hf n) (hc n)), hφm.toLp φ⟫_ℝ) atTop
      (𝓝 (-⟪trace G, hφm.toLp φ⟫_ℝ)) :=
    ((tendsto_finsetSum _ fun i _ => hG i i).inner tendsto_const_nhds).neg
  have he (n : ℕ) : ⟪Strain.velocityL2 (hf n) (hc n), hgm.toLp _⟫_ℝ =
      -⟪trace (Strain.gradientL2 (hf n) (hc n)), hφm.toLp φ⟫_ℝ := by
    have e1 : ⇑(Strain.velocityL2 (hf n) (hc n)) =ᵐ[volume] f n := MemLp.coeFn_toLp _
    have e2 (i : Axis) : ⇑(Strain.gradientL2 (hf n) (hc n) i i) =ᵐ[volume]
        Strain.derivEntry (f n) i i := MemLp.coeFn_toLp _
    have e3 : ⇑(trace (Strain.gradientL2 (hf n) (hc n))) =ᵐ[volume]
        fun x => ∑ i, Strain.derivEntry (f n) i i x := by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ
        fun i => Strain.gradientL2 (hf n) (hc n) i i, ae_all_iff.2 e2] with x h3 h4
      rw [trace, h3, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => h4 i
    have e4 := WakeDivergence.integral_inner_grad (f := f n) (φ := φ)
      ((hf n).of_le (by simp)) (hφ.of_le (by simp)) hφc
    rw [L2.inner_def, L2.inner_def]
    refine Eq.trans ?_ (e4.trans (congrArg Neg.neg ?_))
    · apply integral_congr_ae
      filter_upwards [e1, hgm.coeFn_toLp] with x h3 h4
      rw [h3, h4, real_inner_comm]
    · apply integral_congr_ae
      filter_upwards [e3, hφm.coeFn_toLp] with x h3 h4
      rw [h3, h4, Real.inner_apply]
      rfl
  simp only [he] at h1
  rw [← tendsto_nhds_unique h1 h2, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hgm.coeFn_toLp] with x h4
  rw [h4]

/-! ### The Sobolev inequality -/

private theorem deriv_norm_le (f : X → X) (x : X) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, ∑ j, ‖Strain.derivEntry f i j x‖ := by
  have hcol (i : Axis) : ‖fderiv ℝ f x (unitVec i)‖ ≤ ∑ j, ‖Strain.derivEntry f i j x‖ := by
    set v := fderiv ℝ f x (unitVec i) with hv
    have h1 : v = ∑ j, v j • unitVec j := by
      ext k; simp [unitVec, Fin.sum_univ_three]; fin_cases k <;> simp
    calc ‖v‖ = ‖∑ j, v j • unitVec j‖ := by rw [← h1]
      _ ≤ ∑ j, ‖v j • unitVec j‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun j _ => by
          rw [norm_smul, show ‖(unitVec j : X)‖ = 1 by simp [unitVec], mul_one]; rfl
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  have h1 : v = ∑ j, v j • unitVec j := by
    ext k; simp [unitVec, Fin.sum_univ_three]; fin_cases k <;> simp
  calc ‖fderiv ℝ f x v‖ = ‖∑ j, v j • fderiv ℝ f x (unitVec j)‖ := by
        conv_lhs => rw [h1]
        simp only [map_sum, map_smul]
    _ ≤ ∑ j, ‖v j • fderiv ℝ f x (unitVec j)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (∑ j, ‖Strain.derivEntry f i j x‖) * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, mul_comm]
        exact mul_le_mul (hcol i) (PiLp.norm_apply_le v i) (norm_nonneg _)
          (Finset.sum_nonneg fun j _ => norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem deriv_eLpNorm {f : X → X} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm (fderiv ℝ f) 2 (volume : Measure X) ≤
      ∑ i, ∑ j, ENNReal.ofReal ‖Strain.gradientL2 hf hc i j‖ := by
  have hm := Strain.derivEntry_mem hf hc
  have h1 : eLpNorm (fderiv ℝ f) 2 (volume : Measure X) ≤
      eLpNorm (fun x => ∑ i, ∑ j, ‖Strain.derivEntry f i j x‖) 2 volume :=
    eLpNorm_mono_real (hf.continuous_fderiv (by simp)).aestronglyMeasurable (deriv_norm_le f)
  refine h1.trans ?_
  have h2 : eLpNorm (fun x => ∑ i, ∑ j, ‖Strain.derivEntry f i j x‖) 2 (volume : Measure X) ≤
      ∑ i, eLpNorm (fun x => ∑ j, ‖Strain.derivEntry f i j x‖) 2 volume := by
    have := eLpNorm_sum_le (μ := (volume : Measure X)) (p := 2) (s := Finset.univ)
      (f := fun (i : Axis) x => ∑ j, ‖Strain.derivEntry f i j x‖) (by norm_num)
    refine le_trans (le_of_eq ?_) this
    congr 1
  refine h2.trans (Finset.sum_le_sum fun i _ => ?_)
  have h3 := eLpNorm_sum_le (μ := (volume : Measure X)) (p := 2) (s := Finset.univ)
    (f := fun (j : Axis) x => ‖Strain.derivEntry f i j x‖) (by norm_num)
  refine le_trans (le_of_eq ?_) (h3.trans (Finset.sum_le_sum fun j _ => ?_))
  · congr 1
  · rw [eLpNorm_norm _ (hm i j).aestronglyMeasurable]
    change _ ≤ ENNReal.ofReal ‖(hm i j).toLp _‖
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hm i j).eLpNorm_ne_top]

/-- The three-dimensional Sobolev inequality for limits of test fields. -/
theorem sobolev_six : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Flow) (G : Strain.DerivTensor),
    HasGradient u G → MemLp u 6 volume ∧
      (∫ x, ‖u x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C * ∑ i, ∑ j, ‖Strain.symPart G i j‖ ^ 2 := by
  set K : NNReal := SNormLESNormFDerivOfEqConst X (volume : Measure X) 2 with hK
  refine ⟨18 * (K : ℝ) ^ 2, by positivity, fun u G h => ?_⟩
  have hen := h.energy_le
  obtain ⟨f, hf, hc, hG, hv⟩ := h
  have hsmooth (n : ℕ) : eLpNorm (f n) 6 (volume : Measure X) ≤
      K * ∑ i, ∑ j, ENNReal.ofReal ‖Strain.gradientL2 (hf n) (hc n) i j‖ := by
    have h1 := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure X)) (u := f n) (p := 2)
      (p' := 6) ((hf n).of_le (WithTop.coe_le_coe.mpr le_top)) (hc n) (by norm_num)
      (by simp) (by simp; norm_num)
    exact h1.trans (mul_le_mul_right (deriv_eLpNorm (hf n) (hc n)) _)
  -- a subsequence converges almost everywhere
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂(volume : Measure X), ∀ n, Strain.velocityL2 (hf n) (hc n) x = f n x :=
    ae_all_iff.2 fun n => MemLp.coeFn_toLp _
  have hae' : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun k => f (ns k) x) atTop (𝓝 (u x)) := by
    filter_upwards [hae, hrep] with x h1 h2
    exact h1.congr fun k => h2 (ns k)
  have hlim : Tendsto (fun k => (K : ℝ≥0∞) * ∑ i, ∑ j,
      ENNReal.ofReal ‖Strain.gradientL2 (hf (ns k)) (hc (ns k)) i j‖) atTop
      (𝓝 ((K : ℝ≥0∞) * ∑ i, ∑ j, ENNReal.ofReal ‖G i j‖)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact ENNReal.tendsto_ofReal ((hG i j).norm.comp hns.tendsto_atTop)
  have hu : eLpNorm u 6 (volume : Measure X) ≤ K * ∑ i, ∑ j, ENNReal.ofReal ‖G i j‖ := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k => (hf (ns k)).continuous.aestronglyMeasurable) _
      (Lp.aestronglyMeasurable u) hae').trans ?_
    rw [← hlim.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k => hsmooth (ns k))
  have hS : ∑ i, ∑ j, ENNReal.ofReal ‖G i j‖ = ENNReal.ofReal (∑ i, ∑ j, ‖G i j‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun i _ =>
      (ENNReal.ofReal_sum_of_nonneg fun j _ => norm_nonneg _).symm
  have hKS : (K : ℝ≥0∞) * ENNReal.ofReal (∑ i, ∑ j, ‖G i j‖) =
      ENNReal.ofReal (K * ∑ i, ∑ j, ‖G i j‖) := by
    rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [hS, hKS] at hu
  have hmem : MemLp u 6 (volume : Measure X) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_of_le_of_lt hu ENNReal.ofReal_lt_top)
  refine ⟨hmem, ?_⟩
  have hnn : 0 ≤ ∑ i, ∑ j, ‖G i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hI : 0 ≤ ∫ x, ‖u x‖ ^ 6 := integral_nonneg fun x => by positivity
  have h6 : (∫ x, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ K * ∑ i, ∑ j, ‖G i j‖ := by
    have h1 := hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [h1] at hu
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hu
    refine le_trans (le_of_eq ?_) h2
    have h3 : (6 : ℝ≥0∞).toReal = 6 := by norm_num
    rw [h3, one_div]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← Real.rpow_natCast]; norm_num
  have h7 : (∫ x, ‖u x‖ ^ 6) ^ (1 / 3 : ℝ) = ((∫ x, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hI]; norm_num
  have h8 : (∑ i, ∑ j, ‖G i j‖) ^ 2 ≤ 9 * ∑ i, ∑ j, ‖G i j‖ ^ 2 := by
    have h9 (i : Axis) : (∑ j, ‖G i j‖) ^ 2 ≤ 3 * ∑ j, ‖G i j‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Axis)) (f := fun j => ‖G i j‖)
      simpa using this
    have h10 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Axis))
      (f := fun i => ∑ j, ‖G i j‖)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h10
    refine h10.trans ?_
    calc 3 * ∑ i, (∑ j, ‖G i j‖) ^ 2 ≤ 3 * ∑ i, 3 * ∑ j, ‖G i j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h9 i) (by norm_num)
      _ = _ := by rw [← Finset.mul_sum]; ring
  rw [h7]
  calc ((∫ x, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) ^ 2 ≤ (K * ∑ i, ∑ j, ‖G i j‖) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hI _) h6 2
    _ = (K : ℝ) ^ 2 * (∑ i, ∑ j, ‖G i j‖) ^ 2 := by ring
    _ ≤ (K : ℝ) ^ 2 * (9 * ∑ i, ∑ j, ‖G i j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
    _ ≤ (K : ℝ) ^ 2 * (9 * (2 * ∑ i, ∑ j, ‖Strain.symPart G i j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hen (by norm_num)) (by positivity)
    _ = _ := by ring

end Wake
end

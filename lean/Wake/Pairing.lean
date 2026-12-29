-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Shell
public import Wake.Region

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### Gradients and restriction -/

theorem gradients_rep {g : Flow} (hg : g ∈ gradients) : ∃ φ : X → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ⇑g =ᵐ[volume] grad φ := by
  unfold gradients at hg
  induction hg using Submodule.span_induction with
  | mem g h => exact h
  | zero =>
      refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_⟩
      filter_upwards [Lp.coeFn_zero X 2 (volume : Measure X)] with x hx
      rw [hx]; ext i; simp [grad]
  | add f g _ _ hf hg =>
      obtain ⟨φ, h1, h2, h3⟩ := hf
      obtain ⟨ψ, k1, k2, k3⟩ := hg
      refine ⟨fun x => φ x + ψ x, h1.add k1, h2.add k2, ?_⟩
      filter_upwards [h3, k3, Lp.coeFn_add f g] with x a b d
      rw [d, Pi.add_apply, a, b]
      ext i
      change _ = fderiv ℝ (fun x => φ x + ψ x) x (unitVec i)
      rw [fderiv_fun_add (h1.differentiable (by simp) x) (k1.differentiable (by simp) x)]
      rfl
  | smul a f _ hf =>
      obtain ⟨φ, h1, h2, h3⟩ := hf
      refine ⟨fun x => a • φ x, h1.const_smul a, h2.smul_left (f := fun _ => a), ?_⟩
      filter_upwards [h3, Lp.coeFn_smul a f] with x b d
      rw [d, Pi.smul_apply, b]
      ext i
      change _ = fderiv ℝ (fun x => a • φ x) x (unitVec i)
      rw [fderiv_fun_const_smul (h1.differentiable (by simp) x)]
      rfl

/-- The restriction of a flow to a set. -/
def cut (S : Set X) : Flow →L[ℝ] Lp X 2 ((volume : Measure X).restrict S) :=
  LpToLpRestrictCLM X X ℝ (volume : Measure X) 2 S

theorem cut_rep (S : Set X) (f : Flow) : ⇑(cut S f) =ᵐ[volume.restrict S] f :=
  LpToLpRestrictCLM_coeFn ℝ S f

theorem cut_norm_sq (S : Set X) (f : Flow) : ‖cut S f‖ ^ 2 = ∫ x in S, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cut_rep S f] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-! ### The pairing of a harmonic field with a concentrated field -/

/-- A field that is weakly harmonic on a ball sees of a field concentrated near the center only
the solenoidal part, with a small factor. -/
theorem harmonic_pairing : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : X) (r s : ℝ), 0 < r → 4 * r ≤ s →
    ∀ D : X → X, LocallyIntegrable D volume →
      MemLp D 2 ((volume : Measure X).restrict (Metric.ball c s)) →
      WeakHarmonic D (Metric.ball c s) → ∀ f : Flow,
      (∀ᵐ x ∂(volume : Measure X), x ∉ Metric.ball c r → f x = 0) →
      (∫ x, ⟪D x, f x⟫_ℝ) ^ 2 ≤
        C * (r / s) ^ 3 * (∫ x in Metric.ball c s, ‖D x‖ ^ 2) * ‖sol.starProjection f‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hsup⟩ := weakHarmonic_sup
  obtain ⟨C₂, hC₂, hpoin⟩ := shell_poincare
  obtain ⟨C₃, hC₃, hgrad⟩ := shellCutoff_grad_bound
  set v := (volume : Measure X).real (Metric.ball (0 : X) 1) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  refine ⟨16 * v * C₁ * (1 + C₂ * C₃ ^ 2), by positivity, ?_⟩
  intro c r s hr hrs D hDl hDm hDw f hf
  have hs : 0 < s := by linarith
  set N := ∫ x in Metric.ball c s, ‖D x‖ ^ 2 with hN
  have hN0 : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
  set K := C₁ * s⁻¹ ^ 3 * N with hK
  have hK0 : 0 ≤ K := by positivity
  have hDK := hsup D c s hs hDl hDw hDm
  -- the ball that contains the cutoff
  set B := Metric.ball c (2 * r) with hB
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBv : (volume : Measure X).real B = 8 * r ^ 3 * v := by
    rw [hB, Measure.real, Measure.addHaar_ball_of_pos _ _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    change (2 * r) ^ 3 * v = _
    ring
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hBhalf : B ⊆ Metric.ball c (s / 2) := Metric.ball_subset_ball (by linarith)
  set η : X → ℝ := fun x => shellCutoff (unscale c r x) with hη
  have hus : ContDiff ℝ ∞ (unscale c r) := by unfold unscale; fun_prop
  have hηs : ContDiff ℝ ∞ η := shellCutoff_smooth.comp hus
  have hηB : ∀ x, x ∉ Metric.closedBall c (7 / 4 * r) → η x = 0 := by
    intro x hx
    rw [mem_closedBall_iff_norm, not_le] at hx
    refine shellCutoff_zero ?_
    rw [unscale_norm hr, div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hηt : tsupport η ⊆ Metric.closedBall c (7 / 4 * r) :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hηB x h)) Metric.isClosed_closedBall
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall c (7 / 4 * r)).of_isClosed_subset (isClosed_tsupport _) hηt
  have hcB : Metric.closedBall c (7 / 4 * r) ⊆ B := Metric.closedBall_subset_ball (by linarith)
  have hη1 : ∀ x ∈ Metric.ball c r, η x = 1 := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    refine shellCutoff_one ?_
    rw [unscale_norm hr, div_pow, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (x - c)]
  set S := unscale c r ⁻¹' shell with hS
  have hSm : MeasurableSet S := (unscale_continuous c r).measurable shell_open.measurableSet
  have hSB : S ⊆ B := by
    intro x hx
    have h1 : ‖unscale c r x‖ < 2 := hx.2
    rw [unscale_norm hr, div_lt_iff₀ hr] at h1
    exact mem_ball_iff_norm.2 h1
  have hSr : ∀ x ∈ S, x ∉ Metric.ball c r := by
    intro x hx hh
    have h1 : 1 < ‖unscale c r x‖ := hx.1
    rw [unscale_norm hr, lt_div_iff₀ hr, one_mul] at h1
    rw [mem_ball_iff_norm] at hh
    linarith
  have hgη : ∀ x, grad η x = r⁻¹ • grad shellCutoff (unscale c r x) :=
    grad_unscale shellCutoff_smooth c r
  have hgη0 : ∀ x ∉ S, grad η x = 0 := fun x hx => by rw [hgη, shellCutoff_grad hx, smul_zero]
  have hgηb : ∀ x, ‖grad η x‖ ≤ r⁻¹ * C₃ := fun x => by
    rw [hgη, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (hgrad _) (by positivity)
  -- the field cut off near the center
  have hTm : AEStronglyMeasurable (fun x => η x • D x) (volume : Measure X) :=
    hηs.continuous.aestronglyMeasurable.smul hDl.aestronglyMeasurable
  have hTb : ∀ᵐ x ∂(volume : Measure X), ‖η x • D x‖ ^ 2 ≤ B.indicator (fun _ => K) x := by
    filter_upwards [hDK] with x hx
    by_cases h : x ∈ B
    · rw [Set.indicator_of_mem h, norm_smul, mul_pow]
      have h1 : ‖η x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (shellCutoff_abs _)
      calc ‖η x‖ ^ 2 * ‖D x‖ ^ 2 ≤ 1 * K :=
            mul_le_mul h1 (hx (hBhalf h)) (sq_nonneg _) zero_le_one
        _ = K := one_mul K
    · rw [Set.indicator_of_notMem h, hηB x fun hh => h (hcB hh), zero_smul, norm_zero]; norm_num
  have hBi : Integrable (B.indicator fun _ : X => K) volume :=
    (integrable_indicator_iff hBm).2 (integrableOn_const hBfin)
  have hTi : Integrable (fun x => ‖η x • D x‖ ^ 2) (volume : Measure X) :=
    hBi.mono' (hTm.norm.pow 2) (by
      filter_upwards [hTb] with x hx
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hT2 : MemLp (fun x => η x • D x) 2 (volume : Measure X) :=
    (memLp_two_iff_integrable_sq_norm hTm).2 hTi
  set T : Flow := hT2.toLp _ with hT
  have hTn : ‖T‖ ^ 2 ≤ K * (8 * r ^ 3 * v) := by
    rw [sq_integral]
    calc ∫ x, ‖T x‖ ^ 2 = ∫ x, ‖η x • D x‖ ^ 2 := by
          apply integral_congr_ae
          filter_upwards [hT2.coeFn_toLp] with x hx
          rw [hx]
      _ ≤ ∫ x, B.indicator (fun _ => K) x := integral_mono_ae hTi hBi hTb
      _ = _ := by rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, hBv]; ring
  -- gradients
  set K' := C₂ * C₃ ^ 2 * (K * (8 * r ^ 3 * v)) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hsmall : ∀ g ∈ gradients, ⟪T, g⟫_ℝ ^ 2 ≤ K' * ‖cut S g‖ ^ 2 := by
    intro g hg
    obtain ⟨φ, hφ, hφc, hgφ⟩ := gradients_rep hg
    obtain ⟨m, hm⟩ := hpoin c r hr φ hφ
    have hφm : ContDiff ℝ ∞ fun x => φ x - m := hφ.sub contDiff_const
    have hprod : ContDiff ℝ ∞ fun x => η x * (φ x - m) := hηs.mul hφm
    have hprodc : HasCompactSupport fun x => η x * (φ x - m) := hηc.mul_right
    have hts : tsupport (fun x => η x * (φ x - m)) ⊆ Metric.ball c s :=
      (tsupport_mul_subset_left).trans (hηt.trans (Metric.closedBall_subset_ball (by linarith)))
    have h0 := hDw.div _ hprod hprodc hts
    have hgp (x : X) : grad (fun x => η x * (φ x - m)) x =
        η x • grad φ x + (φ x - m) • grad η x := by
      ext i
      change fderiv ℝ (fun x => η x * (φ x - m)) x (unitVec i) = _
      rw [fderiv_fun_mul (hηs.differentiable (by simp) x) (hφm.differentiable (by simp) x),
        fderiv_sub_const]
      rfl
    have hgm := grad_memLp hφ hφc
    have i1 : Integrable (fun x => ⟪η x • D x, grad φ x⟫_ℝ) (volume : Measure X) :=
      integrable_inner_of_memLp hT2 hgm
    -- the second product lives on the shell
    have hψ : MemLp (fun x => ⟪D x, grad η x⟫_ℝ) 2 ((volume : Measure X).restrict S) := by
      have hae : AEStronglyMeasurable (fun x => ⟪D x, grad η x⟫_ℝ)
          ((volume : Measure X).restrict S) :=
        (hDl.aestronglyMeasurable.inner (grad_continuous' hηs).aestronglyMeasurable).restrict
      refine (memLp_two_iff_integrable_sq hae).2 ?_
      have hc : IntegrableOn (fun _ : X => K * (r⁻¹ * C₃) ^ 2) S volume :=
        integrableOn_const (ne_top_of_le_ne_top hBfin (measure_mono hSB))
      refine hc.mono' (hae.pow 2) ?_
      filter_upwards [ae_restrict_of_ae hDK, ae_restrict_mem hSm] with x hx hxS
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      calc |⟪D x, grad η x⟫_ℝ| ^ 2 ≤ (‖D x‖ * ‖grad η x‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ = ‖D x‖ ^ 2 * ‖grad η x‖ ^ 2 := mul_pow _ _ _
        _ ≤ K * (r⁻¹ * C₃) ^ 2 := mul_le_mul (hx (hBhalf (hSB hxS)))
            (pow_le_pow_left₀ (norm_nonneg _) (hgηb x) 2) (sq_nonneg _) hK0
    have hψn : ∫ x in S, ⟪D x, grad η x⟫_ℝ ^ 2 ≤ K * (r⁻¹ * C₃) ^ 2 * (8 * r ^ 3 * v) := by
      have hc : IntegrableOn (fun _ : X => K * (r⁻¹ * C₃) ^ 2) S volume :=
        integrableOn_const (ne_top_of_le_ne_top hBfin (measure_mono hSB))
      calc ∫ x in S, ⟪D x, grad η x⟫_ℝ ^ 2 ≤ ∫ _x in S, K * (r⁻¹ * C₃) ^ 2 := by
            refine integral_mono_ae hψ.integrable_sq hc ?_
            filter_upwards [ae_restrict_of_ae hDK, ae_restrict_mem hSm] with x hx hxS
            rw [← sq_abs]
            calc |⟪D x, grad η x⟫_ℝ| ^ 2 ≤ (‖D x‖ * ‖grad η x‖) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
              _ = ‖D x‖ ^ 2 * ‖grad η x‖ ^ 2 := mul_pow _ _ _
              _ ≤ K * (r⁻¹ * C₃) ^ 2 := mul_le_mul (hx (hBhalf (hSB hxS)))
                  (pow_le_pow_left₀ (norm_nonneg _) (hgηb x) 2) (sq_nonneg _) hK0
        _ = (volume : Measure X).real S * (K * (r⁻¹ * C₃) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ (8 * r ^ 3 * v) * (K * (r⁻¹ * C₃) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← hBv]; exact measureReal_mono hSB hBfin
        _ = _ := by ring
    have hφS : MemLp (fun x => φ x - m) 2 ((volume : Measure X).restrict S) := by
      have hc : MemLp (fun x => φ x - m) 2 ((volume : Measure X).restrict B) := by
        have : IsFiniteMeasure ((volume : Measure X).restrict B) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        exact ((test_memLp hφ hφc).restrict B).sub (memLp_const m)
      exact hc.mono_measure (Measure.restrict_mono hSB le_rfl)
    have hS2 : ∫ x, (φ x - m) * ⟪D x, grad η x⟫_ℝ =
        ∫ x in S, (φ x - m) * ⟪D x, grad η x⟫_ℝ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hgη0 x hx, inner_zero_right, mul_zero]).symm
    have i2 : Integrable (fun x => (φ x - m) * ⟪D x, grad η x⟫_ℝ) (volume : Measure X) := by
      have h1 : IntegrableOn (fun x => (φ x - m) * ⟪D x, grad η x⟫_ℝ) S volume :=
        hφS.integrable_mul hψ
      rw [← integrableOn_univ]
      exact h1.of_forall_sdiff_eq_zero MeasurableSet.univ fun x hx => by
        rw [hgη0 x hx.2, inner_zero_right, mul_zero]
    have hsum : (∫ x, ⟪η x • D x, grad φ x⟫_ℝ) + ∫ x, (φ x - m) * ⟪D x, grad η x⟫_ℝ = 0 := by
      rw [← integral_add i1 i2, ← h0]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hgp, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have hTg : ⟪T, g⟫_ℝ = -∫ x in S, (φ x - m) * ⟪D x, grad η x⟫_ℝ := by
      rw [← hS2, ← eq_neg_iff_add_eq_zero.2 hsum, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hT2.coeFn_toLp, hgφ] with x h1 h2
      rw [h1, h2]
    have hgS : ∫ x in S, ‖grad φ x‖ ^ 2 = ‖cut S g‖ ^ 2 := by
      rw [cut_norm_sq]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hgφ] with x h1
      rw [h1]
    rw [hTg, neg_sq]
    refine (cauchy_schwarz hφS hψ).trans ?_
    rw [← hgS]
    calc _ ≤ (C₂ * r ^ 2 * ∫ x in S, ‖grad φ x‖ ^ 2) *
          (K * (r⁻¹ * C₃) ^ 2 * (8 * r ^ 3 * v)) :=
          mul_le_mul hm hψn (integral_nonneg fun x => sq_nonneg _) (by positivity)
      _ = _ := by rw [hK']; field_simp
  -- the closure of the gradients
  have hclosed : ∀ g ∈ solᗮ, ⟪T, g⟫_ℝ ^ 2 ≤ K' * ‖cut S g‖ ^ 2 := by
    intro g hg
    rw [show solᗮ = gradients.topologicalClosure from
      Submodule.orthogonal_orthogonal_eq_closure _] at hg
    have hcl : IsClosed {g : Flow | ⟪T, g⟫_ℝ ^ 2 ≤ K' * ‖cut S g‖ ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hsub : (gradients : Set Flow) ⊆ {g : Flow | ⟪T, g⟫_ℝ ^ 2 ≤ K' * ‖cut S g‖ ^ 2} :=
      fun g hg => hsmall g hg
    exact closure_minimal hsub hcl hg
  -- the final estimate
  set G := sol.starProjection f with hG
  have hgo : f - G ∈ solᗮ := sol.sub_starProjection_mem_orthogonal f
  have h1 : ∫ x, ⟪D x, f x⟫_ℝ = ⟪T, G⟫_ℝ + ⟪T, f - G⟫_ℝ := by
    rw [← inner_add_right, add_sub_cancel, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hT2.coeFn_toLp, hf] with x h2 h3
    rw [h2]
    by_cases hx : x ∈ Metric.ball c r
    · rw [hη1 x hx, one_smul]
    · rw [h3 hx, inner_zero_right, inner_zero_right]
  have h2 : ⟪T, G⟫_ℝ ^ 2 ≤ K * (8 * r ^ 3 * v) * ‖G‖ ^ 2 := by
    rw [← sq_abs]
    calc |⟪T, G⟫_ℝ| ^ 2 ≤ (‖T‖ * ‖G‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖T‖ ^ 2 * ‖G‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hTn (sq_nonneg _)
  have h3 : ‖cut S (f - G)‖ ^ 2 ≤ ‖G‖ ^ 2 := by
    rw [cut_norm_sq, sq_integral G]
    have hGi : Integrable (fun x => ‖G x‖ ^ 2) (volume : Measure X) :=
      (Lp.memLp G).integrable_norm_pow (by norm_num)
    calc ∫ x in S, ‖(f - G : Flow) x‖ ^ 2 = ∫ x in S, ‖G x‖ ^ 2 := by
          refine setIntegral_congr_ae hSm ?_
          filter_upwards [hf, Lp.coeFn_sub f G] with x h4 h5 hx
          rw [h5, Pi.sub_apply, h4 (hSr x hx), zero_sub, norm_neg]
      _ ≤ _ := setIntegral_le_integral hGi (Eventually.of_forall fun x => sq_nonneg _)
  have h4 := (hclosed _ hgo).trans (mul_le_mul_of_nonneg_left h3 hK'0)
  rw [h1]
  have h5 : (⟪T, G⟫_ℝ + ⟪T, f - G⟫_ℝ) ^ 2 ≤ 2 * ⟪T, G⟫_ℝ ^ 2 + 2 * ⟪T, f - G⟫_ℝ ^ 2 := by
    nlinarith [sq_nonneg (⟪T, G⟫_ℝ - ⟪T, f - G⟫_ℝ)]
  refine h5.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 zero_le_two)
    (mul_le_mul_of_nonneg_left h4 zero_le_two)).trans (le_of_eq ?_))
  rw [hK', hK]
  field_simp
  ring

end Wake
end

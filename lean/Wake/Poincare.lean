-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Cone

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

private theorem grad_inner {φ : X → ℝ} (x v : X) : ⟪grad φ x, v⟫_ℝ = fderiv ℝ φ x v := by
  have hv : v = ∑ i, v i • unitVec i := by
    ext k; simp [unitVec, Fin.sum_univ_three]; fin_cases k <;> simp
  conv_rhs => rw [hv, map_sum]
  simp [PiLp.inner_apply, grad]

private theorem grad_continuous {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (grad φ) := by
  have h := hφ.continuous_fderiv (by simp)
  unfold grad; fun_prop

private theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : α → ℝ} (hh : MemLp h 2 μ) :
    (∫ x, h x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, h x ^ 2 ∂μ := by
  have m1 : MemLp (fun _ : α => (1 : ℝ)) 2 μ := memLp_const 1
  have hcs := real_inner_mul_inner_self_le (m1.toLp _) (hh.toLp h)
  have e1 : ⟪m1.toLp (fun _ : α => (1 : ℝ)), hh.toLp h⟫_ℝ = ∫ x, h x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [m1.coeFn_toLp, hh.coeFn_toLp] with x ha hb
    rw [ha, hb]; simp
  have e2 : ⟪m1.toLp (fun _ : α => (1 : ℝ)), m1.toLp (fun _ : α => (1 : ℝ))⟫_ℝ =
      μ.real Set.univ := by
    rw [L2.inner_def]
    trans ∫ _ : α, (1 : ℝ) ∂μ
    · refine integral_congr_ae ?_
      filter_upwards [m1.coeFn_toLp] with x ha
      rw [ha]; simp
    · simp
  have e3 : ⟪hh.toLp h, hh.toLp h⟫_ℝ = ∫ x, h x ^ 2 ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x ha
    rw [ha]; simp [sq]
  rw [e1, e2, e3] at hcs
  rwa [sq]

private theorem line_eq (a b : X) (s : ℝ) : (1 - s) • a + s • b = a + s • (b - a) := by
  rw [sub_smul, one_smul, smul_sub]; abel

private theorem segment_point_mem {a b : X} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) • a + s • b ∈ segment ℝ a b :=
  ⟨1 - s, s, sub_nonneg.2 hs.2, hs.1, sub_add_cancel 1 s, rfl⟩

private theorem sq_diff_le_segment {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (a b : X) {L : ℝ}
    (hL : ‖a - b‖ ≤ L) :
    (f a - f b) ^ 2 ≤ L ^ 2 * ∫ s in Set.Icc (0 : ℝ) 1, ‖grad f ((1 - s) • a + s • b)‖ ^ 2 := by
  have hL0 : 0 ≤ L := (norm_nonneg (a - b)).trans hL
  set γ : ℝ → X := fun s => a + s • (b - a)
  set g' : ℝ → ℝ := fun s => ⟪grad f (γ s), b - a⟫_ℝ
  have hγc : Continuous γ := by fun_prop
  have hgc : Continuous (grad f) := grad_continuous hf
  have hg'c : Continuous g' := by fun_prop
  have hder (s : ℝ) : HasDerivAt (fun t => f (γ t)) (g' s) s := by
    have h1 : HasDerivAt γ (b - a) s := by
      simpa [γ] using ((hasDerivAt_id s).smul_const (b - a)).const_add a
    have h2 : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ s) (b - a)) s :=
      (hf.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s h1
    have hg' : g' s = fderiv ℝ f (γ s) (b - a) := grad_inner _ _
    rw [hg']
    exact h2
  have hsub : f b - f a = ∫ s in Set.Icc (0 : ℝ) 1, g' s := by
    have h0 : γ 0 = a := by simp [γ]
    have h1 : γ 1 = b := by simp [γ]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
      (hg'c.intervalIntegrable 0 1)
    simpa [h0, h1] using hi.symm
  have : Fact (volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hm : MemLp g' 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [memLp_two_iff_integrable_sq hg'c.aestronglyMeasurable]
    exact (hg'c.pow 2).continuousOn.integrableOn_Icc
  have hcs := sq_integral_le hm
  simp only [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le zero_le_one,
    sub_zero, one_mul] at hcs
  have hba : ‖b - a‖ ≤ L := by rwa [norm_sub_rev]
  have hpt (s : ℝ) : g' s ^ 2 ≤ L ^ 2 * ‖grad f ((1 - s) • a + s • b)‖ ^ 2 := by
    have h1 : |g' s| ≤ L * ‖grad f (γ s)‖ := by
      calc |g' s| ≤ ‖grad f (γ s)‖ * ‖b - a‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖grad f (γ s)‖ * L := mul_le_mul_of_nonneg_left hba (norm_nonneg _)
        _ = L * ‖grad f (γ s)‖ := mul_comm _ _
    have h2 : |g' s| ^ 2 ≤ (L * ‖grad f (γ s)‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa only [sq_abs, mul_pow, γ, ← line_eq a b s] using h2
  calc (f a - f b) ^ 2 = (f b - f a) ^ 2 := by ring
    _ = (∫ s in Set.Icc (0 : ℝ) 1, g' s) ^ 2 := by rw [hsub]
    _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, g' s ^ 2 := hcs
    _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, L ^ 2 * ‖grad f ((1 - s) • a + s • b)‖ ^ 2 := by
      refine setIntegral_mono (hg'c.pow 2).continuousOn.integrableOn_Icc ?_ hpt
      exact ((Continuous.const_mul (by fun_prop) (L ^ 2)).continuousOn).integrableOn_Icc
    _ = L ^ 2 * ∫ s in Set.Icc (0 : ℝ) 1, ‖grad f ((1 - s) • a + s • b)‖ ^ 2 :=
      integral_const_mul _ _

private theorem lintegral_affine_le (Φ : X → ℝ≥0∞) {r : ℝ} (hr : 1 / 2 ≤ r) (c : X) :
    ∫⁻ x : X, Φ (c + r • x) ≤ 8 * ∫⁻ x : X, Φ x := by
  have hrpos : 0 < r := by linarith
  have hr0 : r ≠ 0 := hrpos.ne'
  let u : ℝˣ := (isUnit_iff_ne_zero.2 hr0).unit
  have hu : (⇑(Homeomorph.smul u) : X → X) = fun x => r • x := by
    funext x
    change (u : ℝ) • x = r • x
    rw [IsUnit.unit_spec]
  have h1 : ∫⁻ x : X, Φ (c + r • x) =
      ∫⁻ y : X, Φ (c + y) ∂Measure.map (fun x : X => r • x) volume := by
    have := (lintegral_map_equiv (μ := volume) (fun y : X => Φ (c + y))
      (Homeomorph.smul u).toMeasurableEquiv).symm
    simpa only [Homeomorph.toMeasurableEquiv_coe, hu] using this
  rw [h1, Measure.map_addHaar_smul volume hr0, lintegral_smul_measure, finrank_euclideanSpace_fin]
  have h2 : ∫⁻ y : X, Φ (c + y) = ∫⁻ z : X, Φ z := by
    have := (lintegral_map_equiv (μ := volume) Φ (MeasurableEquiv.addLeft c)).symm
    simpa [MeasurableEquiv.coe_addLeft, map_add_left_eq_self] using this
  rw [h2]
  have hr3 : (1 / 8 : ℝ) ≤ r ^ 3 := by
    calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
  have hinv : |(r ^ 3)⁻¹| ≤ 8 := by
    rw [abs_of_pos (inv_pos.2 (pow_pos hrpos 3))]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8) hr3
    norm_num at this
    exact this
  have h8 : ENNReal.ofReal |(r ^ 3)⁻¹| ≤ 8 := by
    calc ENNReal.ofReal |(r ^ 3)⁻¹| ≤ ENNReal.ofReal 8 := ENNReal.ofReal_le_ofReal hinv
      _ = 8 := by norm_num
  exact mul_le_mul_of_nonneg_right h8 zero_le

private theorem inner_sq_diff_continuous {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    {B : Set X} (hBb : Bornology.IsBounded B) :
    Continuous (fun a : X => ∫ b in B, (f a - f b) ^ 2) := by
  have hK : IsCompact (closure B) := hBb.isCompact_closure
  have hi1 : IntegrableOn (fun _ : X => (1 : ℝ)) B volume :=
    (continuousOn_const.integrableOn_compact hK).mono_set subset_closure
  have hif : IntegrableOn f B volume :=
    (hf.continuous.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hif2 : IntegrableOn (fun b => f b ^ 2) B volume :=
    ((hf.continuous.pow 2).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have heq : (fun a : X => ∫ b in B, (f a - f b) ^ 2) =
      fun a : X => f a ^ 2 * volume.real B - 2 * f a * (∫ b in B, f b) + ∫ b in B, f b ^ 2 := by
    funext a
    have hadd := integral_add ((hi1.const_mul (f a ^ 2)).sub (hif.const_mul (2 * f a))) hif2
    have hsub := integral_sub (hi1.const_mul (f a ^ 2)) (hif.const_mul (2 * f a))
    simp only [Pi.sub_apply] at hadd hsub
    have hrew : (fun b : X => (f a - f b) ^ 2) =
        fun b : X => (f a ^ 2 * 1 - 2 * f a * f b) + f b ^ 2 := by
      funext b; ring
    rw [hrew, hadd, hsub, integral_const_mul, integral_const_mul, setIntegral_one_eq_measureReal]
  rw [heq]
  have hfc := hf.continuous
  fun_prop

/-- A smooth function on a set that is star-shaped with respect to a ball: double integral
of squared differences. -/
theorem star_difference {A B G : Set X} {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hG : IsOpen G) (hGb : Bornology.IsBounded G) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAG : A ⊆ G) (hBG : B ⊆ G) (hseg : ∀ a ∈ A, ∀ b ∈ B, segment ℝ a b ⊆ G)
    {L : ℝ} (hL : ∀ a ∈ G, ∀ b ∈ G, ‖a - b‖ ≤ L) :
    ∫ a in A, ∫ b in B, (f a - f b) ^ 2 ≤
      8 * L ^ 2 * (volume.real A + volume.real B) * ∫ x in G, ‖grad f x‖ ^ 2 := by
  have hKG : IsCompact (closure G) := hGb.isCompact_closure
  have hvolG : volume (closure G) < ⊤ := hKG.measure_lt_top
  have hvolA : volume A < ⊤ := (measure_mono (hAG.trans subset_closure)).trans_lt hvolG
  have hvolB : volume B < ⊤ := (measure_mono (hBG.trans subset_closure)).trans_lt hvolG
  have : Fact (volume A < ⊤) := ⟨hvolA⟩
  have : Fact (volume B < ⊤) := ⟨hvolB⟩
  have hgc : Continuous (grad f) := grad_continuous hf
  have hGi : IntegrableOn (fun x => ‖grad f x‖ ^ 2) G volume :=
    (((hgc.norm).pow 2).continuousOn.integrableOn_compact hKG).mono_set subset_closure
  let Φ : X → ℝ≥0∞ := G.indicator (fun x => ENNReal.ofReal (‖grad f x‖ ^ 2))
  have hΦm : Measurable Φ :=
    (((hgc.norm.pow 2).measurable.ennreal_ofReal).indicator hG.measurableSet)
  have hΦ_int : ∫⁻ x, Φ x = ENNReal.ofReal (∫ x in G, ‖grad f x‖ ^ 2) := by
    rw [lintegral_indicator hG.measurableSet,
      ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall fun _ => sq_nonneg _)]
  -- Convert the LHS double Bochner integral to an iterated lintegral
  have hinner_c : Continuous (fun a : X => ∫ b in B, (f a - f b) ^ 2) :=
    inner_sq_diff_continuous hf (hGb.subset hBG)
  have hinner_i : IntegrableOn (fun a : X => ∫ b in B, (f a - f b) ^ 2) A volume :=
    (hinner_c.continuousOn.integrableOn_compact hKG).mono_set (hAG.trans subset_closure)
  have hLHS : ENNReal.ofReal (∫ a in A, ∫ b in B, (f a - f b) ^ 2) =
      ∫⁻ a in A, ∫⁻ b in B, ENNReal.ofReal ((f a - f b) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hinner_i
      (Eventually.of_forall fun a => integral_nonneg fun b => sq_nonneg _)]
    refine lintegral_congr fun a => ?_
    have hbi : IntegrableOn (fun b => (f a - f b) ^ 2) B volume :=
      (((continuous_const.sub hf.continuous).pow 2).continuousOn.integrableOn_compact hKG).mono_set
        (hBG.trans subset_closure)
    exact ofReal_integral_eq_lintegral_ofReal hbi (Eventually.of_forall fun _ => sq_nonneg _)
  -- Pointwise bound on A × B
  have hpt : ∀ a ∈ A, ∀ b ∈ B, ENNReal.ofReal ((f a - f b) ^ 2) ≤
      ENNReal.ofReal (L ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) 1, Φ ((1 - s) • a + s • b) := by
    intro a ha b hb
    have h1 := ENNReal.ofReal_le_ofReal (sq_diff_le_segment hf a b (hL a (hAG ha) b (hBG hb)))
    rw [ENNReal.ofReal_mul (sq_nonneg L)] at h1
    have hsi : IntegrableOn (fun s : ℝ => ‖grad f ((1 - s) • a + s • b)‖ ^ 2)
        (Set.Icc (0 : ℝ) 1) volume :=
      ((Continuous.pow (Continuous.norm (hgc.comp (by fun_prop))) 2).continuousOn).integrableOn_Icc
    rw [ofReal_integral_eq_lintegral_ofReal hsi (Eventually.of_forall fun _ => sq_nonneg _)] at h1
    have heq : ∫⁻ s in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (‖grad f ((1 - s) • a + s • b)‖ ^ 2) =
        ∫⁻ s in Set.Icc (0 : ℝ) 1, Φ ((1 - s) • a + s • b) :=
      setLIntegral_congr_fun measurableSet_Icc fun s hs =>
        (Set.indicator_of_mem (hseg a ha b hb (segment_point_mem hs))
          (fun x => ENNReal.ofReal (‖grad f x‖ ^ 2))).symm
    rwa [heq] at h1
  -- Integrate pointwise bound over A and B
  have hstep1 : (∫⁻ a in A, ∫⁻ b in B, ENNReal.ofReal ((f a - f b) ^ 2)) ≤
      ENNReal.ofReal (L ^ 2) *
        ∫⁻ a in A, ∫⁻ b in B, ∫⁻ s in Set.Icc (0 : ℝ) 1, Φ ((1 - s) • a + s • b) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hA fun a ha => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' hB fun b hb => hpt a ha b hb
  -- Swap integrals so s is outermost
  have hswap1 : (∫⁻ a in A, ∫⁻ b in B, ∫⁻ s in Set.Icc (0 : ℝ) 1, Φ ((1 - s) • a + s • b)) =
      ∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ a in A, ∫⁻ b in B, Φ ((1 - s) • a + s • b) := by
    have hsub (a : X) :
        (∫⁻ b in B, ∫⁻ s in Set.Icc (0 : ℝ) 1, Φ ((1 - s) • a + s • b)) =
        ∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ b in B, Φ ((1 - s) • a + s • b) := by
      have hm : Measurable (fun p : X × ℝ => Φ ((1 - p.2) • a + p.2 • p.1)) :=
        hΦm.comp (show Continuous fun p : X × ℝ => (1 - p.2) • a + p.2 • p.1 by fun_prop).measurable
      exact lintegral_lintegral_swap hm.aemeasurable
    simp_rw [hsub]
    have hm2 : Measurable (fun q : (X × ℝ) × X => Φ ((1 - q.1.2) • q.1.1 + q.1.2 • q.2)) :=
      hΦm.comp (show Continuous fun q : (X × ℝ) × X => (1 - q.1.2) • q.1.1 + q.1.2 • q.2 by
        fun_prop).measurable
    exact lintegral_lintegral_swap (hm2.lintegral_prod_right').aemeasurable
  -- Split [0, 1] into [0, 1/2] and (1/2, 1]
  let J : ℝ → ℝ≥0∞ := fun s => ∫⁻ a in A, ∫⁻ b in B, Φ ((1 - s) • a + s • b)
  have hsplit : ∫⁻ s in Set.Icc (0 : ℝ) 1, J s =
      (∫⁻ s in Set.Icc (0 : ℝ) (1 / 2), J s) + ∫⁻ s in Set.Ioc (1 / 2 : ℝ) 1, J s := by
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2 : ℝ) 1 :=
      (Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2 : ℝ) 1) := by
      rw [Set.disjoint_left]
      intro s hs1 hs2; linarith [hs1.2, hs2.1]
    rw [hunion, lintegral_union measurableSet_Ioc hdisj]
  -- Bound on [0, 1/2]
  have hhalf1 : ∫⁻ s in Set.Icc (0 : ℝ) (1 / 2), J s ≤ 8 * volume B * ∫⁻ x, Φ x := by
    have hsbound : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), J s ≤ 8 * volume B * ∫⁻ x, Φ x := by
      intro s hs
      have hsw : J s = ∫⁻ b in B, ∫⁻ a in A, Φ ((1 - s) • a + s • b) := by
        have hm : Measurable (fun p : X × X => Φ ((1 - s) • p.1 + s • p.2)) :=
          hΦm.comp (show Continuous fun p : X × X => (1 - s) • p.1 + s • p.2 by fun_prop).measurable
        exact lintegral_lintegral_swap hm.aemeasurable
      rw [hsw]
      calc ∫⁻ b in B, ∫⁻ a in A, Φ ((1 - s) • a + s • b)
          ≤ ∫⁻ _ in B, (8 * ∫⁻ x, Φ x) := by
            refine setLIntegral_mono' hB fun b _ => ?_
            refine (setLIntegral_le_lintegral A _).trans ?_
            simpa [add_comm] using lintegral_affine_le Φ (by linarith [hs.2]) (s • b)
        _ = 8 * volume B * ∫⁻ x, Φ x := by
            rw [setLIntegral_const]; ring
    calc ∫⁻ s in Set.Icc (0 : ℝ) (1 / 2), J s
        ≤ ∫⁻ _ in Set.Icc (0 : ℝ) (1 / 2), (8 * volume B * ∫⁻ x, Φ x) :=
          setLIntegral_mono' measurableSet_Icc hsbound
      _ = (8 * volume B * ∫⁻ x, Φ x) * volume (Set.Icc (0 : ℝ) (1 / 2)) :=
          setLIntegral_const _ _
      _ ≤ (8 * volume B * ∫⁻ x, Φ x) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [Real.volume_Icc]
          calc ENNReal.ofReal (1 / 2 - 0) ≤ ENNReal.ofReal 1 :=
                ENNReal.ofReal_le_ofReal (by norm_num)
            _ = 1 := ENNReal.ofReal_one
      _ = 8 * volume B * ∫⁻ x, Φ x := mul_one _
  -- Bound on (1/2, 1]
  have hhalf2 : ∫⁻ s in Set.Ioc (1 / 2 : ℝ) 1, J s ≤ 8 * volume A * ∫⁻ x, Φ x := by
    have hsbound : ∀ s ∈ Set.Ioc (1 / 2 : ℝ) 1, J s ≤ 8 * volume A * ∫⁻ x, Φ x := by
      intro s hs
      calc ∫⁻ a in A, ∫⁻ b in B, Φ ((1 - s) • a + s • b)
          ≤ ∫⁻ _ in A, (8 * ∫⁻ x, Φ x) := by
            refine setLIntegral_mono' hA fun a _ => ?_
            refine (setLIntegral_le_lintegral B _).trans ?_
            exact lintegral_affine_le Φ (by linarith [hs.1]) ((1 - s) • a)
        _ = 8 * volume A * ∫⁻ x, Φ x := by
            rw [setLIntegral_const]; ring
    calc ∫⁻ s in Set.Ioc (1 / 2 : ℝ) 1, J s
        ≤ ∫⁻ _ in Set.Ioc (1 / 2 : ℝ) 1, (8 * volume A * ∫⁻ x, Φ x) :=
          setLIntegral_mono' measurableSet_Ioc hsbound
      _ = (8 * volume A * ∫⁻ x, Φ x) * volume (Set.Ioc (1 / 2 : ℝ) 1) :=
          setLIntegral_const _ _
      _ ≤ (8 * volume A * ∫⁻ x, Φ x) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [Real.volume_Ioc]
          calc ENNReal.ofReal (1 - 1 / 2) ≤ ENNReal.ofReal 1 :=
                ENNReal.ofReal_le_ofReal (by norm_num)
            _ = 1 := ENNReal.ofReal_one
      _ = 8 * volume A * ∫⁻ x, Φ x := mul_one _
  -- Combine and convert back to ℝ
  have hRHS_nn : 0 ≤ 8 * L ^ 2 * (volume.real A + volume.real B) * ∫ x in G, ‖grad f x‖ ^ 2 := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L))
      (add_nonneg measureReal_nonneg measureReal_nonneg))
      (integral_nonneg fun _ => sq_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn, hLHS]
  have hRHS : ENNReal.ofReal
      (8 * L ^ 2 * (volume.real A + volume.real B) * ∫ x in G, ‖grad f x‖ ^ 2) =
      ENNReal.ofReal (L ^ 2) * (8 * (volume A + volume B) * ∫⁻ x, Φ x) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L))
          (add_nonneg measureReal_nonneg measureReal_nonneg)),
        ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg L)),
        ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
        measureReal_def, measureReal_def,
        ENNReal.ofReal_toReal hvolA.ne, ENNReal.ofReal_toReal hvolB.ne,
        ← hΦ_int]
    have h8 : ENNReal.ofReal 8 = (8 : ℝ≥0∞) := by norm_num
    rw [h8]; ring
  rw [hRHS]
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  rw [hswap1, hsplit]
  calc (∫⁻ s in Set.Icc (0 : ℝ) (1 / 2), J s) + ∫⁻ s in Set.Ioc (1 / 2 : ℝ) 1, J s
      ≤ 8 * volume B * (∫⁻ x, Φ x) + 8 * volume A * ∫⁻ x, Φ x := add_le_add hhalf1 hhalf2
    _ = 8 * (volume A + volume B) * ∫⁻ x, Φ x := by ring

private theorem local_star {G : Set X} (hG : IsOpen G) (hl : LocalCone G) {p : X}
    (hp : p ∈ closure G) :
    ∃ (r : ℝ) (q : X) (ρ : ℝ), 0 < r ∧ 0 < ρ ∧ Metric.ball q ρ ⊆ G ∧
      ∀ a ∈ G ∩ Metric.ball p r, ∀ b ∈ Metric.ball q ρ, segment ℝ a b ⊆ G := by
  have hp' : p ∈ G ∪ frontier G := by
    rw [closure_eq_interior_union_frontier, hG.interior_eq] at hp
    exact hp
  rcases hp' with hpG | hpF
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hG p hpG
    refine ⟨r, p, r, hr, hr, hsub, fun a ha b hb => ?_⟩
    exact ((convex_ball p r).segment_subset ha.2 hb).trans hsub
  · obtain ⟨d, r₀, δ, ε, hr₀, hδ, hε, hcone⟩ := hl p hpF
    let t₀ : ℝ := ε / 2
    let ρ : ℝ := t₀ * δ / 2
    let r : ℝ := min r₀ ρ
    let q : X := p + t₀ • d
    have ht₀ : 0 < t₀ := half_pos hε
    have hρ : 0 < ρ := half_pos (mul_pos ht₀ hδ)
    have hr : 0 < r := lt_min hr₀ hρ
    have hseg : ∀ a ∈ G ∩ Metric.ball p r, ∀ b ∈ Metric.ball q ρ, segment ℝ a b ⊆ G := by
      intro a ha b hb x hx
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
      have hu_eq : u = 1 - v := by linarith
      rw [hu_eq, line_eq]
      rcases eq_or_lt_of_le hv with rfl | hvpos
      · simp [ha.1]
      · have hv1 : v ≤ 1 := by linarith
        let z : X := t₀⁻¹ • (b - a)
        have ha_cone : a ∈ closure G ∩ Metric.ball p r₀ :=
          ⟨subset_closure ha.1, Metric.ball_subset_ball (min_le_left _ _) ha.2⟩
        have ht_cone : v * t₀ ∈ Set.Ioo 0 ε := by
          refine ⟨mul_pos hvpos ht₀, ?_⟩
          calc v * t₀ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hv1 ht₀.le
            _ < ε := by linarith
        have hz_cone : z ∈ Metric.ball d δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hzd : z - d = t₀⁻¹ • ((b - q) - (a - p)) := by
            have h1 : (b - q) - (a - p) = (b - a) - t₀ • d := by dsimp [q]; abel
            rw [h1, smul_sub, smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul]
          have hbq : ‖b - q‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hb
          have ha' : ‖a - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ha.2
          have hap : ‖a - p‖ < ρ := ha'.trans_le (min_le_right _ _)
          have hdiff : ‖(b - q) - (a - p)‖ < t₀ * δ := by
            calc ‖(b - q) - (a - p)‖ ≤ ‖b - q‖ + ‖a - p‖ := norm_sub_le _ _
              _ < ρ + ρ := add_lt_add hbq hap
              _ = t₀ * δ := by dsimp [ρ]; ring
          rw [hzd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht₀)]
          calc t₀⁻¹ * ‖(b - q) - (a - p)‖ < t₀⁻¹ * (t₀ * δ) :=
                mul_lt_mul_of_pos_left hdiff (inv_pos.2 ht₀)
            _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ ht₀.ne', one_mul]
        have hx_eq : a + v • (b - a) = a + (v * t₀) • z := by
          dsimp [z]
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ ht₀.ne', mul_one]
        rw [hx_eq]
        exact hcone a ha_cone (v * t₀) ht_cone z hz_cone
    have hBG : Metric.ball q ρ ⊆ G := by
      obtain ⟨a, haN, haG⟩ :=
        mem_closure_iff.1 hp (Metric.ball p r) Metric.isOpen_ball (Metric.mem_ball_self hr)
      intro b hb
      exact hseg a ⟨haG, haN⟩ b hb (right_mem_segment ℝ a b)
    exact ⟨r, q, ρ, hr, hρ, hBG, hseg⟩

private def setAvg (B : Set X) (f : X → ℝ) : ℝ := (volume.real B)⁻¹ * ∫ b in B, f b

private theorem local_avg_bound {G : Set X} (hG : IsOpen G) (hGb : Bornology.IsBounded G)
    {L : ℝ} (hL : ∀ a ∈ G, ∀ b ∈ G, ‖a - b‖ ≤ L) (hl : LocalCone G) {p : X}
    (hp : p ∈ closure G) :
    ∃ (N B : Set X) (K : ℝ), IsOpen N ∧ p ∈ N ∧ 0 ≤ K ∧
      ∀ f : X → ℝ, ContDiff ℝ ∞ f →
        ∫ a in G ∩ N, (f a - setAvg B f) ^ 2 ≤ K * ∫ x in G, ‖grad f x‖ ^ 2 := by
  obtain ⟨r, q, ρ, hr, hρ, hBG, hseg⟩ := local_star hG hl hp
  let N : Set X := Metric.ball p r
  let B : Set X := Metric.ball q ρ
  let U : Set X := G ∩ N
  have hB_pos : 0 < volume B :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hρ)
  have hB_top : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hvB : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_top.ne
  let K : ℝ := (volume.real B)⁻¹ * (8 * L ^ 2 * (volume.real U + volume.real B))
  have hK_nn : 0 ≤ K :=
    mul_nonneg (inv_nonneg.2 hvB.le) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L))
      (add_nonneg measureReal_nonneg measureReal_nonneg))
  refine ⟨N, B, K, Metric.isOpen_ball, Metric.mem_ball_self hr, hK_nn, ?_⟩
  intro f hf
  have : Fact (volume B < ⊤) := ⟨hB_top⟩
  have hKB : IsCompact (closure B) := Metric.isBounded_ball.isCompact_closure
  have hKG : IsCompact (closure G) := hGb.isCompact_closure
  have hif : IntegrableOn f B volume :=
    (hf.continuous.continuousOn.integrableOn_compact hKB).mono_set subset_closure
  have hpt (a : X) : (f a - setAvg B f) ^ 2 ≤ (volume.real B)⁻¹ * ∫ b in B, (f a - f b) ^ 2 := by
    have hi1 : IntegrableOn (fun _ : X => f a) B volume :=
      (continuousOn_const.integrableOn_compact hKB).mono_set subset_closure
    have hc_sub : Continuous (fun b : X => f a - f b) := continuous_const.sub hf.continuous
    have hm : MemLp (fun b => f a - f b) 2 (volume.restrict B) := by
      rw [memLp_two_iff_integrable_sq hc_sub.aestronglyMeasurable]
      exact ((hc_sub.pow 2).continuousOn.integrableOn_compact hKB).mono_set subset_closure
    have hcs := sq_integral_le hm
    rw [measureReal_restrict_apply_univ] at hcs
    have hsub := integral_sub hi1 hif
    simp only [setIntegral_const, smul_eq_mul] at hsub
    have hid : ∫ b in B, (f a - f b) = volume.real B * (f a - setAvg B f) := by
      rw [hsub]
      dsimp [setAvg]
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hvB.ne', one_mul]
    rw [hid, mul_pow] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (volume.real B)⁻¹)
    have hLHS : (volume.real B)⁻¹ ^ 2 * (volume.real B ^ 2 * (f a - setAvg B f) ^ 2) =
        (f a - setAvg B f) ^ 2 := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hvB.ne', one_pow, one_mul]
    have hRHS : (volume.real B)⁻¹ ^ 2 * (volume.real B * ∫ b in B, (f a - f b) ^ 2) =
        (volume.real B)⁻¹ * ∫ b in B, (f a - f b) ^ 2 := by
      have := hvB.ne'
      field_simp
    rwa [hLHS, hRHS] at hmul
  have hi_lhs : IntegrableOn (fun a => (f a - setAvg B f) ^ 2) U volume :=
    (((hf.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact hKG).mono_set
      (Set.inter_subset_left.trans subset_closure)
  have hi_rhs : IntegrableOn (fun a => (volume.real B)⁻¹ * ∫ b in B, (f a - f b) ^ 2) U volume :=
    ((((inner_sq_diff_continuous hf Metric.isBounded_ball).const_mul
      _).continuousOn).integrableOn_compact hKG).mono_set
      (Set.inter_subset_left.trans subset_closure)
  calc ∫ a in U, (f a - setAvg B f) ^ 2
      ≤ ∫ a in U, (volume.real B)⁻¹ * ∫ b in B, (f a - f b) ^ 2 :=
        setIntegral_mono hi_lhs hi_rhs hpt
    _ = (volume.real B)⁻¹ * ∫ a in U, ∫ b in B, (f a - f b) ^ 2 :=
        integral_const_mul _ _
    _ ≤ (volume.real B)⁻¹ *
          ((8 * L ^ 2 * (volume.real U + volume.real B)) * ∫ x in G, ‖grad f x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hvB.le)
        exact star_difference hf hG hGb (hG.inter Metric.isOpen_ball).measurableSet
          Metric.isOpen_ball.measurableSet Set.inter_subset_left hBG hseg hL
    _ = K * ∫ x in G, ‖grad f x‖ ^ 2 := by dsimp [K]; ring

private theorem overlap_step {G U₁ U₂ : Set X} (hGb : Bornology.IsBounded G)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU₁G : U₁ ⊆ G) (hU₂G : U₂ ⊆ G)
    (hne : (U₁ ∩ U₂).Nonempty) {c₁ c₂ : (X → ℝ) → ℝ} {K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hb₁ : ∀ f : X → ℝ, ContDiff ℝ ∞ f →
      ∫ x in U₁, (f x - c₁ f) ^ 2 ≤ K₁ * ∫ x in G, ‖grad f x‖ ^ 2)
    (hb₂ : ∀ f : X → ℝ, ContDiff ℝ ∞ f →
      ∫ x in U₂, (f x - c₂ f) ^ 2 ≤ K₂ * ∫ x in G, ‖grad f x‖ ^ 2) :
    ∃ K₂' : ℝ, 0 ≤ K₂' ∧ ∀ f : X → ℝ, ContDiff ℝ ∞ f →
      ∫ x in U₂, (f x - c₁ f) ^ 2 ≤ K₂' * ∫ x in G, ‖grad f x‖ ^ 2 := by
  let V : Set X := U₁ ∩ U₂
  have hKG : IsCompact (closure G) := hGb.isCompact_closure
  have hV_pos : 0 < volume V := (hU₁.inter hU₂).measure_pos volume hne
  have hV_top : volume V < ⊤ :=
    (measure_mono (Set.inter_subset_left.trans (hU₁G.trans subset_closure))).trans_lt
      hKG.measure_lt_top
  have hv : 0 < volume.real V := ENNReal.toReal_pos hV_pos.ne' hV_top.ne
  let K₂' : ℝ := 2 * K₂ + 2 * volume.real U₂ * ((volume.real V)⁻¹ * (2 * K₁ + 2 * K₂))
  have hK₂' : 0 ≤ K₂' := by positivity
  refine ⟨K₂', hK₂', ?_⟩
  intro f hf
  let E : ℝ := ∫ x in G, ‖grad f x‖ ^ 2
  have hi_c1 : ∀ S ⊆ G, IntegrableOn (fun x => (f x - c₁ f) ^ 2) S volume := fun S hSG =>
    (((hf.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact hKG).mono_set
      (hSG.trans subset_closure)
  have hi_c2 : ∀ S ⊆ G, IntegrableOn (fun x => (f x - c₂ f) ^ 2) S volume := fun S hSG =>
    (((hf.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact hKG).mono_set
      (hSG.trans subset_closure)
  have hi_const : ∀ (a : ℝ) (S : Set X), S ⊆ G → IntegrableOn (fun _ : X => a) S volume :=
    fun a S hSG => (continuousOn_const.integrableOn_compact hKG).mono_set (hSG.trans subset_closure)
  -- Bound (c₂ f - c₁ f)^2 on V = U₁ ∩ U₂
  have hVG : V ⊆ G := Set.inter_subset_left.trans hU₁G
  have hdiff_c : (c₂ f - c₁ f) ^ 2 ≤ (volume.real V)⁻¹ * (2 * K₁ + 2 * K₂) * E := by
    have hV_int : volume.real V * (c₂ f - c₁ f) ^ 2 ≤ (2 * K₁ + 2 * K₂) * E := by
      have h1 : volume.real V * (c₂ f - c₁ f) ^ 2 = ∫ _ in V, (c₂ f - c₁ f) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
      have h2 : ∫ _ in V, (c₂ f - c₁ f) ^ 2 ≤
          ∫ x in V, (2 * (f x - c₁ f) ^ 2 + 2 * (f x - c₂ f) ^ 2) := by
        refine setIntegral_mono (hi_const _ V hVG)
          (((hi_c1 V hVG).const_mul 2).add ((hi_c2 V hVG).const_mul 2)) fun x => ?_
        nlinarith [sq_nonneg ((f x - c₁ f) + (f x - c₂ f))]
      have h3 : ∫ x in V, (2 * (f x - c₁ f) ^ 2 + 2 * (f x - c₂ f) ^ 2) =
          2 * (∫ x in V, (f x - c₁ f) ^ 2) + 2 * ∫ x in V, (f x - c₂ f) ^ 2 := by
        have ha := integral_add ((hi_c1 V hVG).const_mul 2) ((hi_c2 V hVG).const_mul 2)
        rw [ha, integral_const_mul, integral_const_mul]
      have h4 : ∫ x in V, (f x - c₁ f) ^ 2 ≤ K₁ * E :=
        (setIntegral_mono_set (hi_c1 U₁ hU₁G) (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall Set.inter_subset_left)).trans (hb₁ f hf)
      have h5 : ∫ x in V, (f x - c₂ f) ^ 2 ≤ K₂ * E :=
        (setIntegral_mono_set (hi_c2 U₂ hU₂G) (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall Set.inter_subset_right)).trans (hb₂ f hf)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hV_int (inv_nonneg.2 hv.le)
    rw [← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul, ← mul_assoc] at hmul
    exact hmul
  -- Bound ∫_{U₂} (f x - c₁ f)^2
  calc ∫ x in U₂, (f x - c₁ f) ^ 2
      ≤ ∫ x in U₂, (2 * (f x - c₂ f) ^ 2 + 2 * (c₂ f - c₁ f) ^ 2) := by
        refine setIntegral_mono (hi_c1 U₂ hU₂G)
          (((hi_c2 U₂ hU₂G).const_mul 2).add (hi_const _ U₂ hU₂G)) fun x => ?_
        nlinarith [sq_nonneg ((f x - c₂ f) - (c₂ f - c₁ f))]
    _ = 2 * (∫ x in U₂, (f x - c₂ f) ^ 2) + 2 * volume.real U₂ * (c₂ f - c₁ f) ^ 2 := by
        have ha := integral_add ((hi_c2 U₂ hU₂G).const_mul 2)
          (hi_const (2 * (c₂ f - c₁ f) ^ 2) U₂ hU₂G)
        rw [ha, integral_const_mul, setIntegral_const, smul_eq_mul]
        ring
    _ ≤ 2 * (K₂ * E) + 2 * volume.real U₂ * ((volume.real V)⁻¹ * (2 * K₁ + 2 * K₂) * E) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hb₂ f hf) (by norm_num)) ?_
        exact mul_le_mul_of_nonneg_left hdiff_c (mul_nonneg (by norm_num) measureReal_nonneg)
    _ = K₂' * E := by dsimp [K₂']; ring

/-- The Poincaré–Wirtinger inequality on a bounded connected open set with the cone property. -/
theorem poincare_wirtinger {G : Set X} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (hc : IsConnected G) (hl : LocalCone G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, ContDiff ℝ ∞ f →
      ∃ c : ℝ, ∫ x in G, (f x - c) ^ 2 ≤ C * ∫ x in G, ‖grad f x‖ ^ 2 := by
  classical
  obtain ⟨C₀, hC₀⟩ := Metric.isBounded_iff.1 hb
  let L : ℝ := max C₀ 0
  have hL : ∀ a ∈ G, ∀ b ∈ G, ‖a - b‖ ≤ L := fun a ha b hb => by
    rw [← dist_eq_norm]
    exact (hC₀ ha hb).trans (le_max_left _ _)
  have hKG : IsCompact (closure G) := hb.isCompact_closure
  have hloc (i : closure G) := local_avg_bound hG hb hL hl i.2
  let N (i : closure G) : Set X := (hloc i).choose
  let B (i : closure G) : Set X := (hloc i).choose_spec.choose
  let K (i : closure G) : ℝ := (hloc i).choose_spec.choose_spec.choose
  have hN_open (i : closure G) : IsOpen (N i) := (hloc i).choose_spec.choose_spec.choose_spec.1
  have hiN (i : closure G) : (i : X) ∈ N i := (hloc i).choose_spec.choose_spec.choose_spec.2.1
  have hK_nn (i : closure G) : 0 ≤ K i := (hloc i).choose_spec.choose_spec.choose_spec.2.2.1
  have hK_bd (i : closure G) : ∀ f : X → ℝ, ContDiff ℝ ∞ f →
      ∫ a in G ∩ N i, (f a - setAvg (B i) f) ^ 2 ≤ K i * ∫ x in G, ‖grad f x‖ ^ 2 :=
    (hloc i).choose_spec.choose_spec.choose_spec.2.2.2
  have hcov : closure G ⊆ ⋃ i : closure G, N i :=
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hiN ⟨x, hx⟩⟩
  obtain ⟨d, hd⟩ := hKG.elim_finite_subcover N hN_open hcov
  let U (i : closure G) : Set X := G ∩ N i
  have hU_open (i : closure G) : IsOpen (U i) := hG.inter (hN_open i)
  let S : Finset (closure G) := d.filter (fun i => (U i).Nonempty)
  have hGU : G = ⋃ i ∈ S, U i := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, U, S]
    constructor
    · intro hx
      have hxc := hd (subset_closure hx)
      simp only [Set.mem_iUnion] at hxc
      obtain ⟨i, hid, hxi⟩ := hxc
      exact ⟨i, ⟨hid, ⟨x, hx, hxi⟩⟩, hx, hxi⟩
    · rintro ⟨i, _, hx, _⟩
      exact hx
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hc.nonempty
    rw [hGU] at hx₀
    simp only [Set.mem_iUnion] at hx₀
    obtain ⟨i₀, hi₀, _⟩ := hx₀
    exact ⟨i₀, hi₀⟩
  let i₁ : closure G := hS_ne.choose
  have hi₁ : i₁ ∈ S := hS_ne.choose_spec
  let P (i : closure G) : Prop :=
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ f : X → ℝ, ContDiff ℝ ∞ f →
      ∫ x in U i, (f x - setAvg (B i₁) f) ^ 2 ≤ K' * ∫ x in G, ‖grad f x‖ ^ 2
  have hP₁ : P i₁ := ⟨K i₁, hK_nn i₁, hK_bd i₁⟩
  have hP_all : ∀ i ∈ S, P i := by
    by_contra! hnot
    obtain ⟨i₂, hi₂S, hni₂⟩ := hnot
    let O₁ : Set X := ⋃ (i ∈ S) (_ : P i), U i
    let O₂ : Set X := ⋃ (i ∈ S) (_ : ¬ P i), U i
    have hO₁ : IsOpen O₁ := isOpen_biUnion fun i _ => isOpen_iUnion fun _ => hU_open i
    have hO₂ : IsOpen O₂ := isOpen_biUnion fun i _ => isOpen_iUnion fun _ => hU_open i
    have hGO : G ⊆ O₁ ∪ O₂ := by
      intro x hx
      rw [hGU] at hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨i, hiS, hxi⟩ := hx
      by_cases hPi : P i
      · exact Or.inl (Set.mem_biUnion hiS (Set.mem_iUnion.2 ⟨hPi, hxi⟩))
      · exact Or.inr (Set.mem_biUnion hiS (Set.mem_iUnion.2 ⟨hPi, hxi⟩))
    have hne₁ : (G ∩ O₁).Nonempty := by
      obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.1 hi₁).2
      exact ⟨x₁, hx₁.1, Set.mem_biUnion hi₁ (Set.mem_iUnion.2 ⟨hP₁, hx₁⟩)⟩
    have hne₂ : (G ∩ O₂).Nonempty := by
      obtain ⟨x₂, hx₂⟩ := (Finset.mem_filter.1 hi₂S).2
      exact ⟨x₂, hx₂.1, Set.mem_biUnion hi₂S (Set.mem_iUnion.2 ⟨hni₂, hx₂⟩)⟩
    obtain ⟨y, _, hy₁, hy₂⟩ := hc.isPreconnected O₁ O₂ hO₁ hO₂ hGO hne₁ hne₂
    simp only [O₁, O₂, Set.mem_iUnion] at hy₁ hy₂
    obtain ⟨j₁, _, hj₁P, hyj₁⟩ := hy₁
    obtain ⟨j₂, _, hnj₂P, hyj₂⟩ := hy₂
    obtain ⟨K₁', hK₁'nn, hK₁'bd⟩ := hj₁P
    exact hnj₂P (overlap_step hb (hU_open j₁) (hU_open j₂) Set.inter_subset_left
      Set.inter_subset_left ⟨y, hyj₁, hyj₂⟩ hK₁'nn (hK_nn j₂) hK₁'bd (hK_bd j₂))
  let K' (i : closure G) : ℝ := if h : i ∈ S then (hP_all i h).choose else 0
  have hK'_nn : ∀ i ∈ S, 0 ≤ K' i := fun i hi => by
    simp only [K', hi, ↓reduceDIte]
    exact (hP_all i hi).choose_spec.1
  have hK'_bd : ∀ i ∈ S, ∀ f : X → ℝ, ContDiff ℝ ∞ f →
      ∫ x in U i, (f x - setAvg (B i₁) f) ^ 2 ≤ K' i * ∫ x in G, ‖grad f x‖ ^ 2 := fun i hi => by
    simp only [K', hi, ↓reduceDIte]
    exact (hP_all i hi).choose_spec.2
  refine ⟨∑ i ∈ S, K' i, Finset.sum_nonneg hK'_nn, ?_⟩
  intro f hf
  let c : ℝ := setAvg (B i₁) f
  refine ⟨c, ?_⟩
  let g : X → ℝ := fun x => (f x - c) ^ 2
  have hgK : IntegrableOn g (closure G) volume :=
    ((hf.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact hKG
  have hgG : Integrable (G.indicator g) volume :=
    (integrable_indicator_iff hG.measurableSet).2 (hgK.mono_set subset_closure)
  have hgU (i : closure G) : Integrable ((U i).indicator g) volume :=
    (integrable_indicator_iff (hU_open i).measurableSet).2
      (hgK.mono_set (Set.inter_subset_left.trans subset_closure))
  have hpt (x : X) : G.indicator g x ≤ ∑ i ∈ S, (U i).indicator g x := by
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      have hxU : x ∈ ⋃ i ∈ S, U i := hGU ▸ hx
      simp only [Set.mem_iUnion] at hxU
      obtain ⟨i₀, hi₀S, hxi₀⟩ := hxU
      calc g x = (U i₀).indicator g x := (Set.indicator_of_mem hxi₀ g).symm
        _ ≤ ∑ i ∈ S, (U i).indicator g x :=
          Finset.single_le_sum (fun i _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) x) hi₀S
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
  calc ∫ x in G, g x
      = ∫ x, G.indicator g x := (integral_indicator hG.measurableSet).symm
    _ ≤ ∫ x, ∑ i ∈ S, (U i).indicator g x :=
        integral_mono hgG (integrable_finsetSum S fun i _ => hgU i) hpt
    _ = ∑ i ∈ S, ∫ x, (U i).indicator g x :=
        integral_finsetSum S fun i _ => hgU i
    _ = ∑ i ∈ S, ∫ x in U i, g x := by
        refine Finset.sum_congr rfl fun i _ => integral_indicator (hU_open i).measurableSet
    _ ≤ ∑ i ∈ S, K' i * ∫ x in G, ‖grad f x‖ ^ 2 :=
        Finset.sum_le_sum fun i hi => hK'_bd i hi f hf
    _ = (∑ i ∈ S, K' i) * ∫ x in G, ‖grad f x‖ ^ 2 := (Finset.sum_mul S K' _).symm

end Wake
end

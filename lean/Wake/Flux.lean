-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Riesz

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l : ℝ}

/-! ### Cauchy–Schwarz and a one-dimensional estimate -/

theorem cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  have e1 : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x ha hb
    rw [ha, hb]; simp [mul_comm]
  have e2 : ⟪hf.toLp f, hf.toLp f⟫_ℝ = ∫ x, f x ^ 2 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x ha
    rw [ha]; simp [sq]
  have e3 : ⟪hg.toLp g, hg.toLp g⟫_ℝ = ∫ x, g x ^ 2 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x ha
    rw [ha]; simp [sq]
  rw [e1, e2, e3] at h
  rwa [sq]

theorem interval_estimate (hl : 0 ≤ l) {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hc : Continuous f') :
    ∫ s in Set.Ico 0 l, (f s - f 0) ^ 2 ≤ l ^ 2 * ∫ s in Set.Ico 0 l, f' s ^ 2 := by
  have hint : IntegrableOn (fun s => f' s ^ 2) (Set.Ico 0 l) volume :=
    ((hc.pow 2).continuousOn.integrableOn_Icc (a := 0) (b := l)).mono_set Set.Ico_subset_Icc_self
  have hpoint : ∀ s ∈ Set.Ico 0 l, (f s - f 0) ^ 2 ≤ l * ∫ t in Set.Ico 0 l, f' t ^ 2 := by
    intro s hs
    have h1 : f s - f 0 = ∫ t in Set.Ioc 0 s, f' t := by
      rw [← intervalIntegral.integral_of_le hs.1]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
        (hc.intervalIntegrable _ _)).symm
    have m1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Set.Ioc 0 s)) := memLp_const _
    have m2 : MemLp f' 2 (volume.restrict (Set.Ioc 0 s)) := by
      rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
      exact ((hc.pow 2).continuousOn.integrableOn_Icc (a := 0) (b := s)).mono_set
        Set.Ioc_subset_Icc_self
    have h2 := cauchy_schwarz m1 m2
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hs.1, sub_zero] at h2
    rw [h1]
    refine h2.trans (mul_le_mul hs.2.le ?_ (integral_nonneg fun t => sq_nonneg _) hl)
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun t => sq_nonneg _) ?_
    · exact ((hc.pow 2).continuousOn.integrableOn_Icc (a := 0) (b := l)).mono_set
        Set.Ioc_subset_Icc_self
    · exact Eventually.of_forall (Set.Ioc_subset_Ioc_right hs.2.le)
  calc ∫ s in Set.Ico 0 l, (f s - f 0) ^ 2
      ≤ ∫ _ in Set.Ico 0 l, l * ∫ t in Set.Ico 0 l, f' t ^ 2 := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ico hpoint
        have hcf : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
        exact (((hcf.sub continuous_const).pow 2).continuousOn.integrableOn_Icc
          (a := 0) (b := l)).mono_set Set.Ico_subset_Icc_self
    _ = _ := by
        rw [setIntegral_const, Real.volume_real_Ico_of_le hl, smul_eq_mul]; ring

/-! ### The far part of the first cell -/

/-- The part of the first cell at distance more than `r` from the axis. -/
def farPart (l r : ℝ) : Set X := box 0 l ∩ {x | r ^ 2 < rsq x}

/-- The part of the first cell at distance at most `r` from the axis. -/
def nearPart (l r : ℝ) : Set X := box 0 l ∩ {x | rsq x ≤ r ^ 2}

theorem farPart_measurable (l r : ℝ) : MeasurableSet (farPart l r) :=
  (box_measurable 0 l).inter (measurableSet_lt measurable_const rsq_continuous.measurable)

theorem nearPart_measurable (l r : ℝ) : MeasurableSet (nearPart l r) :=
  (box_measurable 0 l).inter (measurableSet_le rsq_continuous.measurable measurable_const)

theorem box_split (l r : ℝ) : box 0 l = nearPart l r ∪ farPart l r := by
  ext x
  simp only [nearPart, farPart, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    rcases le_or_gt (rsq x) (r ^ 2) with h2 | h2
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨h, h2⟩
  · rintro (h | h) <;> exact h.1

theorem near_far_disjoint (l r : ℝ) : Disjoint (nearPart l r) (farPart l r) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, h⟩ ⟨_, k⟩
  exact (not_lt.2 (show rsq x ≤ r ^ 2 from h)) k

/-- The foot of a point in the plane through the origin. -/
def foot (x : X) : X := pt (0, x 1, x 2)

theorem foot_continuous : Continuous foot :=
  pt_continuous.comp (continuous_const.prodMk ((coord_continuous 1).prodMk (coord_continuous 2)))

theorem pt_hasDerivAt (y : ℝ × ℝ) (s : ℝ) : HasDerivAt (fun s => pt (s, y)) (unitVec 0) s := by
  have h : (fun s => pt (s, y)) = fun s => pt (0, y) + s • (unitVec 0 : X) := by
    funext s; ext i; fin_cases i <;> simp [pt, unitVec]
  rw [h]
  simpa using ((hasDerivAt_id s).smul_const (unitVec 0 : X)).const_add (pt (0, y))

theorem far_difference (hl : 0 ≤ l) (r : ℝ) {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    MemLp (fun x => φ x - φ (foot x)) 2 (volume.restrict (farPart l r)) ∧
    ∫ x in farPart l r, (φ x - φ (foot x)) ^ 2 ≤
      l ^ 2 * ∫ x in farPart l r, ‖grad φ x‖ ^ 2 := by
  obtain ⟨R, hR, hs⟩ := support_box hc
  set D : X → ℝ := fun x => φ x - φ (foot x) with hD
  have hDc : Continuous D := hφ.continuous.sub (hφ.continuous.comp foot_continuous)
  have hgc : Continuous (grad φ) := by
    have h := hφ.continuous_fderiv (by simp)
    unfold grad; fun_prop
  have hK : IsCompact {x : X | 0 ≤ x 0 ∧ x 0 ≤ l ∧ rsq x ≤ R ^ 2} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const (coord_continuous 0)).inter
        ((isClosed_le (coord_continuous 0) continuous_const).inter
          (isClosed_le rsq_continuous continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : X)) (r := l + R)).subset ?_
      rintro x ⟨h0, h1, h2⟩
      rw [mem_closedBall_zero_iff]
      refine abs_le_of_sq_le_sq' (?_ : ‖x‖ ^ 2 ≤ _) (by positivity) |>.2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      unfold rsq at h2
      nlinarith
  have hvan : ∀ x ∈ box 0 l, x ∉ {x : X | 0 ≤ x 0 ∧ x 0 ≤ l ∧ rsq x ≤ R ^ 2} →
      D x = 0 ∧ grad φ x = 0 := by
    intro x hx hn
    have hr : R ^ 2 < rsq x := by
      by_contra h
      exact hn ⟨hx.1, hx.2.le, not_lt.1 h⟩
    have h1 : φ x = 0 := by
      by_contra h; exact absurd (hs x h).2.2 (not_lt.2 hr.le)
    have h2 : φ (foot x) = 0 := by
      by_contra h
      have := (hs _ h).2.2
      have he : rsq (foot x) = rsq x := by simp [rsq, foot]
      rw [he] at this
      exact absurd this (not_lt.2 hr.le)
    refine ⟨by simp [hD, h1, h2], ?_⟩
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const rsq_continuous).mem_nhds hr] with y hy
      by_contra h; exact absurd (hs y h).2.2 (not_lt.2 (le_of_lt hy))
    ext i; simp [grad, hev.fderiv_eq]
  have hmem {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E] {f : X → E}
      (hf : Continuous f)
      (hz : ∀ x ∈ box 0 l, x ∉ {x : X | 0 ≤ x 0 ∧ x 0 ≤ l ∧ rsq x ≤ R ^ 2} → f x = 0) :
      MemLp f 2 (volume.restrict (farPart l r)) := by
    have h1 : MemLp ({x : X | 0 ≤ x 0 ∧ x 0 ≤ l ∧ rsq x ≤ R ^ 2}.indicator f) 2 volume := by
      rw [memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
      rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
      exact (hf.norm.pow 2).continuousOn.integrableOn_compact hK
    refine (h1.restrict (farPart l r)).ae_eq ?_
    filter_upwards [ae_restrict_mem (farPart_measurable l r)] with x hx
    by_cases h : x ∈ {x : X | 0 ≤ x 0 ∧ x 0 ≤ l ∧ rsq x ≤ R ^ 2}
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hz x hx.1 h]
  have hDm := hmem hDc fun x hx hn => (hvan x hx hn).1
  have hGm := hmem hgc fun x hx hn => (hvan x hx hn).2
  refine ⟨hDm, ?_⟩
  have hDi : Integrable ((farPart l r).indicator fun x => D x ^ 2) volume :=
    (integrable_indicator_iff (farPart_measurable l r)).2 hDm.integrable_sq
  have hGi : Integrable ((farPart l r).indicator fun x => ‖grad φ x‖ ^ 2) volume :=
    (integrable_indicator_iff (farPart_measurable l r)).2
      (hGm.integrable_norm_pow (by norm_num))
  rw [← integral_indicator (farPart_measurable l r), ← integral_indicator (farPart_measurable l r),
    integral_axial hDi, integral_axial hGi, ← integral_const_mul]
  have hslice {f : X → ℝ} (y : ℝ × ℝ) : ∫ s, (farPart l r).indicator f (pt (s, y)) =
      if r ^ 2 < y.1 ^ 2 + y.2 ^ 2 then ∫ s in Set.Ico 0 l, f (pt (s, y)) else 0 := by
    have hmem (s : ℝ) : pt (s, y) ∈ farPart l r ↔
        s ∈ Set.Ico 0 l ∧ r ^ 2 < y.1 ^ 2 + y.2 ^ 2 := Iff.rfl
    split_ifs with h
    · rw [← integral_indicator measurableSet_Ico]
      congr 1; funext s
      by_cases h2 : s ∈ Set.Ico 0 l
      · rw [Set.indicator_of_mem h2, Set.indicator_of_mem ((hmem s).2 ⟨h2, h⟩)]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem fun hh => h2 ((hmem s).1 hh).1]
    · rw [← integral_zero ℝ ℝ]
      congr 1; funext s
      exact Set.indicator_of_notMem (fun hh => h ((hmem s).1 hh).2) _
  refine integral_mono (integrable_pt hDi).integral_prod_right
    ((integrable_pt hGi).integral_prod_right.const_mul _) fun y => ?_
  simp only [hslice]
  split_ifs with h
  · have hder (s : ℝ) : HasDerivAt (fun s => φ (pt (s, y))) (grad φ (pt (s, y)) 0) s := by
      have h1 := (hφ.differentiable (by simp) (pt (s, y))).hasFDerivAt.comp_hasDerivAt s
        (pt_hasDerivAt y s)
      exact h1
    have hcont : Continuous fun s => grad φ (pt (s, y)) 0 :=
      (coord_continuous 0).comp
        (hgc.comp (pt_continuous.comp (continuous_id.prodMk continuous_const)))
    refine (interval_estimate hl hder hcont).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg l))
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ico fun s _ => ?_
    · exact ((hcont.pow 2).continuousOn.integrableOn_Icc (a := 0) (b := l)).mono_set
        Set.Ico_subset_Icc_self
    · exact (((hgc.comp (pt_continuous.comp
        (continuous_id.prodMk continuous_const))).norm.pow 2).continuousOn.integrableOn_Icc
          (a := 0) (b := l)).mono_set Set.Ico_subset_Icc_self
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (grad φ (pt (s, y)) 1), sq_nonneg (grad φ (pt (s, y)) 2)]
  · simp

end Wake
end

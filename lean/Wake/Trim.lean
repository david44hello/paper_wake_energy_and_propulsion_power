-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.PerField
public import Wake.PlaneTrim

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l : ℝ}

/-- The axial mean over one period. -/
def axialMean (Y : PerFlow l) (y : ℝ × ℝ) : ℝ := l⁻¹ * ∫ s in Set.Ico 0 l, Y (pt (s, y)) 0

theorem axial_slice_measurable (Y : PerFlow l) :
    Measurable fun p : ℝ × ℝ × ℝ => Y (pt p) 0 :=
  (coord_measurable 0).comp ((Lp.stronglyMeasurable Y).measurable.comp pt_emb.measurable)

theorem axialMean_measurable (Y : PerFlow l) : Measurable (axialMean Y) := by
  have h : StronglyMeasurable fun y : ℝ × ℝ => ∫ s in Set.Ico 0 l, Y (pt (s, y)) 0 :=
    (axial_slice_measurable Y).stronglyMeasurable.integral_prod_left
      (μ := volume.restrict (Set.Ico 0 l))
  exact h.measurable.const_mul _

/-- The square of the axial component is integrable on the cell in product coordinates. -/
theorem axial_slice_sq (Y : PerFlow l) : Integrable
    (fun p : ℝ × ℝ × ℝ => (Set.Ico 0 l).indicator (fun s => Y (pt (s, p.2)) 0 ^ 2) p.1)
    volume := by
  have h1 : IntegrableOn (fun x => Y x 0 ^ 2) (box 0 l) volume :=
    (coord_memLp (perFlow_memLp_box Y) 0).integrable_sq
  have h2 := integrable_pt ((integrable_indicator_iff (box_measurable 0 l)).2 h1)
  refine h2.congr (Eventually.of_forall fun p => ?_)
  obtain ⟨s, y⟩ := p
  by_cases h : s ∈ Set.Ico 0 l
  · have h' : pt (s, y) ∈ box 0 l := h
    simp only [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · have h' : pt (s, y) ∉ box 0 l := h
    simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

theorem slice_memLp (Y : PerFlow l) : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)),
    MemLp (fun s => Y (pt (s, y)) 0) 2 (volume.restrict (Set.Ico 0 l)) := by
  have h := axial_slice_sq Y
  rw [Measure.volume_eq_prod] at h
  filter_upwards [h.prod_left_ae] with y hy
  have hm : AEStronglyMeasurable (fun s => Y (pt (s, y)) 0) (volume.restrict (Set.Ico 0 l)) :=
    ((axial_slice_measurable Y).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  exact (integrable_indicator_iff measurableSet_Ico).1 hy

theorem axialMean_memLp (hl : 0 < l) (Y : PerFlow l) : MemLp (axialMean Y) 2 volume := by
  rw [memLp_two_iff_integrable_sq (axialMean_measurable Y).aestronglyMeasurable]
  have h := axial_slice_sq Y
  rw [Measure.volume_eq_prod] at h
  refine (h.integral_prod_right.const_mul l⁻¹).mono'
    ((axialMean_measurable Y).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [slice_memLp Y] with y hy
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Set.Ico 0 l)) := memLp_const _
  have h2 := cauchy_schwarz h1 hy
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply_univ, Real.volume_real_Ico_of_le hl.le, sub_zero] at h2
  rw [Real.norm_of_nonneg (sq_nonneg _), axialMean, mul_pow, integral_indicator measurableSet_Ico]
  calc l⁻¹ ^ 2 * (∫ s in Set.Ico 0 l, Y (pt (s, y)) 0) ^ 2
      ≤ l⁻¹ ^ 2 * (l * ∫ s in Set.Ico 0 l, Y (pt (s, y)) 0 ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = l⁻¹ * ∫ s in Set.Ico 0 l, Y (pt (s, y)) 0 ^ 2 := by field_simp

/-- Change a periodic solenoidal field by a small amount far from the axis so that its axial
component has zero mean far away and no flux near the axis. -/
theorem exists_trimmed (hl : 0 < l) {Y : PerFlow l} (hY : Y ∈ perSol l) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) :
    ∃ (Z : PerFlow l) (r : ℝ), R < r ∧ Trimmed l r Z ∧ ‖Z - Y‖ ^ 2 ≤ ε ∧
      ∀ᵐ x ∂(volume : Measure X).restrict (slab 0 l), rsq x ≤ R ^ 2 → Z x = Y x := by
  obtain ⟨b, r, hbm, hb, hr, hb0, hbfar, hbnear, hbe⟩ :=
    plane_trim (axialMean_memLp hl Y) hR (div_pos hε hl)
  have hA := axialField_memLp hl.le hb hbm
  set B : PerFlow l := hA.toLp _ with hB
  have hBs : B ∈ perSol l := toLp_mem_perSol hA fun g hg => axialField_test hl.le hb hbm hg
  have hrep : ∀ᵐ x ∂(volume : Measure X).restrict (slab 0 l),
      (Y - B : PerFlow l) x = Y x - b (x 1, x 2) • unitVec 0 := by
    filter_upwards [Lp.coeFn_sub Y B, hA.coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, h2]; rfl
  have hslice : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∀ᵐ s ∂(volume : Measure ℝ),
      s ∈ Set.Ico 0 l → (Y - B : PerFlow l) (pt (s, y)) 0 = Y (pt (s, y)) 0 - b y := by
    have hbox : ∀ᵐ x ∂(volume : Measure X), x ∈ box 0 l →
        (Y - B : PerFlow l) x = Y x - b (x 1, x 2) • unitVec 0 := by
      filter_upwards [(ae_restrict_iff' (slab_measurable 0 l)).1 hrep,
        (box_ae_slab 0 l).mem_iff] with x h1 h2 h3
      exact h1 (h2.1 h3)
    have h1 := pt_mp.quasiMeasurePreserving.ae hbox
    have h2 := Measure.volume_eq_prod ℝ (ℝ × ℝ)
    rw [h2] at h1
    have h3 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
        (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h1)
    filter_upwards [h3] with y hy
    filter_upwards [hy] with s hs hm
    have hs' : (Y - B : PerFlow l) (pt (s, y)) = Y (pt (s, y)) - b y • unitVec 0 := hs hm
    rw [hs']; simp
  have hsliceint : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)),
      ∫ s in Set.Ico 0 l, (Y - B : PerFlow l) (pt (s, y)) 0 = l * (axialMean Y y - b y) := by
    filter_upwards [hslice, slice_memLp Y] with y h1 h2
    rw [setIntegral_congr_ae measurableSet_Ico h1,
      integral_sub (h2.integrable (by norm_num)) (integrable_const _), axialMean]
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
      Real.volume_real_Ico_of_le hl.le, sub_zero]
    field_simp
  refine ⟨Y - B, r, hr, ⟨Submodule.sub_mem _ hY hBs, ?_, ?_⟩, ?_, ?_⟩
  · have hZ : IntegrableOn (fun x => (Y - B : PerFlow l) x 0) (nearPart l r) volume := by
      have hfin : IsFiniteMeasure ((volume : Measure X).restrict (nearPart l r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (nearPart_bounded l r).measure_lt_top⟩
      have hm : MemLp (fun x => (Y - B : PerFlow l) x 0) 2 (volume.restrict (nearPart l r)) :=
        (coord_memLp (perFlow_memLp_box (Y - B)) 0).mono_measure
          (Measure.restrict_mono_set _ Set.inter_subset_left)
      exact hm.integrable (by norm_num)
    rw [← integral_indicator (nearPart_measurable l r),
      integral_axial ((integrable_indicator_iff (nearPart_measurable l r)).2 hZ)]
    have hS : MeasurableSet {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 ≤ r ^ 2} :=
      measurableSet_le (by fun_prop) measurable_const
    have h1 : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)),
        ∫ s, (nearPart l r).indicator (fun x => (Y - B : PerFlow l) x 0) (pt (s, y)) =
          {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 ≤ r ^ 2}.indicator
            (fun y => l * (axialMean Y y - b y)) y := by
      filter_upwards [hsliceint] with y hy
      have hmem (s : ℝ) : pt (s, y) ∈ nearPart l r ↔
          s ∈ Set.Ico 0 l ∧ y.1 ^ 2 + y.2 ^ 2 ≤ r ^ 2 := Iff.rfl
      by_cases h : y ∈ {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 ≤ r ^ 2}
      · rw [Set.indicator_of_mem h, ← hy, ← integral_indicator measurableSet_Ico]
        congr 1; funext s
        by_cases h2 : s ∈ Set.Ico 0 l
        · rw [Set.indicator_of_mem h2, Set.indicator_of_mem ((hmem s).2 ⟨h2, h⟩)]
        · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem fun hh => h2 ((hmem s).1 hh).1]
      · rw [Set.indicator_of_notMem h]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
        exact Set.indicator_of_notMem (fun hh => h ((hmem s).1 hh).2) _
    rw [integral_congr_ae h1, integral_indicator hS, integral_const_mul, hbnear, mul_zero]
  · filter_upwards [hsliceint, hbfar] with y h1 h2 h
    rw [h1, h2 h, sub_self, mul_zero]
  · have hn : ‖Y - B - Y‖ ^ 2 = ∫ x in slab 0 l, b (x 1, x 2) ^ 2 := by
      have h1 : Y - B - Y = -B := by abel
      rw [h1, norm_neg, ← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hA.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
      simp [axialField, norm_smul, norm_unitVec]
    rw [hn, (axial_sq hl.le hb hbm).2]
    calc l * ∫ y, b y ^ 2 ≤ l * (ε / l) := mul_le_mul_of_nonneg_left hbe hl.le
      _ = ε := by field_simp
  · filter_upwards [hrep] with x hx h
    rw [hx, hb0 (x 1, x 2) h, zero_smul, sub_zero]

end Wake
end

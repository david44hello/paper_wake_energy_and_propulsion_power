-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Flux

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l r : ℝ}

/-- The Poincaré–Wirtinger inequality for smooth functions on a set. -/
def HasPoincare (G : Set X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, ContDiff ℝ ∞ f →
    ∃ c : ℝ, ∫ x in G, (f x - c) ^ 2 ≤ C * ∫ x in G, ‖grad f x‖ ^ 2

/-- A periodic solenoidal field whose axial component carries no flux near the axis and has
zero axial mean far from it. -/
structure Trimmed (l r : ℝ) (Y : PerFlow l) : Prop where
  sol : Y ∈ perSol l
  near : ∫ x in nearPart l r, Y x 0 = 0
  far : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), r ^ 2 < y.1 ^ 2 + y.2 ^ 2 →
    ∫ s in Set.Ico 0 l, Y (pt (s, y)) 0 = 0

theorem coord_memLp {μ : Measure X} {f : X → X} (hf : MemLp f 2 μ) (i : Fin 3) :
    MemLp (fun x => f x i) 2 μ :=
  (EuclideanSpace.proj i : X →L[ℝ] ℝ).comp_memLp' hf

theorem coord_sq_le (v : X) (i : Fin 3) : v i ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h := Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  simpa using h

theorem perFlow_memLp_box (Y : PerFlow l) :
    MemLp Y 2 ((volume : Measure X).restrict (box 0 l)) := by
  rw [restrict_box]; exact Lp.memLp Y

theorem part_energy (Y : PerFlow l) {S : Set X} (hS : S ⊆ box 0 l) :
    ∫ x in S, Y x 0 ^ 2 ≤ ‖Y‖ ^ 2 := by
  rw [← (perFlow_sq Y).2]
  have h0 : IntegrableOn (fun x => Y x 0 ^ 2) (box 0 l) volume :=
    (coord_memLp (perFlow_memLp_box Y) 0).integrable_sq
  refine (setIntegral_mono_set h0 (Eventually.of_forall fun x => sq_nonneg _)
    (Eventually.of_forall hS)).trans ?_
  exact integral_mono h0 (perFlow_sq Y).1 fun x => coord_sq_le _ 0

theorem test_memLp {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp φ 2 (volume : Measure X) := hφ.continuous.memLp_of_hasCompactSupport hc

theorem far_bound (hl : 0 ≤ l) {Y : PerFlow l} (hY : Trimmed l r Y) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x in farPart l r, Y x 0 * φ x) ^ 2 ≤
      ‖Y‖ ^ 2 * (l ^ 2 * ∫ x in farPart l r, ‖grad φ x‖ ^ 2) := by
  obtain ⟨hD, hDb⟩ := far_difference hl r hφ hc
  have hsub : farPart l r ⊆ box 0 l := Set.inter_subset_left
  have hY0 : MemLp (fun x => Y x 0) 2 (volume.restrict (farPart l r)) :=
    (coord_memLp (perFlow_memLp_box Y) 0).mono_measure (Measure.restrict_mono_set _ hsub)
  have hF : MemLp (fun x => φ (foot x)) 2 (volume.restrict (farPart l r)) := by
    refine (((test_memLp hφ hc).restrict (farPart l r)).sub hD).ae_eq
      (Eventually.of_forall fun x => ?_)
    simp
  have hprod : Integrable (fun x => Y x 0 * φ (foot x)) (volume.restrict (farPart l r)) :=
    hY0.integrable_mul hF
  have hzero : ∫ x in farPart l r, Y x 0 * φ (foot x) = 0 := by
    have hi := (integrable_indicator_iff (farPart_measurable l r)).2 hprod
    rw [← integral_indicator (farPart_measurable l r), integral_axial hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hY.far] with y hy
    have hmem (s : ℝ) : pt (s, y) ∈ farPart l r ↔
        s ∈ Set.Ico 0 l ∧ r ^ 2 < y.1 ^ 2 + y.2 ^ 2 := Iff.rfl
    by_cases h : r ^ 2 < y.1 ^ 2 + y.2 ^ 2
    · have he : ∀ s, (farPart l r).indicator (fun x => Y x 0 * φ (foot x)) (pt (s, y)) =
          (Set.Ico 0 l).indicator (fun s => Y (pt (s, y)) 0 * φ (pt (0, y))) s := by
        intro s
        by_cases h2 : s ∈ Set.Ico 0 l
        · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (show pt (s, y) ∈ farPart l r from
            ⟨h2, h⟩)]
          rfl
        · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem fun hh => h2 ((hmem s).1 hh).1]
      simp only [he]
      rw [integral_indicator measurableSet_Ico, integral_mul_const, hy h, zero_mul]; rfl
    · have he : ∀ s, (farPart l r).indicator (fun x => Y x 0 * φ (foot x)) (pt (s, y)) = 0 :=
        fun s => Set.indicator_of_notMem (fun hh => h ((hmem s).1 hh).2) _
      simp [he]
  have hsplit : ∫ x in farPart l r, Y x 0 * φ x =
      ∫ x in farPart l r, Y x 0 * (φ x - φ (foot x)) := by
    have h1 := integral_add (hY0.integrable_mul hD) hprod
    rw [hzero, add_zero] at h1
    simp only [Pi.mul_apply] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  rw [hsplit]
  refine (cauchy_schwarz hY0 hD).trans ?_
  exact mul_le_mul (part_energy Y hsub) hDb (integral_nonneg fun x => sq_nonneg _) (sq_nonneg _)

theorem nearPart_bounded (l r : ℝ) : Bornology.IsBounded (nearPart l r) := by
  refine (Metric.isBounded_closedBall (x := (0 : X)) (r := |l| + |r|)).subset ?_
  rintro x ⟨⟨h0, h1⟩, h2⟩
  have h2' : rsq x ≤ r ^ 2 := h2
  rw [mem_closedBall_zero_iff]
  refine abs_le_of_sq_le_sq' (?_ : ‖x‖ ^ 2 ≤ _) (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold rsq at h2'
  have h3 : x 0 ≤ |l| := h1.le.trans (le_abs_self l)
  have h4 : x 0 ^ 2 ≤ |l| ^ 2 := pow_le_pow_left₀ h0 h3 2
  nlinarith [mul_nonneg (abs_nonneg l) (abs_nonneg r), sq_abs r]

theorem near_bound {Y : PerFlow l} (hY : Trimmed l r Y) {G : Set X} (_hG : MeasurableSet G)
    (hGb : Bornology.IsBounded G)
    (hsub : ∀ᵐ x ∂(volume : Measure X), x ∈ nearPart l r → x ∉ G → Y x 0 = 0) {C : ℝ}
    (hP : ∀ f : X → ℝ, ContDiff ℝ ∞ f →
      ∃ c : ℝ, ∫ x in G, (f x - c) ^ 2 ≤ C * ∫ x in G, ‖grad f x‖ ^ 2)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x in nearPart l r, Y x 0 * φ x) ^ 2 ≤
      ‖Y‖ ^ 2 * (C * ∫ x in G, ‖grad φ x‖ ^ 2) := by
  obtain ⟨c, hcb⟩ := hP φ hφ
  have hS : nearPart l r ⊆ box 0 l := Set.inter_subset_left
  have hfin : IsFiniteMeasure ((volume : Measure X).restrict (nearPart l r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (nearPart_bounded l r).measure_lt_top⟩
  have hfinG : IsFiniteMeasure ((volume : Measure X).restrict G) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hGb.measure_lt_top⟩
  have hY0 : MemLp (fun x => Y x 0) 2 (volume.restrict (nearPart l r)) :=
    (coord_memLp (perFlow_memLp_box Y) 0).mono_measure (Measure.restrict_mono_set _ hS)
  have hdiff {S : Set X} (hf : IsFiniteMeasure ((volume : Measure X).restrict S)) :
      MemLp (fun x => φ x - c) 2 (volume.restrict S) :=
    ((test_memLp hφ hc).restrict S).sub (memLp_const c)
  have h1 : ∫ x in nearPart l r, Y x 0 * φ x = ∫ x in nearPart l r, Y x 0 * (φ x - c) := by
    have hi1 : Integrable (fun x => Y x 0 * φ x) (volume.restrict (nearPart l r)) :=
      hY0.integrable_mul ((test_memLp hφ hc).restrict _)
    have hi2 : Integrable (fun x => Y x 0 * c) (volume.restrict (nearPart l r)) :=
      (hY0.integrable (by norm_num)).mul_const c
    have h2 := integral_sub hi1 hi2
    rw [integral_mul_const, hY.near, zero_mul, sub_zero] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  have h3 : ∫ x in nearPart l r, Y x 0 * (φ x - c) =
      ∫ x in nearPart l r ∩ G, Y x 0 * (φ x - c) := by
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (nearPart_measurable l r).nullMeasurableSet Set.inter_subset_left ?_)
    filter_upwards [hsub] with x hx h
    rw [hx h.1 fun hg => h.2 ⟨h.1, hg⟩, zero_mul]
  rw [h1, h3]
  have hle : (volume : Measure X).restrict (nearPart l r ∩ G) ≤ volume.restrict (nearPart l r) :=
    Measure.restrict_mono_set _ Set.inter_subset_left
  have hfin2 : IsFiniteMeasure ((volume : Measure X).restrict (nearPart l r ∩ G)) :=
    isFiniteMeasure_of_le _ hle
  refine (cauchy_schwarz (hY0.mono_measure hle) (hdiff hfin2)).trans ?_
  refine mul_le_mul (part_energy Y (Set.inter_subset_left.trans hS)) ?_
    (integral_nonneg fun x => sq_nonneg _) (sq_nonneg _)
  refine le_trans ?_ hcb
  exact setIntegral_mono_set (hdiff hfinG).integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall Set.inter_subset_right)

/-- The axial flux density created by a linear ramp on the first cell. -/
def rampFlux (Y : PerFlow l) (x : X) : ℝ := (box 0 l).indicator (fun x => l⁻¹ * Y x 0) x

theorem rampFlux_memLp (Y : PerFlow l) : MemLp (rampFlux Y) 2 (volume : Measure X) := by
  unfold rampFlux
  rw [memLp_indicator_iff_restrict (box_measurable 0 l).nullMeasurableSet]
  exact (coord_memLp (perFlow_memLp_box Y) 0).const_mul _

theorem rampFlux_integral (Y : PerFlow l) (φ : X → ℝ) :
    ∫ x, rampFlux Y x * φ x = l⁻¹ * ∫ x in box 0 l, Y x 0 * φ x := by
  rw [← integral_const_mul, ← integral_indicator (box_measurable 0 l)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ box 0 l
  · simp only [rampFlux, Set.indicator_of_mem h]; ring
  · simp only [rampFlux, Set.indicator_of_notMem h, zero_mul]

/-- A field in one end region that takes up the flux of the ramp. -/
theorem exists_end_field (hl : 0 < l) {Y : PerFlow l} (hY : Trimmed l r Y) {G : Set X}
    (hG : MeasurableSet G) (hGb : Bornology.IsBounded G)
    (hsub : ∀ᵐ x ∂(volume : Measure X), x ∈ nearPart l r → x ∉ G → Y x 0 = 0)
    (hP : HasPoincare G) :
    ∃ z : Flow, (∀ᵐ x ∂(volume : Measure X), x ∉ G ∪ farPart l r → z x = 0) ∧
      ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, ⟪z x, grad φ x⟫_ℝ = ∫ x, rampFlux Y x * φ x := by
  obtain ⟨C, hC, hP⟩ := hP
  refine exists_flux (hG.union (farPart_measurable l r)) (fun φ hφ hc =>
    (rampFlux_memLp Y).integrable_mul (test_memLp hφ hc))
    (C := 2 * (l⁻¹ ^ 2 * ‖Y‖ ^ 2 * (C + l ^ 2))) (by positivity) fun φ hφ hc => ?_
  have hY0 : MemLp (fun x => Y x 0) 2 ((volume : Measure X).restrict (box 0 l)) :=
    coord_memLp (perFlow_memLp_box Y) 0
  have hint : IntegrableOn (fun x => Y x 0 * φ x) (box 0 l) volume :=
    hY0.integrable_mul ((test_memLp hφ hc).restrict _)
  have hsplit : ∫ x in box 0 l, Y x 0 * φ x =
      (∫ x in nearPart l r, Y x 0 * φ x) + ∫ x in farPart l r, Y x 0 * φ x := by
    rw [box_split l r] at hint ⊢
    exact setIntegral_union (near_far_disjoint l r) (farPart_measurable l r)
      (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right)
  have hg : Integrable (fun x => ‖grad φ x‖ ^ 2) volume :=
    (grad_memLp hφ hc).integrable_norm_pow (by norm_num)
  have hG1 : ∫ x in G, ‖grad φ x‖ ^ 2 ≤ ∫ x in G ∪ farPart l r, ‖grad φ x‖ ^ 2 :=
    setIntegral_mono_set hg.integrableOn (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall Set.subset_union_left)
  have hF1 : ∫ x in farPart l r, ‖grad φ x‖ ^ 2 ≤ ∫ x in G ∪ farPart l r, ‖grad φ x‖ ^ 2 :=
    setIntegral_mono_set hg.integrableOn (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall Set.subset_union_right)
  have hn := (near_bound hY hG hGb hsub hP hφ hc).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG1 hC) (sq_nonneg _))
  have hf := (far_bound hl.le hY hφ hc).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF1 (sq_nonneg _)) (sq_nonneg _))
  rw [rampFlux_integral, hsplit, mul_pow]
  set A := ∫ x in nearPart l r, Y x 0 * φ x
  set B := ∫ x in farPart l r, Y x 0 * φ x
  set I := ∫ x in G ∪ farPart l r, ‖grad φ x‖ ^ 2
  have hAB : (A + B) ^ 2 ≤ 2 * (‖Y‖ ^ 2 * (C * I) + ‖Y‖ ^ 2 * (l ^ 2 * I)) := by
    nlinarith [sq_nonneg (A - B)]
  calc l⁻¹ ^ 2 * (A + B) ^ 2
      ≤ l⁻¹ ^ 2 * (2 * (‖Y‖ ^ 2 * (C * I) + ‖Y‖ ^ 2 * (l ^ 2 * I))) :=
        mul_le_mul_of_nonneg_left hAB (sq_nonneg _)
    _ = _ := by ring

/-- One on the inner cells, zero outside `N` cells, linear on the first and the last cell. -/
def plateau (l : ℝ) (N : ℕ) (s : ℝ) : ℝ := ramp l s - ramp l (s - ((N : ℤ) - 1 : ℤ) * l)

theorem plateau_abs (hl : 0 < l) (N : ℕ) (s : ℝ) : |plateau l N s| ≤ 1 := by
  rw [plateau, abs_le]
  constructor <;> linarith [ramp_nonneg hl s, ramp_le hl s,
    ramp_nonneg hl (s - ((N : ℤ) - 1 : ℤ) * l), ramp_le hl (s - ((N : ℤ) - 1 : ℤ) * l)]

theorem plateau_measurable (l : ℝ) (N : ℕ) : Measurable (plateau l N) :=
  (ramp_measurable l).sub ((ramp_measurable l).comp (measurable_id.sub_const _))

theorem plateau_outside (hl : 0 < l) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≤ 0 ∨ N * l ≤ s) :
    plateau l N s = 0 := by
  have hN' : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hp : 0 ≤ ((N : ℝ) - 1) * l := mul_nonneg hN' hl.le
  unfold plateau
  push_cast
  rcases hs with h | h
  · rw [ramp_zero hl h, ramp_zero hl (by linarith), sub_zero]
  · rw [ramp_one hl (by nlinarith), ramp_one hl (by nlinarith), sub_self]

theorem plateau_inside (hl : 0 < l) {N : ℕ} {s : ℝ} (h1 : l ≤ s) (h2 : s ≤ ((N : ℝ) - 1) * l) :
    plateau l N s = 1 := by
  unfold plateau
  push_cast
  rw [ramp_one hl h1, ramp_zero hl (by linarith), sub_zero]

/-- The glued field: the periodic field on the inner cells, closed off at both ends. -/
theorem exists_glued (hl : 0 < l) {Y : PerFlow l} (hY : Y ∈ perSol l) {z w : Flow}
    (hz : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ⟪z x, grad φ x⟫_ℝ = ∫ x, rampFlux Y x * φ x)
    (hw : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ⟪w x, grad φ x⟫_ℝ = ∫ x, rampFlux Y x * φ x) {N : ℕ} (hN : 1 ≤ N) :
    ∃ Z ∈ sol, ⇑Z =ᵐ[volume] fun x => plateau l N (x 0) • perExt l Y x + z x -
      w (shift (-(((N : ℤ) - 1 : ℤ) * l)) x) := by
  set k : ℤ := (N : ℤ) - 1 with hk
  have hP : MemLp (fun x => plateau l N (x 0) • perExt l Y x) 2 (volume : Measure X) := by
    have h1 : MemLp ((box 0 (N * l)).indicator (perExt l Y)) 2 (volume : Measure X) := by
      rw [memLp_indicator_iff_restrict (box_measurable _ _).nullMeasurableSet]
      exact perExt_memLp hl Y _ _
    refine h1.of_le (((plateau_measurable l N).comp (coord_measurable 0)).aestronglyMeasurable.smul
      (perExt_aesm hl Y).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ box 0 (N * l)
    · rw [Set.indicator_of_mem h, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (plateau_abs hl N _)
    · rw [plateau_outside hl hN]
      · simp
      · by_contra hh
        push Not at hh
        exact h ⟨hh.1.le, hh.2⟩
  have hw' : MemLp (fun x => w (shift (-(k * l)) x)) 2 (volume : Measure X) :=
    (Lp.memLp w).comp_measurePreserving (shift_mp _)
  have hF := (hP.add (Lp.memLp z)).sub hw'
  refine ⟨hF.toLp _, toLp_mem_sol hF fun φ hφ hc => ?_, hF.coeFn_toLp⟩
  have hg := grad_memLp hφ hc
  have i1 := integrable_inner_of_memLp hP hg
  have i2 := integrable_inner_of_memLp (Lp.memLp z) hg
  have i3 := integrable_inner_of_memLp hw' hg
  have hsum : ∫ x, ⟪(((fun x => plateau l N (x 0) • perExt l Y x) + ⇑z) -
      fun x => w (shift (-(k * l)) x)) x, grad φ x⟫_ℝ =
      (∫ x, ⟪plateau l N (x 0) • perExt l Y x, grad φ x⟫_ℝ) + (∫ x, ⟪z x, grad φ x⟫_ℝ) -
        ∫ x, ⟪w (shift (-(k * l)) x), grad φ x⟫_ℝ := by
    have h1 := integral_sub (i1.add i2) i3
    simp only [Pi.add_apply] at h1
    rw [integral_add i1 i2] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, inner_sub_left, inner_add_left]
  have hbase := perExt_integrable hl Y hg (grad_compact hc)
  have hr (c : ℝ) : Integrable (fun x : X => ramp l (x 0 - c) * ⟪perExt l Y x, grad φ x⟫_ℝ)
      volume := by
    refine hbase.norm.mono' (((ramp_measurable l).comp
      ((coord_measurable 0).sub_const c)).aestronglyMeasurable.mul hbase.1)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (ramp_nonneg hl _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ramp_le hl _)
  have hbox (ψ : X → ℝ) : ∫ x in box 0 l, perExt l Y x 0 * ψ x = ∫ x in box 0 l, Y x 0 * ψ x :=
    setIntegral_congr_fun (box_measurable _ _) fun x hx => by simp only [perExt_box hl _ hx]
  have e1 : ∫ x, ⟪plateau l N (x 0) • perExt l Y x, grad φ x⟫_ℝ =
      -(∫ x, rampFlux Y x * φ x) + ∫ x, rampFlux Y x * φ (shift (k * l) x) := by
    have h0 := ramp_identity_shift hl hY 0 hφ hc
    have h1 := ramp_identity_shift hl hY k hφ hc
    have hsplit : ∫ x, ⟪plateau l N (x 0) • perExt l Y x, grad φ x⟫_ℝ =
        (∫ x, ramp l (x 0 - ((0 : ℤ) : ℝ) * l) * ⟪perExt l Y x, grad φ x⟫_ℝ) -
          ∫ x, ramp l (x 0 - k * l) * ⟪perExt l Y x, grad φ x⟫_ℝ := by
      rw [← integral_sub (hr _) (hr _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [plateau, inner_smul_left, ← hk]
      simp; ring
    rw [hsplit, h0, h1, hbox, hbox, rampFlux_integral, rampFlux_integral]
    simp
  have e3 : ∫ x, ⟪w (shift (-(k * l)) x), grad φ x⟫_ℝ =
      ∫ x, rampFlux Y x * φ (shift (k * l) x) := by
    have h1 := hw _ (hφ.comp (shift_contDiff (k * l))) (compact_comp_shift hc (k * l))
    simp only [Function.comp_def] at h1
    rw [← h1, ← integral_shift (k * l)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [shift_neg_shift, grad_comp_shift]
  rw [hsum, e1, hz φ hφ hc, e3]; ring

end Wake
end

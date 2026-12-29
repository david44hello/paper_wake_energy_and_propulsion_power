-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.TheoremFour

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### A cylinder and its cutoff -/

/-- The open cylinder of radius `R` between two axial positions. -/
def cylinderRegion (a b R : ℝ) (hab : a < b) (hR : 0 < R) : Region where
  set := {x | a < x 0 ∧ x 0 < b ∧ rsq x < R ^ 2}
  isOpen := (isOpen_lt continuous_const (coord_continuous 0)).inter
    ((isOpen_lt (coord_continuous 0) continuous_const).inter
      (isOpen_lt rsq_continuous continuous_const))
  nonempty := ⟨((a + b) / 2) • unitVec 0, by simp [unitVec]; linarith, by simp [unitVec]; linarith,
    by simp [unitVec, rsq, hR]⟩
  bounded := by
    refine (Metric.isBounded_closedBall (x := (0 : X)) (r := 2 * (|a| + |b| + R))).subset
      fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hx
    refine ball_of_support (R := |a| + |b| + R) (by positivity) ?_ ?_ le_rfl
    · rw [abs_le]
      constructor
      · linarith [neg_abs_le a, abs_nonneg b]
      · linarith [le_abs_self b, abs_nonneg a]
    · exact h3.le.trans (pow_le_pow_left₀ hR.le (by linarith [abs_nonneg a, abs_nonneg b]) 2)

theorem cylinder_closure {a b R : ℝ} (hab : a < b) (hR : 0 < R) {x : X}
    (hx : x ∈ closure (cylinderRegion a b R hab hR).set) :
    a ≤ x 0 ∧ x 0 ≤ b ∧ rsq x ≤ R ^ 2 := by
  have hc : IsClosed {x : X | a ≤ x 0 ∧ x 0 ≤ b ∧ rsq x ≤ R ^ 2} :=
    (isClosed_le continuous_const (coord_continuous 0)).inter
      ((isClosed_le (coord_continuous 0) continuous_const).inter
        (isClosed_le rsq_continuous continuous_const))
  have hsub : (cylinderRegion a b R hab hR).set ⊆ {x : X | a ≤ x 0 ∧ x 0 ≤ b ∧ rsq x ≤ R ^ 2} :=
    fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
  exact closure_minimal hsub hc hx

/-- A cutoff that vanishes at distance two from the cylinder. -/
def tubeCutoff (a b R : ℝ) (x : X) : ℝ :=
  Real.smoothTransition (x 0 - a + 2) *
    (Real.smoothTransition (b + 2 - x 0) * Real.smoothTransition (R ^ 2 + 2 - rsq x))

theorem tubeCutoff_support {a b R : ℝ} {x : X} (h : tubeCutoff a b R x ≠ 0) :
    a - 2 < x 0 ∧ x 0 < b + 2 ∧ rsq x < R ^ 2 + 2 := by
  have h1 := left_ne_zero_of_mul h
  have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have h3 := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc; exact h1 (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hc]))
  · by_contra hc; exact h2 (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hc]))
  · by_contra hc; exact h3 (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hc]))

theorem tubeCutoff_abs (a b R : ℝ) (x : X) : |tubeCutoff a b R x| ≤ 1 := by
  have h0 (s : ℝ) := Real.smoothTransition.nonneg s
  have h1 (s : ℝ) := Real.smoothTransition.le_one s
  unfold tubeCutoff
  rw [abs_of_nonneg (mul_nonneg (h0 _) (mul_nonneg (h0 _) (h0 _)))]
  exact (mul_le_of_le_one_left (mul_nonneg (h0 _) (h0 _)) (h1 _)).trans
    ((mul_le_of_le_one_left (h0 _) (h1 _)).trans (h1 _))

/-- The closed set that contains the support of the cutoff. -/
def wideTube (a b R : ℝ) : Set X := {x | a - 2 ≤ x 0 ∧ x 0 ≤ b + 2 ∧ rsq x ≤ R ^ 2 + 2}

theorem wideTube_closed (a b R : ℝ) : IsClosed (wideTube a b R) :=
  (isClosed_le continuous_const (coord_continuous 0)).inter
    ((isClosed_le (coord_continuous 0) continuous_const).inter
      (isClosed_le rsq_continuous continuous_const))

theorem wideTube_bounded {a b R : ℝ} (hR : 0 < R) :
    wideTube a b R ⊆ Metric.closedBall (0 : X) (2 * (|a| + |b| + R + 2)) := by
  rintro x ⟨h1, h2, h3⟩
  refine ball_of_support (R := |a| + |b| + R + 2) (by positivity) ?_ ?_ le_rfl
  · rw [abs_le]
    constructor
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  · have h4 : (R + 2) ^ 2 ≤ (|a| + |b| + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg a, abs_nonneg b]) 2
    nlinarith

theorem wideTube_volume {a b R : ℝ} (hab : a < b) (hR : 0 < R) :
    (volume : Measure X).real (wideTube a b R) ≤ (b - a + 6) * (π * (R + 2) ^ 2) := by
  have hl : 0 ≤ b - a + 6 := by linarith
  have hR' : 0 < R + 2 := by linarith
  obtain ⟨h1, h2⟩ := axial_sq hl (disk_area hR').1 (disk_measurable (R + 2))
  rw [(disk_area hR').2] at h2
  rw [← h2]
  set c : ℝ := a - 3 with hc
  have hm : MeasurableSet (wideTube a b R) := (wideTube_closed a b R).measurableSet
  have hv : volume (shift c ⁻¹' wideTube a b R) = volume (wideTube a b R) :=
    (shift_mp c).measure_preimage hm.nullMeasurableSet
  have hfin : volume (shift c ⁻¹' wideTube a b R) ≠ ⊤ := by
    rw [hv]; exact (Metric.isBounded_closedBall.subset (wideTube_bounded hR)).measure_lt_top.ne
  have hsub : shift c ⁻¹' wideTube a b R ⊆ slab 0 (b - a + 6) := by
    rintro x ⟨h3, h4, _⟩
    rw [shift_zero_coord] at h3 h4
    exact ⟨by linarith, by linarith⟩
  have hone : ∀ x ∈ shift c ⁻¹' wideTube a b R, disk (R + 2) (x 1, x 2) ^ 2 = 1 := by
    rintro x ⟨_, _, h5⟩
    rw [rsq_shift] at h5
    have h6 : x 1 ^ 2 + x 2 ^ 2 < (R + 2) ^ 2 := by unfold rsq at h5; nlinarith
    rw [show disk (R + 2) (x 1, x 2) = 1 from ite_eq_left h6, one_pow]
  rw [Measure.real, ← hv]
  change (volume : Measure X).real (shift c ⁻¹' wideTube a b R) ≤ _
  have hm' : MeasurableSet (shift c ⁻¹' wideTube a b R) := (shift_emb c).measurable hm
  calc _ = ∫ x in shift c ⁻¹' wideTube a b R, disk (R + 2) (x 1, x 2) ^ 2 := by
        rw [setIntegral_congr_fun hm' hone, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := setIntegral_mono_set h1 (Eventually.of_forall fun x => sq_nonneg _)
        (Eventually.of_forall hsub)

theorem tubeCutoff_smooth (a b R : ℝ) : ContDiff ℝ ∞ (tubeCutoff a b R) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun x : X => x i) :=
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  refine (Real.smoothTransition.contDiff.comp ((h0.sub contDiff_const).add contDiff_const)).mul
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub h0)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub ?_)))
  exact (h1.pow 2).add (h2.pow 2)

theorem tubeCutoff_compact {a b R : ℝ} (hR : 0 < R) : HasCompactSupport (tubeCutoff a b R) := by
  refine (isCompact_closedBall (0 : X) (2 * (|a| + |b| + R + 2))).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall)
  obtain ⟨h1, h2, h3⟩ := tubeCutoff_support hx
  exact wideTube_bounded hR ⟨h1.le, h2.le, h3.le⟩

/-- The cutoff of the cylinder. -/
def cylinderCutoff (a b R : ℝ) (hab : a < b) (hR : 0 < R) :
    Cutoff (cylinderRegion a b R hab hR) where
  value := tubeCutoff a b R
  smooth := tubeCutoff_smooth a b R
  compact := tubeCutoff_compact hR
  near := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := cylinder_closure hab hR hx
    have ho : IsOpen {y : X | a - 1 < y 0 ∧ y 0 < b + 1 ∧ rsq y < R ^ 2 + 1} :=
      (isOpen_lt continuous_const (coord_continuous 0)).inter
        ((isOpen_lt (coord_continuous 0) continuous_const).inter
          (isOpen_lt rsq_continuous continuous_const))
    filter_upwards [ho.mem_nhds ⟨by linarith, by linarith, by linarith⟩] with y hy
    obtain ⟨h4, h5, h6⟩ := hy
    unfold tubeCutoff
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

/-! ### The axial impulse and the strain -/

theorem admissible_mono {S T : Set X} (h : S ⊆ T) : admissible S ≤ admissible T := by
  intro u hu
  refine ⟨hu.1, Submodule.orthogonal_le ?_ hu.2⟩
  refine Submodule.span_mono ?_
  rintro g ⟨f, h1, h2, h3, h4⟩
  exact ⟨f, h1, h2, h3.trans (Set.compl_subset_compl.2 (closure_mono h)), h4⟩

/-- The antisymmetric part of the gradient is the weak curl. -/
theorem HasGradient.weak_curl {u : Flow} {G : Strain.DerivTensor} (h : HasGradient u G)
    {g : X → X} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ x, ⟪u x, Vortex.curl g x⟫_ℝ = ∫ x, ⟪Strain.tensorCurl G x, g x⟫_ℝ := by
  obtain ⟨f, hf, hc, hG, hv⟩ := h
  have hcg := curl_mem hg hgc
  have hgm : MemLp g 2 (volume : Measure X) := hg.continuous.memLp_of_hasCompactSupport hgc
  have h1 : Tendsto (fun n => ⟪Strain.velocityL2 (hf n) (hc n), hcg.toLp _⟫_ℝ) atTop
      (𝓝 ⟪u, hcg.toLp _⟫_ℝ) := hv.inner tendsto_const_nhds
  have h2 : Tendsto (fun n => ⟪Strain.curlL2 (hf n) (hc n), hgm.toLp _⟫_ℝ) atTop
      (𝓝 ⟪Strain.tensorCurl G, hgm.toLp _⟫_ℝ) :=
    (Strain.tendsto_curlL2 hf hc hG).inner tendsto_const_nhds
  have he (n : ℕ) : ⟪Strain.velocityL2 (hf n) (hc n), hcg.toLp _⟫_ℝ =
      ⟪Strain.curlL2 (hf n) (hc n), hgm.toLp _⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    have e1 : ⇑(Strain.velocityL2 (hf n) (hc n)) =ᵐ[volume] f n := MemLp.coeFn_toLp _
    have e2 : ⇑(Strain.curlL2 (hf n) (hc n)) =ᵐ[volume] Vortex.curl (f n) := MemLp.coeFn_toLp _
    have e3 : ∫ x, ⟪Strain.velocityL2 (hf n) (hc n) x, hcg.toLp _ x⟫_ℝ =
        ∫ x, ⟪f n x, Vortex.curl g x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [e1, hcg.coeFn_toLp] with x h3 h4
      rw [h3, h4]
    have e4 : ∫ x, ⟪Strain.curlL2 (hf n) (hc n) x, hgm.toLp _ x⟫_ℝ =
        ∫ x, ⟪Vortex.curl (f n) x, g x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [e2, hgm.coeFn_toLp] with x h3 h4
      rw [h3, h4]
    rw [e3, e4]
    exact CurlIBP.smooth (f n) g (hf n) (hc n) hg hgc
  simp only [he] at h1
  have h5 := tendsto_nhds_unique h1 h2
  rw [L2.inner_def, L2.inner_def] at h5
  have e5 : ∫ x, ⟪u x, hcg.toLp _ x⟫_ℝ = ∫ x, ⟪u x, Vortex.curl g x⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hcg.coeFn_toLp] with x h4
    rw [h4]
  have e6 : ∫ x, ⟪Strain.tensorCurl G x, hgm.toLp _ x⟫_ℝ =
      ∫ x, ⟪Strain.tensorCurl G x, g x⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hgm.coeFn_toLp] with x h4
    rw [h4]
  rw [e5, e6] at h5
  exact h5

theorem potential_bound {a b R : ℝ} (hR : 0 < R) (x : X) :
    ‖vectorPotential (tubeCutoff a b R) 0 (.inl 0) x‖ ^ 2 ≤
      (wideTube a b R).indicator (fun _ => (R + 2) ^ 2 / 4) x := by
  have hv : vectorPotential (tubeCutoff a b R) 0 (.inl 0) x =
      (tubeCutoff a b R x / 2) • cross (unitVec 0) (x - 0) := rfl
  by_cases h : tubeCutoff a b R x = 0
  · rw [hv, h]
    simp only [zero_div, zero_smul, norm_zero]
    rw [zero_pow two_ne_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) x
  · obtain ⟨h1, h2, h3⟩ := tubeCutoff_support h
    rw [Set.indicator_of_mem (show x ∈ wideTube a b R from ⟨h1.le, h2.le, h3.le⟩), hv, norm_smul,
      mul_pow]
    have h4 : ‖cross (unitVec 0) (x - 0)‖ ^ 2 = rsq x := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, CurlTests.cross0, CurlTests.cross1, CurlTests.cross2,
        CurlTests.unit_coord, sub_zero]
      simp +decide [rsq]; ring
    rw [h4, Real.norm_eq_abs, sq_abs, div_pow]
    have h5 : tubeCutoff a b R x ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (tubeCutoff_abs a b R x)
    have h6 : rsq x ≤ (R + 2) ^ 2 := by nlinarith
    have h7 : 0 ≤ rsq x := by unfold rsq; positivity
    nlinarith

/-- The axial coordinate, measured from `s` and cut off far from a cylinder. -/
def heightCut (a b R s : ℝ) (x : X) : ℝ := tubeCutoff a b R x * (x 0 - s)

theorem heightCut_smooth (a b R s : ℝ) : ContDiff ℝ ∞ (heightCut a b R s) :=
  (tubeCutoff_smooth a b R).mul
    (((EuclideanSpace.proj 0 : X →L[ℝ] ℝ).contDiff).sub contDiff_const)

theorem heightCut_compact {a b R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasCompactSupport (heightCut a b R s) := (tubeCutoff_compact hR).mul_right

/-- In the cylinder the gradient is the axial unit vector. -/
theorem heightCut_grad {a b R : ℝ} (hab : a < b) (hR : 0 < R) (s : ℝ) {x : X}
    (hx : x ∈ (cylinderRegion a b R hab hR).set) : grad (heightCut a b R s) x = unitVec 0 := by
  have hev : heightCut a b R s =ᶠ[𝓝 x] fun y : X => y 0 - s := by
    filter_upwards [(cylinderCutoff a b R hab hR).near x (subset_closure hx)] with y hy
    have h1 : tubeCutoff a b R y = 1 := hy
    rw [heightCut, h1, one_mul]
  refine ext_inner_right ℝ fun z => ?_
  rw [grad_inner, hev.fderiv_eq, fderiv_sub_const,
    show fderiv ℝ (fun y : X => y 0) x = (EuclideanSpace.proj 0 : X →L[ℝ] ℝ) from
      (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).fderiv]
  simp [unitVec, EuclideanSpace.inner_single_left]

/-- The square integral of the cut off coordinate, for a cylinder of radius `ℓ` around `s`. -/
theorem heightCut_sq {s ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x, heightCut (s - ℓ) (s + ℓ) ℓ s x ^ 2 ≤
      (2 * ℓ + 6) * (π * (ℓ + 2) ^ 2) * (ℓ + 2) ^ 2 := by
  have hab : s - ℓ < s + ℓ := by linarith
  have hm : MeasurableSet (wideTube (s - ℓ) (s + ℓ) ℓ) := (wideTube_closed _ _ _).measurableSet
  have hfin : volume (wideTube (s - ℓ) (s + ℓ) ℓ) ≠ ⊤ :=
    (Metric.isBounded_closedBall.subset (wideTube_bounded hℓ)).measure_lt_top.ne
  have hle (x : X) : heightCut (s - ℓ) (s + ℓ) ℓ s x ^ 2 ≤
      (wideTube (s - ℓ) (s + ℓ) ℓ).indicator (fun _ => (ℓ + 2) ^ 2) x := by
    by_cases h : tubeCutoff (s - ℓ) (s + ℓ) ℓ x = 0
    · rw [heightCut, h, zero_mul, zero_pow two_ne_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) x
    · obtain ⟨h1, h2, h3⟩ := tubeCutoff_support h
      rw [Set.indicator_of_mem (show x ∈ wideTube (s - ℓ) (s + ℓ) ℓ from
        ⟨h1.le, h2.le, h3.le⟩), heightCut, mul_pow]
      have h4 : tubeCutoff (s - ℓ) (s + ℓ) ℓ x ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (tubeCutoff_abs _ _ _ x)
      have h5 : (x 0 - s) ^ 2 ≤ (ℓ + 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2
      nlinarith [sq_nonneg (x 0 - s), sq_nonneg (tubeCutoff (s - ℓ) (s + ℓ) ℓ x)]
  calc ∫ x, heightCut (s - ℓ) (s + ℓ) ℓ s x ^ 2
      ≤ ∫ x, (wideTube (s - ℓ) (s + ℓ) ℓ).indicator (fun _ => (ℓ + 2) ^ 2) x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
          ((integrable_indicator_iff hm).2 (integrableOn_const hfin)) (Eventually.of_forall hle)
    _ = (volume : Measure X).real (wideTube (s - ℓ) (s + ℓ) ℓ) * (ℓ + 2) ^ 2 := by
        rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
    _ ≤ (s + ℓ - (s - ℓ) + 6) * (π * (ℓ + 2) ^ 2) * (ℓ + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (wideTube_volume hab hℓ) (by positivity)
    _ = _ := by ring

/-- A confined wake with a large axial impulse has a large strain. The field `v` agrees with the
velocity `u` outside the body `B`, which lies in a cylinder of radius `ℓ` around `s`. In the body
`v` need not be solenoidal. -/
theorem impulse_strain {ρ a b R s ℓ : ℝ} (hab : a < b) (hR : 0 < R) (hℓ : 0 < ℓ) {u v : Flow}
    {P : Fin 4 → ℝ} (hP : HasImpulse ρ u P)
    (hu : u ∈ admissible (cylinderRegion a b R hab hR).set)
    {G : Strain.DerivTensor} (hG : HasGradient v G) {B : Set X}
    (hB : B ⊆ (cylinderRegion a b R hab hR).set)
    (hBs : B ⊆ (cylinderRegion (s - ℓ) (s + ℓ) ℓ (by linarith) hℓ).set)
    (he : ∀ᵐ x ∂(volume : Measure X), x ∉ B → v x = u x) :
    P 0 ^ 2 ≤ ρ ^ 2 * (2 * ((b - a + 6) * (π * (R + 2) ^ 2) * ((R + 2) ^ 2 / 4)) +
        3 * ((2 * ℓ + 6) * (π * (ℓ + 2) ^ 2) * (ℓ + 2) ^ 2)) *
      (2 * ∑ i, ∑ j, ‖Strain.symPart G i j‖ ^ 2) := by
  set D := cylinderRegion a b R hab hR with hD
  let η : Cutoff D := cylinderCutoff a b R hab hR
  set A : X → X := vectorPotential (tubeCutoff a b R) 0 (.inl 0) with hA
  have hAs : ContDiff ℝ ∞ A := potential_smooth (tubeCutoff_smooth a b R) 0 _
  have hAc : HasCompactSupport A := potential_compact (tubeCutoff_compact hR) 0 _
  have hAm : MemLp A 2 (volume : Measure X) := hAs.continuous.memLp_of_hasCompactSupport hAc
  have hcm := curl_mem hAs hAc
  set w := Strain.tensorCurl G with hwd
  -- the impulse of the velocity, compared with the field `v`
  have h1 : P 0 = ρ * ∫ x, ⟪u x, Vortex.curl A x⟫_ℝ := hP.eq_impulse η hu 0
  set ψ : X → ℝ := heightCut (s - ℓ) (s + ℓ) ℓ s with hψ
  have hψs : ContDiff ℝ ∞ ψ := heightCut_smooth _ _ _ _
  have hψc : HasCompactSupport ψ := heightCut_compact hℓ s
  have hψm : MemLp ψ 2 (volume : Measure X) := hψs.continuous.memLp_of_hasCompactSupport hψc
  have hcurl : ∀ᵐ x ∂(volume : Measure X), x ∈ D.set → Vortex.curl A x = unitVec 0 := by
    filter_upwards [η.test_agrees 0 (.inl 0), η.test_rep 0 (.inl 0)] with x h2 h3 hx
    have h4 := h2 hx
    rw [h3] at h4
    exact h4
  have h2 : (∫ x, ⟪v x, Vortex.curl A x⟫_ℝ) - (∫ x, ⟪u x, Vortex.curl A x⟫_ℝ) =
      -⟪trace G, hψm.toLp ψ⟫_ℝ := by
    have hgm := grad_memLp hψs hψc
    have h3 := mem_sol_iff.1 hu.1 ψ hψs hψc
    have i1 : Integrable (fun x => ⟪v x, Vortex.curl A x⟫_ℝ) volume :=
      integrable_inner_of_memLp (Lp.memLp v) hcm
    have i2 : Integrable (fun x => ⟪u x, Vortex.curl A x⟫_ℝ) volume :=
      integrable_inner_of_memLp (Lp.memLp u) hcm
    have i3 : Integrable (fun x => ⟪v x, grad ψ x⟫_ℝ) volume :=
      integrable_inner_of_memLp (Lp.memLp v) hgm
    have i4 : Integrable (fun x => ⟪u x, grad ψ x⟫_ℝ) volume :=
      integrable_inner_of_memLp (Lp.memLp u) hgm
    rw [← hG.weak_divergence hψs hψc hψm, ← sub_zero (∫ x, ⟪v x, grad ψ x⟫_ℝ), ← h3,
      ← integral_sub i1 i2, ← integral_sub i3 i4]
    apply integral_congr_ae
    filter_upwards [he, hcurl] with x h4 h5
    rw [← inner_sub_left, ← inner_sub_left]
    by_cases hx : x ∈ B
    · rw [h5 (hB hx), hψ, heightCut_grad (by linarith) hℓ s (hBs hx)]
    · rw [h4 hx, sub_self, inner_zero_left, inner_zero_left]
  have h3 : ∫ x, ⟪u x, Vortex.curl A x⟫_ℝ =
      (∫ x, ⟪w x, A x⟫_ℝ) + ⟪trace G, hψm.toLp ψ⟫_ℝ := by
    have h4 := hG.weak_curl hAs hAc
    linarith
  have h7 : ⟪trace G, hψm.toLp ψ⟫_ℝ ^ 2 ≤ ‖trace G‖ ^ 2 *
      ((2 * ℓ + 6) * (π * (ℓ + 2) ^ 2) * (ℓ + 2) ^ 2) := by
    have h8 : ‖hψm.toLp ψ‖ ^ 2 = ∫ x, ψ x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hψm.coeFn_toLp] with x hx
      rw [hx, Real.inner_apply]; ring
    calc ⟪trace G, hψm.toLp ψ⟫_ℝ ^ 2 ≤ (‖trace G‖ * ‖hψm.toLp ψ‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖trace G‖ ^ 2 * ∫ x, ψ x ^ 2 := by rw [mul_pow, h8]
      _ ≤ _ := mul_le_mul_of_nonneg_left (heightCut_sq hℓ) (sq_nonneg _)
  -- Cauchy-Schwarz
  have h4 : (∫ x, ⟪w x, A x⟫_ℝ) ^ 2 ≤ ‖w‖ ^ 2 * ∫ x, ‖A x‖ ^ 2 := by
    have h5 : ∫ x, ⟪w x, A x⟫_ℝ = ⟪w, hAm.toLp A⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hAm.coeFn_toLp] with x hx
      rw [hx]
    have h6 : ∫ x, ‖A x‖ ^ 2 = ‖hAm.toLp A‖ ^ 2 := by
      rw [sq_integral]
      apply integral_congr_ae
      filter_upwards [hAm.coeFn_toLp] with x hx
      rw [hx]
    rw [h5, h6, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h5 : ∫ x, ‖A x‖ ^ 2 ≤ (b - a + 6) * (π * (R + 2) ^ 2) * ((R + 2) ^ 2 / 4) := by
    have hm : MeasurableSet (wideTube a b R) := (wideTube_closed a b R).measurableSet
    have hfin : volume (wideTube a b R) ≠ ⊤ :=
      (Metric.isBounded_closedBall.subset (wideTube_bounded hR)).measure_lt_top.ne
    calc ∫ x, ‖A x‖ ^ 2 ≤ ∫ x, (wideTube a b R).indicator (fun _ => (R + 2) ^ 2 / 4) x :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            ((integrable_indicator_iff hm).2 (integrableOn_const hfin))
            (Eventually.of_forall fun x => potential_bound hR x)
      _ = (volume : Measure X).real (wideTube a b R) * ((R + 2) ^ 2 / 4) := by
          rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (wideTube_volume hab hR) (by positivity)
  set S := ∑ i, ∑ j, ‖Strain.symPart G i j‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  set CA := (b - a + 6) * (π * (R + 2) ^ 2) * ((R + 2) ^ 2 / 4) with hCA
  set CB := (2 * ℓ + 6) * (π * (ℓ + 2) ^ 2) * (ℓ + 2) ^ 2 with hCB
  have hCA0 : 0 ≤ CA := (integral_nonneg fun x => sq_nonneg _).trans h5
  have hCB0 : 0 ≤ CB := by have := Real.pi_pos; positivity
  have h8 : (∫ x, ⟪w x, A x⟫_ℝ) ^ 2 ≤ 2 * S * CA :=
    h4.trans (mul_le_mul hG.curl_le h5 (integral_nonneg fun x => sq_nonneg _) (by positivity))
  have h9 : ⟪trace G, hψm.toLp ψ⟫_ℝ ^ 2 ≤ 3 * S * CB :=
    h7.trans (mul_le_mul_of_nonneg_right (trace_sq G) hCB0)
  rw [h1, h3, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [sq_nonneg ((∫ x, ⟪w x, A x⟫_ℝ) - ⟪trace G, hψm.toLp ψ⟫_ℝ)]

end Wake
end

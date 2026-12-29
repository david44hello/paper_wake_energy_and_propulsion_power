-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Unfold
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### Radial integrals in the plane -/

theorem radial (F : ℝ → ℝ) :
    (Integrable (fun y : ℝ × ℝ => F (y.1 ^ 2 + y.2 ^ 2)) volume ↔
      IntegrableOn (fun r : ℝ => r * F (r ^ 2)) (Set.Ioi 0) volume) ∧
    ∫ y : ℝ × ℝ, F (y.1 ^ 2 + y.2 ^ 2) = 2 * π * ∫ r in Set.Ioi (0 : ℝ), r * F (r ^ 2) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hemb := Complex.measurableEquivRealProd.measurableEmbedding
  have he : ((fun y : ℝ × ℝ => F (y.1 ^ 2 + y.2 ^ 2)) ∘ Complex.measurableEquivRealProd) =
      fun z : ℂ => F (‖z‖ ^ 2) := by
    funext z
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_apply]
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hball : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
    rw [Measure.real, Complex.volume_ball]; simp
  constructor
  · rw [← hmp.integrable_comp_emb hemb, he,
      integrable_fun_norm_addHaar (volume : Measure ℂ) (f := fun r => F (r ^ 2))]
    simp
  · rw [← hmp.integral_comp hemb]
    have h1 : ∫ z : ℂ, F ((Complex.measurableEquivRealProd z).1 ^ 2 +
        (Complex.measurableEquivRealProd z).2 ^ 2) = ∫ z : ℂ, F (‖z‖ ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun z => congrFun he z)
    rw [h1, integral_fun_norm_addHaar (volume : Measure ℂ) (fun r => F (r ^ 2)), hball]
    simp; ring

/-- Moments of a disk. -/
theorem disk_moment {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    Integrable (fun y : ℝ × ℝ => if y.1 ^ 2 + y.2 ^ 2 < a ^ 2 then c + d * (y.1 ^ 2 + y.2 ^ 2)
      else 0) volume ∧
    ∫ y : ℝ × ℝ, (if y.1 ^ 2 + y.2 ^ 2 < a ^ 2 then c + d * (y.1 ^ 2 + y.2 ^ 2) else 0) =
      c * (π * a ^ 2) + d * (π * a ^ 4 / 2) := by
  obtain ⟨h1, h2⟩ := radial fun u => if u < a ^ 2 then c + d * u else 0
  have he : ∀ r ∈ Set.Ioi (0 : ℝ), r * (if r ^ 2 < a ^ 2 then c + d * r ^ 2 else 0) =
      (Set.Ioo 0 a).indicator (fun r => c * r + d * r ^ 3) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases h : r < a
    · rw [ite_eq_left (pow_lt_pow_left₀ h hr0.le two_ne_zero),
        Set.indicator_of_mem (show r ∈ Set.Ioo 0 a from ⟨hr0, h⟩)]; ring
    · rw [ite_eq_right (not_lt.2 (pow_le_pow_left₀ ha.le (not_lt.1 h) 2)),
        Set.indicator_of_notMem (show r ∉ Set.Ioo 0 a from fun hh => h hh.2), mul_zero]
  have hci : IntervalIntegrable (fun r : ℝ => c * r + d * r ^ 3) volume 0 a :=
    (by fun_prop : Continuous fun r : ℝ => c * r + d * r ^ 3).intervalIntegrable _ _
  have hii : IntegrableOn (fun r : ℝ => c * r + d * r ^ 3) (Set.Ioo 0 a) volume :=
    hci.1.mono_set Set.Ioo_subset_Ioc_self
  have hss : Set.Ioo 0 a ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 a :=
    Set.inter_eq_left.2 Set.Ioo_subset_Ioi_self
  constructor
  · rw [h1, integrableOn_congr_fun he measurableSet_Ioi]
    exact ((integrable_indicator_iff measurableSet_Ioo).2 hii).integrableOn
  · rw [h2, setIntegral_congr_fun measurableSet_Ioi he, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, hss, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun r : ℝ => c * r).intervalIntegrable
        _ _) ((by fun_prop : Continuous fun r : ℝ => d * r ^ 3).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num; ring

/-- The integral of the inverse fourth power outside a disk. -/
theorem exterior_moment {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ × ℝ => if y.1 ^ 2 + y.2 ^ 2 < a ^ 2 then 0
      else ((y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹) volume ∧
    ∫ y : ℝ × ℝ, (if y.1 ^ 2 + y.2 ^ 2 < a ^ 2 then 0 else ((y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹) =
      π / a ^ 2 := by
  obtain ⟨h1, h2⟩ := radial fun u => if u < a ^ 2 then 0 else (u ^ 2)⁻¹
  have he : ∀ r ∈ Set.Ioi (0 : ℝ), r * (if r ^ 2 < a ^ 2 then 0 else ((r ^ 2) ^ 2)⁻¹) =
      (Set.Ici a).indicator (fun r => (r ^ 3)⁻¹) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases h : r < a
    · rw [ite_eq_left (pow_lt_pow_left₀ h hr0.le two_ne_zero),
        Set.indicator_of_notMem fun hh => not_le.2 h hh, mul_zero]
    · rw [ite_eq_right (not_lt.2 (pow_le_pow_left₀ ha.le (not_lt.1 h) 2)),
        Set.indicator_of_mem (not_lt.1 h)]
      field_simp
  have hder : ∀ r ∈ Set.Ici a, HasDerivAt (fun r : ℝ => -(1 / 2) * (r ^ 2)⁻¹) ((r ^ 3)⁻¹) r := by
    intro r hr
    have hr0 : r ≠ 0 := (ha.trans_le hr).ne'
    have h3 := (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr0)).const_mul (-(1 / 2) : ℝ))
    convert h3 using 1
    field_simp; norm_num; ring
  have hpos : ∀ r ∈ Set.Ioi a, 0 ≤ (r ^ 3)⁻¹ := fun r hr => by
    have : 0 < r := ha.trans hr
    positivity
  have hlim : Tendsto (fun r : ℝ => -(1 / 2) * (r ^ 2)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_mul (-(1 / 2) : ℝ)
    simpa using this
  have hii := integrableOn_Ioi_deriv_of_nonneg' hder hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos hlim
  have hss : Set.Ici a ∩ Set.Ioi (0 : ℝ) = Set.Ici a :=
    Set.inter_eq_left.2 fun r hr => ha.trans_le hr
  constructor
  · rw [h1, integrableOn_congr_fun he measurableSet_Ioi]
    exact ((integrable_indicator_iff measurableSet_Ici).2
      (by rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hii)).integrableOn
  · rw [h2, setIntegral_congr_fun measurableSet_Ioi he, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hss, integral_Ici_eq_integral_Ioi, hval]
    field_simp; ring

/-- A function of the cross-section, integrated over a slab. -/
theorem slab_plane {a b : ℝ} (hab : a ≤ b) {h : ℝ × ℝ → ℝ} (hh : Integrable h volume) :
    IntegrableOn (fun x : X => h (x 1, x 2)) (slab a b) volume ∧
      ∫ x in slab a b, h (x 1, x 2) = (b - a) * ∫ y, h y := by
  have hprod : Integrable (fun p : ℝ × ℝ × ℝ => (Set.Ioo a b).indicator (fun _ => (1 : ℝ)) p.1 *
      h p.2) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).mul_prod hh
  have he : (fun p : ℝ × ℝ × ℝ => (slab a b).indicator (fun x : X => h (x 1, x 2)) (pt p)) =
      fun p => (Set.Ioo a b).indicator (fun _ => (1 : ℝ)) p.1 * h p.2 := by
    funext p
    by_cases hp : p.1 ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show pt p ∈ slab a b from hp), one_mul]
      rfl
    · rw [Set.indicator_of_notMem hp,
        Set.indicator_of_notMem (show pt p ∉ slab a b from fun hh => hp hh), zero_mul]
  constructor
  · rw [← integrable_indicator_iff (slab_measurable a b), ← pt_mp.integrable_comp_emb pt_emb]
    change Integrable (fun p => (slab a b).indicator (fun x : X => h (x 1, x 2)) (pt p)) volume
    rw [he]; exact hprod
  · rw [← integral_indicator (slab_measurable a b), ← integral_pt, he, Measure.volume_eq_prod,
      integral_prod_mul (fun s => (Set.Ioo a b).indicator (fun _ => (1 : ℝ)) s) h,
      integral_indicator measurableSet_Ioo]
    simp [hab]

/-! ### Integration along coordinate lines -/

/-- Coordinates with the `i`-th one first. -/
def lineCoords (i : Fin 3) : X ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i)

theorem lineCoords_apply (i : Fin 3) (x : X) :
    lineCoords i x = (x i, fun k => x (i.succAbove k)) := rfl

theorem lineCoords_mp (i : Fin 3) :
    MeasurePreserving (lineCoords i) (volume : Measure X) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

/-- A function whose integrals along all lines in one direction vanish has integral zero. -/
theorem integral_lines (i : Fin 3) {G : X → ℝ}
    (h : ∀ x, ∫ t : ℝ, G (x + t • unitVec i) = 0) : ∫ x, G x = 0 := by
  by_cases hG : Integrable G volume
  swap
  · exact integral_undef hG
  have hs := (lineCoords_mp i).symm
  rw [← hs.integral_comp (lineCoords i).symm.measurableEmbedding G, Measure.volume_eq_prod,
    integral_prod_symm (fun p => G ((lineCoords i).symm p)) ((hs.integrable_comp_emb
      (lineCoords i).symm.measurableEmbedding).2 hG)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun r => ?_)
  have hline (t : ℝ) : (lineCoords i).symm (t, r) =
      (lineCoords i).symm (0, r) + t • unitVec i := by
    apply (lineCoords i).injective
    rw [MeasurableEquiv.apply_symm_apply, lineCoords_apply]
    have h0 := (lineCoords i).apply_symm_apply (0, r)
    rw [lineCoords_apply] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    refine Prod.ext ?_ (funext fun k => ?_)
    · change t = ((lineCoords i).symm (0, r)) i + t * (unitVec i : X) i
      rw [show ((lineCoords i).symm (0, r)) i = 0 from h1, CurlTests.unit_coord,
        ite_eq_left rfl]; ring
    · have h3 : ((lineCoords i).symm (0, r)) (i.succAbove k) = r k := congrFun h2 k
      change r k = ((lineCoords i).symm (0, r)) (i.succAbove k) +
        t * (unitVec i : X) (i.succAbove k)
      rw [h3, CurlTests.unit_coord, ite_eq_right (Fin.succAbove_ne i k)]; ring
  exact (integral_congr_ae (Eventually.of_forall fun t => congrArg G (hline t))).trans (h _)

/-- A continuous function on the line that vanishes far out and is differentiable off a countable
set has a derivative of integral zero. -/
theorem integral_deriv_zero {F F' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hc : Continuous F)
    (h0 : ∀ t, K ≤ |t| → F t = 0) (h0' : ∀ t, K < |t| → F' t = 0) {s : Set ℝ} (hs : s.Countable)
    (hd : ∀ t ∉ s, HasDerivAt F (F' t) t) : ∫ t, F' t = 0 := by
  by_cases hi : Integrable F' volume
  swap
  · exact integral_undef hi
  have hle : -K ≤ K := by linarith
  have h1 : ∫ t, F' t = ∫ t in Set.Icc (-K) K, F' t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => h0' t (by
      by_contra hh
      exact ht (abs_le.1 (not_lt.1 hh)))).symm
  rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    integral_eq_of_hasDerivAt_off_countable_of_le F F' hle hs hc.continuousOn
      (fun t ht => hd t ht.2) hi.intervalIntegrable, h0 K (le_abs_self K),
    h0 (-K) (by rw [abs_neg]; exact le_abs_self K), sub_zero]

variable {S : Set X} {A Ai : X → ℝ} {φ : X → ℝ} {M : ℝ}

/-- The mixed second derivative of a smooth function. -/
def hess (φ : X → ℝ) (i j : Fin 3) (x : X) : ℝ := fderiv ℝ (fderiv ℝ φ) x (unitVec i) (unitVec j)

theorem hess_symm (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) (x : X) : hess φ i j x = hess φ j i x := by
  have : IsSymmSndFDerivAt ℝ φ x := by
    apply hφ.contDiffAt.isSymmSndFDerivAt
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  exact this _ _

theorem hess_continuous (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) : Continuous (hess φ i j) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.mp hφ).2
  exact ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply continuous_const

theorem line_hasDerivAt (i : Fin 3) (x : X) (t : ℝ) :
    HasDerivAt (fun t : ℝ => x + t • (unitVec i : X)) (unitVec i) t := by
  have h := ((hasDerivAt_id t).smul_const (unitVec i : X)).const_add x
  simpa using h

theorem grad_line (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) (x : X) (t : ℝ) :
    HasDerivAt (fun t : ℝ => grad φ (x + t • unitVec i) j) (hess φ i j (x + t • unitVec i)) t := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.mp hφ).2
  have h1 := (hd.differentiable (by simp) (x + t • unitVec i)).hasFDerivAt.comp_hasDerivAt t
    (line_hasDerivAt i x t)
  exact ((ContinuousLinearMap.apply ℝ ℝ (unitVec j)).hasFDerivAt.comp_hasDerivAt t h1)

theorem grad_continuous' (hφ : ContDiff ℝ ∞ φ) : Continuous (grad φ) := by
  have h := hφ.continuous_fderiv (by simp)
  unfold grad; fun_prop

theorem vanish_near {x : X} (h : φ =ᶠ[𝓝 x] 0) (i j : Fin 3) :
    grad φ x j = 0 ∧ hess φ i j x = 0 := by
  have h1 : fderiv ℝ φ =ᶠ[𝓝 x] fderiv ℝ (0 : X → ℝ) := h.fderiv
  constructor
  · change fderiv ℝ φ x (unitVec j) = 0
    rw [h1.eq_of_nhds]; simp
  · have h2 : fderiv ℝ (0 : X → ℝ) = fun _ => 0 := by funext y; simp
    rw [h2] at h1
    unfold hess
    rw [h1.fderiv_eq]; simp

/-- Integration by parts along one direction against a first derivative of a test function. -/
theorem parts_line {i : Fin 3} (j : Fin 3) (hS : MeasurableSet S)
    (hSi : ∀ x (t : ℝ), x + t • unitVec i ∈ S ↔ x ∈ S)
    (hA : Continuous A) (hAi : ∀ x, ∃ c : Set ℝ, c.Countable ∧ ∀ t ∉ c,
      HasDerivAt (fun t : ℝ => A (x + t • unitVec i)) (Ai (x + t • unitVec i)) t)
    (hφ : ContDiff ℝ ∞ φ) (hM : ∀ x ∈ S, M < ‖x‖ → φ =ᶠ[𝓝 x] 0) :
    ∫ x in S, (Ai x * grad φ x j + A x * hess φ i j x) = 0 := by
  rw [← integral_indicator hS]
  refine integral_lines i fun x => ?_
  by_cases hx : x ∈ S
  swap
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    exact Set.indicator_of_notMem (fun h => hx ((hSi x t).1 h)) _
  have he (t : ℝ) : S.indicator (fun x => Ai x * grad φ x j + A x * hess φ i j x)
      (x + t • unitVec i) = Ai (x + t • unitVec i) * grad φ (x + t • unitVec i) j +
        A (x + t • unitVec i) * hess φ i j (x + t • unitVec i) :=
    Set.indicator_of_mem ((hSi x t).2 hx) _
  simp only [he]
  obtain ⟨c, hc, hd⟩ := hAi x
  have hfar (t : ℝ) (ht : |M| + ‖x‖ < |t|) : φ =ᶠ[𝓝 (x + t • unitVec i)] 0 := by
    refine hM _ ((hSi x t).2 hx) ?_
    have h1 : ‖t • (unitVec i : X)‖ = |t| := by rw [norm_smul]; simp [unitVec]
    have h2 : ‖t • (unitVec i : X)‖ ≤ ‖x + t • (unitVec i : X)‖ + ‖x‖ := by
      have := norm_sub_le (x + t • (unitVec i : X)) x
      rwa [add_sub_cancel_left] at this
    linarith [le_abs_self M]
  have hline : Continuous fun t : ℝ => x + t • (unitVec i : X) := by fun_prop
  refine integral_deriv_zero (K := |M| + ‖x‖ + 1) (F := fun t => A (x + t • unitVec i) *
    grad φ (x + t • unitVec i) j) (by positivity) ?_ (fun t ht => ?_) (fun t ht => ?_) hc
    fun t ht => (hd t ht).mul (grad_line hφ i j x t)
  · exact (hA.comp hline).mul (((EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp
      (grad_continuous' hφ)).comp hline)
  · rw [(vanish_near (hfar t (by linarith)) i j).1, mul_zero]
  · obtain ⟨h1, h2⟩ := vanish_near (hfar t (by linarith)) i j
    rw [h1, h2, mul_zero, mul_zero, add_zero]

/-- The curl of a continuous potential, tested with a gradient. -/
theorem swap_derivatives {Aj : X → ℝ} {i j : Fin 3} (hS : MeasurableSet S)
    (hSi : ∀ x (t : ℝ), x + t • unitVec i ∈ S ↔ x ∈ S)
    (hSj : ∀ x (t : ℝ), x + t • unitVec j ∈ S ↔ x ∈ S)
    (hA : Continuous A) (hAi : ∀ x, ∃ c : Set ℝ, c.Countable ∧ ∀ t ∉ c,
      HasDerivAt (fun t : ℝ => A (x + t • unitVec i)) (Ai (x + t • unitVec i)) t)
    (hAj : ∀ x, ∃ c : Set ℝ, c.Countable ∧ ∀ t ∉ c,
      HasDerivAt (fun t : ℝ => A (x + t • unitVec j)) (Aj (x + t • unitVec j)) t)
    (hφ : ContDiff ℝ ∞ φ) (hM : ∀ x ∈ S, M < ‖x‖ → φ =ᶠ[𝓝 x] 0)
    (h1 : IntegrableOn (fun x => Ai x * grad φ x j) S volume)
    (h2 : IntegrableOn (fun x => Aj x * grad φ x i) S volume) :
    ∫ x in S, (Ai x * grad φ x j - Aj x * grad φ x i) = 0 := by
  have hE : IntegrableOn (fun x => A x * hess φ i j x) S volume := by
    have hcont : Continuous fun x => A x * hess φ i j x := hA.mul (hess_continuous hφ i j)
    have h3 : IntegrableOn (fun x => A x * hess φ i j x) (S ∩ Metric.closedBall 0 M) volume :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 M)).mono_set
        Set.inter_subset_right
    refine h3.of_forall_sdiff_eq_zero hS fun x hx => ?_
    have h4 : M < ‖x‖ := by
      by_contra h
      exact hx.2 ⟨hx.1, mem_closedBall_zero_iff.2 (not_lt.1 h)⟩
    rw [(vanish_near (hM x hx.1 h4) i j).2, mul_zero]
  have p1 := parts_line j hS hSi hA hAi hφ hM
  have p2 := parts_line i hS hSj hA hAj hφ hM
  simp only [hess_symm hφ j i] at p2
  rw [integral_add h1 hE] at p1
  rw [integral_add h2 hE] at p2
  rw [integral_sub h1 h2]
  linarith

end Wake
end

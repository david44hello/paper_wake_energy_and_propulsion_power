-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.CrossField

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-- Radius of a stream tube: `R` on `[0, L]`, widening at unit rate outside. -/
def tubeRadius (R L s : ℝ) : ℝ := R + max 0 (max (-s) (s - L))

/-- Slope of the radius. -/
def tubeSlope (L s : ℝ) : ℝ := if s < 0 then -1 else if L < s then 1 else 0

/-- The flow in the tube with unit speed on `[0, L]`. -/
def tubeField (R L : ℝ) (x : X) : X :=
  if rsq x < tubeRadius R L (x 0) ^ 2 then
    (R / tubeRadius R L (x 0)) ^ 2 • !₂[1, tubeSlope L (x 0) / tubeRadius R L (x 0) * x 1,
      tubeSlope L (x 0) / tubeRadius R L (x 0) * x 2]
  else 0

theorem tubeRadius_continuous (R L : ℝ) : Continuous (tubeRadius R L) := by
  unfold tubeRadius; fun_prop

theorem tubeRadius_ge (R L s : ℝ) : R ≤ tubeRadius R L s := by
  unfold tubeRadius; linarith [le_max_left (0 : ℝ) (max (-s) (s - L))]

theorem tubeRadius_left (R : ℝ) {L s : ℝ} (hL : 0 ≤ L) (hs : s < 0) : tubeRadius R L s = R - s := by
  unfold tubeRadius
  rw [max_eq_left (by linarith : s - L ≤ -s), max_eq_right (by linarith)]; ring

theorem tubeRadius_right (R : ℝ) {L s : ℝ} (hL : 0 ≤ L) (hs : L < s) :
    tubeRadius R L s = R + (s - L) := by
  unfold tubeRadius
  rw [max_eq_right (by linarith : -s ≤ s - L), max_eq_right (by linarith)]

theorem tubeRadius_mid (R : ℝ) {L s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ L) : tubeRadius R L s = R := by
  unfold tubeRadius
  rw [max_eq_left (max_le (by linarith) (by linarith)), add_zero]

theorem tubeSlope_measurable (L : ℝ) : Measurable (tubeSlope L) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

theorem tubeField_measurable (R L : ℝ) : Measurable (tubeField R L) := by
  have h1 := coord_measurable 1
  have h2 := coord_measurable 2
  have ha : Measurable fun x : X => tubeRadius R L (x 0) :=
    (tubeRadius_continuous R L).measurable.comp (coord_measurable 0)
  have hs : Measurable fun x : X => tubeSlope L (x 0) :=
    (tubeSlope_measurable L).comp (coord_measurable 0)
  refine Measurable.ite (measurableSet_lt rsq_measurable (ha.pow_const 2)) ?_ measurable_const
  exact ((measurable_const.div ha).pow_const 2).smul
    (vec_measurable measurable_const ((hs.div ha).mul h1) ((hs.div ha).mul h2))

/-! ### Energy -/

/-- The energy of the tube in one cross-section. -/
def tubeProfile (R L s : ℝ) : ℝ :=
  π * R ^ 4 / tubeRadius R L s ^ 2 * (1 + tubeSlope L s ^ 2 / 2)

theorem tubeField_sq (R L : ℝ) (p : ℝ × ℝ × ℝ) : ‖tubeField R L (pt p)‖ ^ 2 =
    if p.2.1 ^ 2 + p.2.2 ^ 2 < tubeRadius R L p.1 ^ 2 then
      (R / tubeRadius R L p.1) ^ 4 + (R / tubeRadius R L p.1) ^ 4 *
        (tubeSlope L p.1 / tubeRadius R L p.1) ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2) else 0 := by
  unfold tubeField
  have hr : rsq (pt p) = p.2.1 ^ 2 + p.2.2 ^ 2 := rfl
  rw [hr, pt_zero]
  split_ifs
  · rw [norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp
    ring
  · simp

theorem tube_section {R : ℝ} (hR : 0 < R) (L s : ℝ) :
    Integrable (fun y : ℝ × ℝ => ‖tubeField R L (pt (s, y))‖ ^ 2) volume ∧
      ∫ y : ℝ × ℝ, ‖tubeField R L (pt (s, y))‖ ^ 2 = tubeProfile R L s := by
  have ha : 0 < tubeRadius R L s := hR.trans_le (tubeRadius_ge R L s)
  obtain ⟨h1, h2⟩ := disk_moment ha ((R / tubeRadius R L s) ^ 4)
    ((R / tubeRadius R L s) ^ 4 * (tubeSlope L s / tubeRadius R L s) ^ 2)
  simp only [tubeField_sq]
  refine ⟨h1, h2.trans ?_⟩
  unfold tubeProfile
  field_simp

theorem tail_integral {R : ℝ} (hR : 0 < R) (L c : ℝ) :
    IntegrableOn (fun s : ℝ => c * ((R + (s - L)) ^ 2)⁻¹) (Set.Ioi L) volume ∧
      ∫ s in Set.Ioi L, c * ((R + (s - L)) ^ 2)⁻¹ = c / R := by
  have hder : ∀ s ∈ Set.Ici L, HasDerivAt (fun s : ℝ => -(R + (s - L))⁻¹)
      (((R + (s - L)) ^ 2)⁻¹) s := by
    intro s hs
    have h0 : R + (s - L) ≠ 0 := by have : L ≤ s := hs; exact (by linarith : 0 < R + (s - L)).ne'
    have h1 : HasDerivAt (fun s : ℝ => R + (s - L)) 1 s := by
      simpa using ((hasDerivAt_id s).sub_const L).const_add R
    refine (h1.fun_inv h0).fun_neg.congr_deriv ?_
    field_simp
  have hpos : ∀ s ∈ Set.Ioi L, 0 ≤ ((R + (s - L)) ^ 2)⁻¹ := fun s _ => by positivity
  have hlim : Tendsto (fun s : ℝ => -(R + (s - L))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => R + (s - L)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
    simpa using h1.inv_tendsto_atTop.neg
  refine ⟨(integrableOn_Ioi_deriv_of_nonneg' hder hpos hlim).const_mul c, ?_⟩
  rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos hlim]
  simp [div_eq_mul_inv]

theorem tubeProfile_integral {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) :
    Integrable (tubeProfile R L) volume ∧
      ∫ s, tubeProfile R L s = π * R ^ 2 * L + 3 * π * R ^ 3 := by
  set c := 3 / 2 * π * R ^ 4 with hc
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hnemb := (MeasurableEquiv.neg ℝ).measurableEmbedding
  -- the right tail
  obtain ⟨r1, r2⟩ := tail_integral hR L c
  have hright : Set.EqOn (tubeProfile R L) (fun s => c * ((R + (s - L)) ^ 2)⁻¹) (Set.Ioi L) := by
    intro s hs
    have hs' : L < s := hs
    have h1 : tubeSlope L s = 1 := by
      rw [tubeSlope, ite_eq_right (not_lt.2 (hL.trans hs'.le)), ite_eq_left hs']
    simp only [tubeProfile, tubeRadius_right R hL hs', h1, hc, div_eq_mul_inv]; ring
  have r1' : IntegrableOn (tubeProfile R L) (Set.Ioi L) volume :=
    (integrableOn_congr_fun hright measurableSet_Ioi).2 r1
  have r2' : ∫ s in Set.Ioi L, tubeProfile R L s = c / R :=
    (setIntegral_congr_fun measurableSet_Ioi hright).trans r2
  -- the left tail
  obtain ⟨l1, l2⟩ := tail_integral hR 0 c
  have hleft : Set.EqOn (fun s => tubeProfile R L (-s)) (fun s => c * ((R + (s - 0)) ^ 2)⁻¹)
      (Set.Ioi 0) := by
    intro s hs
    have hs' : 0 < s := hs
    have h1 : tubeSlope L (-s) = -1 := by rw [tubeSlope, ite_eq_left (by linarith)]
    simp only [tubeProfile, tubeRadius_left R hL (by linarith : -s < 0), h1, hc, div_eq_mul_inv]
    ring
  have hpre : (fun s : ℝ => -s) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext s; simp
  have l1' : IntegrableOn (tubeProfile R L) (Set.Iio 0) volume := by
    rw [← hneg.integrableOn_comp_preimage hnemb]
    change IntegrableOn (fun s => tubeProfile R L (-s)) ((fun s : ℝ => -s) ⁻¹' Set.Iio 0) volume
    rw [hpre]
    exact (integrableOn_congr_fun hleft measurableSet_Ioi).2 l1
  have l2' : ∫ s in Set.Iio 0, tubeProfile R L s = c / R := by
    have h1 := hneg.setIntegral_preimage_emb hnemb (tubeProfile R L) (Set.Iio 0)
    change ∫ s in (fun s : ℝ => -s) ⁻¹' Set.Iio 0, tubeProfile R L (-s) = _ at h1
    rw [← h1, hpre]
    exact (setIntegral_congr_fun measurableSet_Ioi hleft).trans l2
  -- the middle
  have hmid : Set.EqOn (tubeProfile R L) (fun _ => π * R ^ 2) (Set.Icc 0 L) := by
    intro s hs
    have h1 : tubeSlope L s = 0 := by
      rw [tubeSlope, ite_eq_right (not_lt.2 hs.1), ite_eq_right (not_lt.2 hs.2)]
    simp only [tubeProfile, tubeRadius_mid R hs.1 hs.2, h1]
    field_simp; norm_num
  have m1 : IntegrableOn (tubeProfile R L) (Set.Icc 0 L) volume :=
    (integrableOn_congr_fun hmid measurableSet_Icc).2 (integrableOn_const (by simp))
  have m2 : ∫ s in Set.Icc 0 L, tubeProfile R L s = π * R ^ 2 * L := by
    rw [setIntegral_congr_fun measurableSet_Icc hmid, setIntegral_const,
      Real.volume_real_Icc_of_le hL,
      smul_eq_mul]; ring
  have hu1 : Set.Icc 0 L ∪ Set.Ioi L = Set.Ici (0 : ℝ) := Set.Icc_union_Ioi_eq_Ici hL
  have hd1 : Disjoint (Set.Icc 0 L) (Set.Ioi L) :=
    Set.disjoint_left.2 fun s h1 h2 => not_lt.2 h1.2 h2
  have hu2 : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iio_union_Ici
  have hd2 : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) :=
    Set.disjoint_left.2 fun s h1 h2 => not_lt.2 h2 h1
  have p1 : IntegrableOn (tubeProfile R L) (Set.Ici 0) volume := by
    rw [← hu1]; exact m1.union r1'
  have p2 : ∫ s in Set.Ici (0 : ℝ), tubeProfile R L s = π * R ^ 2 * L + c / R := by
    rw [← hu1, setIntegral_union hd1 measurableSet_Ioi m1 r1', m2, r2']
  constructor
  · rw [← integrableOn_univ, ← hu2]; exact l1'.union p1
  · rw [← setIntegral_univ, ← hu2, setIntegral_union hd2 measurableSet_Ici l1' p1, l2', p2, hc]
    field_simp; ring

theorem tubeField_energy {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) :
    Integrable (fun x => ‖tubeField R L x‖ ^ 2) volume ∧
    ∫ x, ‖tubeField R L x‖ ^ 2 = π * R ^ 2 * L + 3 * π * R ^ 3 := by
  obtain ⟨h1, h2⟩ := tubeProfile_integral hR hL
  have hm : Measurable fun p : ℝ × ℝ × ℝ => ‖tubeField R L (pt p)‖ ^ 2 :=
    ((tubeField_measurable R L).comp pt_continuous.measurable).norm.pow_const 2
  have hnorm (s : ℝ) : ∫ y : ℝ × ℝ, ‖‖tubeField R L (pt (s, y))‖ ^ 2‖ = tubeProfile R L s := by
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    exact (tube_section hR L s).2
  have hi : Integrable (fun p : ℝ × ℝ × ℝ => ‖tubeField R L (pt p)‖ ^ 2) volume := by
    rw [Measure.volume_eq_prod, integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => (tube_section hR L s).1, ?_⟩
    simp only [hnorm]; exact h1
  have hix : Integrable (fun x => ‖tubeField R L x‖ ^ 2) (volume : Measure X) :=
    (pt_mp.integrable_comp_emb pt_emb).1 hi
  refine ⟨hix, ?_⟩
  rw [integral_cross hix]
  simp only [fun s => (tube_section hR L s).2]
  exact h2

/-! ### The tube is solenoidal -/

/-- The potential of the tube. -/
def tubePotential (R L : ℝ) (k : Fin 3) (x : X) : ℝ :=
  x k * (R ^ 2 / (2 * max (tubeRadius R L (x 0) ^ 2) (rsq x)))

theorem tubePotential_continuous {R : ℝ} (hR : 0 < R) (L : ℝ) (k : Fin 3) :
    Continuous (tubePotential R L k) := by
  have ha : Continuous fun x : X => tubeRadius R L (x 0) :=
    (tubeRadius_continuous R L).comp (coord_continuous 0)
  refine (coord_continuous k).mul (continuous_const.div
    (continuous_const.mul ((ha.pow 2).max rsq_continuous)) fun x => ?_)
  have h1 : 0 < tubeRadius R L (x 0) := hR.trans_le (tubeRadius_ge R L _)
  have h2 : 0 < max (tubeRadius R L (x 0) ^ 2) (rsq x) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  positivity

/-- The derivative of the potential across the axis. -/
def tubeCross (R L : ℝ) (k : Fin 3) (x : X) : ℝ :=
  if rsq x < tubeRadius R L (x 0) ^ 2 then R ^ 2 / (2 * tubeRadius R L (x 0) ^ 2)
  else R ^ 2 / (2 * rsq x) - R ^ 2 * x k ^ 2 / rsq x ^ 2

theorem tubeCross_measurable (R L : ℝ) (k : Fin 3) : Measurable (tubeCross R L k) := by
  have ha : Measurable fun x : X => tubeRadius R L (x 0) :=
    (tubeRadius_continuous R L).measurable.comp (coord_measurable 0)
  have hr := rsq_measurable
  have hk := coord_measurable k
  refine Measurable.ite (measurableSet_lt hr (ha.pow_const 2)) ?_ ?_
  · exact measurable_const.div (measurable_const.mul (ha.pow_const 2))
  · exact (measurable_const.div (measurable_const.mul hr)).sub
      ((measurable_const.mul (hk.pow_const 2)).div (hr.pow_const 2))

theorem tubeCross_bound {R : ℝ} (hR : 0 < R) (L : ℝ) {k : Fin 3} (hk : k ≠ 0) (x : X) :
    ‖tubeCross R L k x‖ ≤ 1 := by
  have ha := tubeRadius_ge R L (x 0)
  have ha0 : 0 < tubeRadius R L (x 0) := hR.trans_le ha
  have hsq : R ^ 2 ≤ tubeRadius R L (x 0) ^ 2 := pow_le_pow_left₀ hR.le ha 2
  rw [Real.norm_eq_abs, tubeCross]
  split_ifs with h
  · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith [sq_nonneg R]
  · have hr : R ^ 2 ≤ rsq x := hsq.trans (not_lt.1 h)
    have hr0 : 0 < rsq x := lt_of_lt_of_le (by positivity) hr
    have hkr : x k ^ 2 ≤ rsq x := by
      unfold rsq
      fin_cases k
      · exact absurd rfl hk
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    have h1 : R ^ 2 / (2 * rsq x) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : R ^ 2 * x k ^ 2 / rsq x ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), sq (rsq x)]
      exact mul_le_mul hr hkr (sq_nonneg _) hr0.le
    have h3 : 0 ≤ R ^ 2 / (2 * rsq x) := by positivity
    have h4 : 0 ≤ R ^ 2 * x k ^ 2 / rsq x ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith

theorem tubePotential_cross {R : ℝ} (hR : 0 < R) (L : ℝ) {k : Fin 3} (hk : k ≠ 0) (x : X) (t : ℝ)
    (h : rsq (x + t • (unitVec k : X)) ≠ tubeRadius R L (x 0) ^ 2) :
    HasDerivAt (fun t : ℝ => tubePotential R L k (x + t • (unitVec k : X)))
      (tubeCross R L k (x + t • (unitVec k : X))) t := by
  have h0 (t : ℝ) : (x + t • (unitVec k : X)) 0 = x 0 := by
    change x 0 + t * (unitVec k : X) 0 = x 0
    rw [CurlTests.unit_coord, ite_eq_right hk.symm]; ring
  have hkk : (unitVec k : X) k = 1 := by rw [CurlTests.unit_coord, ite_eq_left rfl]
  set a := tubeRadius R L (x 0) with ha
  have ha0 : 0 < a := hR.trans_le (tubeRadius_ge R L _)
  have h1 := coord_line k k x t
  rw [hkk] at h1
  have hr := rsq_line k x t
  have hr' : HasDerivAt (fun t : ℝ => rsq (x + t • (unitVec k : X)))
      (2 * (x + t • (unitVec k : X)) k) t := by
    refine hr.congr_deriv ?_
    fin_cases k
    · exact absurd rfl hk
    · simp [CurlTests.unit_coord]
    · simp [CurlTests.unit_coord]
  have hc : ContinuousAt (fun t : ℝ => rsq (x + t • (unitVec k : X))) t := hr.continuousAt
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hev : (fun t : ℝ => tubePotential R L k (x + t • (unitVec k : X))) =ᶠ[𝓝 t]
        fun t => (x + t • (unitVec k : X)) k * (R ^ 2 / (2 * a ^ 2)) := by
      filter_upwards [hc.eventually (gt_mem_nhds hlt)] with s hs
      rw [tubePotential, h0, max_eq_left hs.le]
    refine ((h1.mul_const _).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [tubeCross, h0, ite_eq_left hlt, one_mul]
  · have hr0 : rsq (x + t • (unitVec k : X)) ≠ 0 :=
      (lt_trans (by positivity : (0 : ℝ) < a ^ 2) hgt).ne'
    have hev : (fun t : ℝ => tubePotential R L k (x + t • (unitVec k : X))) =ᶠ[𝓝 t]
        fun t => (x + t • (unitVec k : X)) k * (R ^ 2 / (2 * rsq (x + t • (unitVec k : X)))) := by
      filter_upwards [hc.eventually (lt_mem_nhds hgt)] with s hs
      rw [tubePotential, h0, max_eq_right hs.le]
    have hd := h1.fun_mul ((hasDerivAt_const t (R ^ 2)).fun_div (hr'.const_mul 2)
      (mul_ne_zero two_ne_zero hr0))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [tubeCross, h0, ite_eq_right (not_lt.2 hgt.le)]
    generalize rsq (x + t • (unitVec k : X)) = r at hr0 ⊢
    generalize (x + t • (unitVec k : X)) k = y
    field_simp
    ring

theorem tubeField_coord (R L : ℝ) {k : Fin 3} (hk : k ≠ 0) (x : X) : tubeField R L x k =
    if rsq x < tubeRadius R L (x 0) ^ 2 then
      (R / tubeRadius R L (x 0)) ^ 2 * (tubeSlope L (x 0) / tubeRadius R L (x 0) * x k) else 0 := by
  unfold tubeField
  split_ifs
  · fin_cases k
    · exact absurd rfl hk
    · rfl
    · rfl
  · rfl

/-- On a line along the axis the potential is differentiable except at finitely many points. -/
theorem tubePotential_axial {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) {k : Fin 3} (hk : k ≠ 0) (x : X) :
    ∃ c : Set ℝ, c.Countable ∧ ∀ t ∉ c,
      HasDerivAt (fun t : ℝ => tubePotential R L k (x + t • (unitVec 0 : X)))
        (-tubeField R L (x + t • (unitVec 0 : X)) k) t := by
  set d := √(rsq x) with hd
  refine ⟨{-x 0, L - x 0, R - d - x 0, L + d - R - x 0}, (Set.toFinite _).countable,
    fun t ht => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  obtain ⟨t1, t2, t3, t4⟩ := ht
  have hr0 : 0 ≤ rsq x := by unfold rsq; positivity
  have hdsq : d ^ 2 = rsq x := Real.sq_sqrt hr0
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have c0 (t : ℝ) : (x + t • (unitVec 0 : X)) 0 = x 0 + t := by simp [unitVec]
  have ck (t : ℝ) : (x + t • (unitVec 0 : X)) k = x k := by
    change x k + t * (unitVec 0 : X) k = x k
    rw [CurlTests.unit_coord, ite_eq_right hk]; ring
  have cr (t : ℝ) : rsq (x + t • (unitVec 0 : X)) = rsq x := by simp [rsq, unitVec]
  have hF (t : ℝ) : tubePotential R L k (x + t • (unitVec 0 : X)) =
      x k * (R ^ 2 / (2 * max (tubeRadius R L (x 0 + t) ^ 2) (rsq x))) := by
    rw [tubePotential, ck, c0, cr]
  simp only [hF]
  rw [tubeField_coord R L hk, ck, c0, cr]
  have hsum : HasDerivAt (fun t : ℝ => x 0 + t) 1 t := by
    simpa using (hasDerivAt_id t).const_add (x 0)
  -- the general statement for a radius that is affine near the point
  have key {σ : ℝ} (hσ : tubeSlope L (x 0 + t) = σ)
      (ha : HasDerivAt (fun t : ℝ => tubeRadius R L (x 0 + t)) σ t)
      (hne : tubeRadius R L (x 0 + t) ^ 2 ≠ rsq x) :
      HasDerivAt (fun t : ℝ => x k * (R ^ 2 / (2 * max (tubeRadius R L (x 0 + t) ^ 2) (rsq x))))
        (-(if rsq x < tubeRadius R L (x 0 + t) ^ 2 then (R / tubeRadius R L (x 0 + t)) ^ 2 *
          (tubeSlope L (x 0 + t) / tubeRadius R L (x 0 + t) * x k) else 0)) t := by
    have ha0 : tubeRadius R L (x 0 + t) ≠ 0 := (hR.trans_le (tubeRadius_ge R L _)).ne'
    have ha2 := ha.fun_pow 2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : (fun t : ℝ => x k * (R ^ 2 / (2 * max (tubeRadius R L (x 0 + t) ^ 2) (rsq x))))
          =ᶠ[𝓝 t] fun _ => x k * (R ^ 2 / (2 * rsq x)) := by
        filter_upwards [ha2.continuousAt.eventually (gt_mem_nhds hlt)] with s hs
        rw [max_eq_right hs.le]
      rw [ite_eq_right (not_lt.2 hlt.le), neg_zero]
      exact (hasDerivAt_const t _).congr_of_eventuallyEq hev
    · have hev : (fun t : ℝ => x k * (R ^ 2 / (2 * max (tubeRadius R L (x 0 + t) ^ 2) (rsq x))))
          =ᶠ[𝓝 t] fun t => x k * (R ^ 2 / (2 * tubeRadius R L (x 0 + t) ^ 2)) := by
        filter_upwards [ha2.continuousAt.eventually (lt_mem_nhds hgt)] with s hs
        rw [max_eq_left hs.le]
      have hdd := ((hasDerivAt_const t (R ^ 2)).fun_div (ha2.const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha0))).const_mul (x k)
      refine (hdd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [ite_eq_left hgt, hσ]
      generalize tubeRadius R L (x 0 + t) = a at ha0 ⊢
      norm_num
      field_simp
  rcases lt_trichotomy (x 0 + t) 0 with hs | hs | hs
  · have hev : (fun t : ℝ => tubeRadius R L (x 0 + t)) =ᶠ[𝓝 t] fun t => R - (x 0 + t) := by
      filter_upwards [hsum.continuousAt.eventually (gt_mem_nhds hs)] with s hs'
      exact tubeRadius_left R hL hs'
    refine key (σ := -1) (by rw [tubeSlope, ite_eq_left hs])
      (((hsum.const_sub R)).congr_of_eventuallyEq hev) fun hh => ?_
    rw [tubeRadius_left R hL hs, ← hdsq] at hh
    have := (sq_eq_sq₀ (by linarith) hd0).1 hh
    exact t3 (by linarith)
  · exact absurd (by linarith) t1
  rcases lt_trichotomy (x 0 + t) L with hs2 | hs2 | hs2
  · -- the straight part, where the potential does not depend on the axial coordinate
    have hev : (fun t : ℝ => x k * (R ^ 2 / (2 * max (tubeRadius R L (x 0 + t) ^ 2) (rsq x))))
        =ᶠ[𝓝 t] fun _ => x k * (R ^ 2 / (2 * max (R ^ 2) (rsq x))) := by
      filter_upwards [hsum.continuousAt.eventually (gt_mem_nhds hs2),
        hsum.continuousAt.eventually (lt_mem_nhds hs)] with s h1 h2
      rw [tubeRadius_mid R h2.le h1.le]
    have hsl : tubeSlope L (x 0 + t) = 0 := by
      rw [tubeSlope, ite_eq_right (not_lt.2 hs.le), ite_eq_right (not_lt.2 hs2.le)]
    rw [hsl, zero_div, zero_mul, mul_zero, ite_self, neg_zero]
    exact (hasDerivAt_const t _).congr_of_eventuallyEq hev
  · exact absurd (by linarith) t2
  · have hev : (fun t : ℝ => tubeRadius R L (x 0 + t)) =ᶠ[𝓝 t] fun t => R + ((x 0 + t) - L) := by
      filter_upwards [hsum.continuousAt.eventually (lt_mem_nhds hs2)] with s hs'
      exact tubeRadius_right R hL hs'
    refine key (σ := 1) (by rw [tubeSlope, ite_eq_right (not_lt.2 hs.le), ite_eq_left hs2])
      (((hsum.sub_const L).const_add R).congr_of_eventuallyEq hev) fun hh => ?_
    rw [tubeRadius_right R hL hs2, ← hdsq] at hh
    have := (sq_eq_sq₀ (by linarith) hd0).1 hh
    exact t4 (by linarith)

theorem tubeCross_sum {R : ℝ} (hR : 0 < R) (L : ℝ) (x : X) :
    tubeCross R L 1 x + tubeCross R L 2 x = tubeField R L x 0 := by
  have ha0 : 0 < tubeRadius R L (x 0) := hR.trans_le (tubeRadius_ge R L _)
  unfold tubeCross tubeField
  split_ifs with h
  · simp; field_simp; norm_num
  · have hr0 : rsq x ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < tubeRadius R L (x 0) ^ 2)
      (not_lt.1 h)).ne'
    have hr : x 2 ^ 2 = rsq x - x 1 ^ 2 := by unfold rsq; ring
    rw [hr]
    change _ = (0 : ℝ)
    field_simp
    ring

theorem tubeField_test {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, ⟪tubeField R L x, grad φ x⟫_ℝ = 0 := by
  obtain ⟨M, hM⟩ := hc.isBounded.subset_closedBall (0 : X)
  have hfar : ∀ x ∈ (Set.univ : Set X), M < ‖x‖ → φ =ᶠ[𝓝 x] 0 := fun x _ hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => not_lt.2 (mem_closedBall_zero_iff.1 (hM h)) hx
  have hTm : MemLp (tubeField R L) 2 (volume : Measure X) :=
    (memLp_two_iff_integrable_sq_norm (tubeField_measurable R L).aestronglyMeasurable).2
      (tubeField_energy hR hL).1
  have hgm := grad_memLp hφ hc
  have hgi (j : Fin 3) : Integrable (fun x => grad φ x j) (volume : Measure X) :=
    ((EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp
      (grad_continuous' hφ)).integrable_of_hasCompactSupport
      ((grad_compact hc).comp_left (g := fun v : X => v j) (by simp))
  have h2 (k : Fin 3) (hk : k ≠ 0) : Integrable (fun x => tubeCross R L k x * grad φ x 0)
      (volume : Measure X) :=
    (hgi 0).bdd_mul (tubeCross_measurable R L k).aestronglyMeasurable
      (Eventually.of_forall fun x => tubeCross_bound hR L hk x)
  have h3 (k : Fin 3) : Integrable (fun x => tubeField R L x k * grad φ x k)
      (volume : Measure X) :=
    ((EuclideanSpace.proj k : X →L[ℝ] ℝ).comp_memLp' hTm).integrable_mul
      ((EuclideanSpace.proj k : X →L[ℝ] ℝ).comp_memLp' hgm)
  have hcirc (k : Fin 3) (hk : k ≠ 0) (x : X) :
      {t : ℝ | rsq (x + t • (unitVec k : X)) = tubeRadius R L (x 0) ^ 2}.Countable := by
    fin_cases k
    · exact absurd rfl hk
    · refine (circle_countable (tubeRadius R L (x 0)) (x 2) (x 1)).mono fun t ht => ?_
      have h4 : rsq (x + t • (unitVec 1 : X)) = (x 1 + t) ^ 2 + x 2 ^ 2 := by simp [rsq, unitVec]
      have h5 : rsq (x + t • (unitVec 1 : X)) = tubeRadius R L (x 0) ^ 2 := ht
      rw [h4] at h5
      change x 2 ^ 2 + (x 1 + t) ^ 2 = _
      linarith
    · refine (circle_countable (tubeRadius R L (x 0)) (x 1) (x 2)).mono fun t ht => ?_
      have h4 : rsq (x + t • (unitVec 2 : X)) = x 1 ^ 2 + (x 2 + t) ^ 2 := by simp [rsq, unitVec]
      have h5 : rsq (x + t • (unitVec 2 : X)) = tubeRadius R L (x 0) ^ 2 := ht
      rw [h4] at h5
      exact h5
  have hsw (k : Fin 3) (hk : k ≠ 0) :
      ∫ x, (tubeCross R L k x * grad φ x 0 + tubeField R L x k * grad φ x k) = 0 := by
    have h := swap_derivatives (S := Set.univ) (A := tubePotential R L k)
      (Ai := tubeCross R L k) (Aj := fun x => -tubeField R L x k) (i := k) (j := 0)
      MeasurableSet.univ (by simp) (by simp) (tubePotential_continuous hR L k)
      (fun x => ⟨_, hcirc k hk x, fun t ht => tubePotential_cross hR L hk x t ht⟩)
      (fun x => tubePotential_axial hR hL hk x) hφ hfar (h2 k hk).integrableOn
      (((h3 k).neg.congr (Eventually.of_forall fun x => by simp)).integrableOn)
    rw [setIntegral_univ] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have h4 := integral_add ((h2 1 (by decide)).add (h3 1)) ((h2 2 (by decide)).add (h3 2))
  simp only [Pi.add_apply] at h4
  rw [hsw 1 (by decide), hsw 2 (by decide), add_zero] at h4
  rw [← h4]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [PiLp.inner_apply, Fin.sum_univ_three, ← tubeCross_sum hR L x]
  simp
  ring

end Wake
end

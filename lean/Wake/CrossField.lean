-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Plane

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-- The field of a cylinder of radius `R` that moves sideways and turns about its axis. It is
the rigid motion inside and a plane dipole outside. -/
def crossField (R : ℝ) (q : Fin 4 → ℝ) (x : X) : X :=
  if rsq x < R ^ 2 then
    !₂[0, q 1 - q 3 * x 2, q 2 + q 3 * x 1]
  else
    (R ^ 2 / rsq x ^ 2) • !₂[0, 2 * (q 1 * x 1 + q 2 * x 2) * x 1 - q 1 * rsq x,
      2 * (q 1 * x 1 + q 2 * x 2) * x 2 - q 2 * rsq x]

theorem vec_measurable {f g h : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) : Measurable fun x => (!₂[f x, g x, h x] : X) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

theorem rsq_measurable : Measurable rsq :=
  ((coord_measurable 1).pow_const 2).add ((coord_measurable 2).pow_const 2)

theorem crossField_measurable (R : ℝ) (q : Fin 4 → ℝ) : Measurable (crossField R q) := by
  have h1 := coord_measurable 1
  have h2 := coord_measurable 2
  have hr := rsq_measurable
  refine Measurable.ite (measurableSet_lt hr measurable_const) ?_ ?_
  · exact vec_measurable measurable_const (by fun_prop) (by fun_prop)
  · exact (measurable_const.div (hr.pow_const 2)).smul
      (vec_measurable measurable_const (by fun_prop) (by fun_prop))

/-- The square of the cross-sectional field, sorted by its angular dependence. -/
theorem crossField_sq {R : ℝ} (hR : 0 < R) (q : Fin 4 → ℝ) (x : X) :
    ‖crossField R q x‖ ^ 2 =
      ((if x 1 ^ 2 + x 2 ^ 2 < R ^ 2 then
          (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * (x 1 ^ 2 + x 2 ^ 2) else 0) +
        (if x 1 ^ 2 + x 2 ^ 2 < R ^ 2 then 2 * q 3 * (q 2 * x 1 - q 1 * x 2) else 0)) +
      R ^ 4 * (q 1 ^ 2 + q 2 ^ 2) *
        (if x 1 ^ 2 + x 2 ^ 2 < R ^ 2 then 0 else ((x 1 ^ 2 + x 2 ^ 2) ^ 2)⁻¹) := by
  unfold crossField
  by_cases h : rsq x < R ^ 2
  · have h' : x 1 ^ 2 + x 2 ^ 2 < R ^ 2 := h
    rw [ite_eq_left h, ite_eq_left h', ite_eq_left h', ite_eq_left h', EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp; ring
  · have h' : ¬ x 1 ^ 2 + x 2 ^ 2 < R ^ 2 := h
    have hpos : 0 < x 1 ^ 2 + x 2 ^ 2 := lt_of_lt_of_le (by positivity) (not_lt.1 h')
    rw [ite_eq_right h, ite_eq_right h', ite_eq_right h', ite_eq_right h', norm_smul, mul_pow,
      EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [rsq]
    simp
    field_simp
    ring

/-- The odd part has integral zero. -/
theorem odd_moment {R : ℝ} (hR : 0 < R) (c d : ℝ) :
    Integrable (fun y : ℝ × ℝ => if y.1 ^ 2 + y.2 ^ 2 < R ^ 2 then c * y.1 - d * y.2 else 0)
      volume ∧
    ∫ y : ℝ × ℝ, (if y.1 ^ 2 + y.2 ^ 2 < R ^ 2 then c * y.1 - d * y.2 else 0) = 0 := by
  constructor
  · refine ((disk_moment hR (|c| + |d|) (|c| + |d|)).1).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
        measurable_const).aestronglyMeasurable
    · by_cases h : y.1 ^ 2 + y.2 ^ 2 < R ^ 2
      · simp only [ite_eq_left h, Real.norm_eq_abs]
        have h1 : |y.1| ≤ 1 + (y.1 ^ 2 + y.2 ^ 2) := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y.1 - 1), sq_nonneg (y.1 + 1),
            sq_nonneg y.2, sq_nonneg y.1]
        have h2 : |y.2| ≤ 1 + (y.1 ^ 2 + y.2 ^ 2) := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y.2 - 1), sq_nonneg (y.2 + 1),
            sq_nonneg y.2, sq_nonneg y.1]
        calc |c * y.1 - d * y.2| ≤ |c * y.1| + |d * y.2| := abs_sub _ _
          _ = |c| * |y.1| + |d| * |y.2| := by rw [abs_mul, abs_mul]
          _ ≤ |c| * (1 + (y.1 ^ 2 + y.2 ^ 2)) + |d| * (1 + (y.1 ^ 2 + y.2 ^ 2)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          _ = _ := by ring
      · simp only [ite_eq_right h, norm_zero, le_refl]
  · set f : ℝ × ℝ → ℝ := fun y => if y.1 ^ 2 + y.2 ^ 2 < R ^ 2 then c * y.1 - d * y.2 else 0
      with hf
    have hmp : MeasurePreserving (Prod.map Neg.neg Neg.neg) (volume : Measure (ℝ × ℝ)) volume :=
      (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
    have h1 : ∫ y : ℝ × ℝ, f (-y) = ∫ y, f y :=
      hmp.integral_comp ((MeasurableEquiv.neg ℝ).prodCongr
        (MeasurableEquiv.neg ℝ)).measurableEmbedding f
    have h2 (y : ℝ × ℝ) : f (-y) = -f y := by
      simp only [hf, Prod.fst_neg, Prod.snd_neg, neg_sq]
      split_ifs
      · ring
      · simp
    simp only [h2, integral_neg] at h1
    linarith

/-- The energy of the cross-sectional field on a slab. -/
theorem crossField_energy {R : ℝ} (hR : 0 < R) (q : Fin 4 → ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun x => ‖crossField R q x‖ ^ 2) (slab a b) volume ∧
    ∫ x in slab a b, ‖crossField R q x‖ ^ 2 =
      (b - a) * (π * R ^ 2) * (2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2) := by
  obtain ⟨i1, e1⟩ := disk_moment hR (q 1 ^ 2 + q 2 ^ 2) (q 3 ^ 2)
  obtain ⟨i2, e2⟩ := odd_moment hR (2 * q 3 * q 2) (2 * q 3 * q 1)
  obtain ⟨i3, e3⟩ := exterior_moment hR
  have i3' := i3.const_mul (R ^ 4 * (q 1 ^ 2 + q 2 ^ 2))
  obtain ⟨j1, j2⟩ := slab_plane hab ((i1.add i2).add i3')
  have hpt : (fun x : X => ‖crossField R q x‖ ^ 2) = fun x : X =>
      (((fun y : ℝ × ℝ => if y.1 ^ 2 + y.2 ^ 2 < R ^ 2 then
          (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * (y.1 ^ 2 + y.2 ^ 2) else 0) +
        fun y : ℝ × ℝ => if y.1 ^ 2 + y.2 ^ 2 < R ^ 2 then
          2 * q 3 * q 2 * y.1 - 2 * q 3 * q 1 * y.2 else 0) +
        fun y : ℝ × ℝ => R ^ 4 * (q 1 ^ 2 + q 2 ^ 2) *
        (if y.1 ^ 2 + y.2 ^ 2 < R ^ 2 then 0 else ((y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹)) (x 1, x 2) := by
    funext x
    rw [crossField_sq hR]
    simp only [Pi.add_apply]
    congr 3
    ring
  rw [hpt]
  refine ⟨j1, j2.trans ?_⟩
  have e4 := integral_add (i1.add i2) i3'
  have e5 := integral_add i1 i2
  simp only [Pi.add_apply] at e4 e5 ⊢
  rw [e4, e5, e1, e2, integral_const_mul, e3]
  field_simp
  ring

/-- The stream function of the cross-sectional field. -/
def crossStream (R : ℝ) (q : Fin 4 → ℝ) (x : X) : ℝ :=
  (q 1 * x 2 - q 2 * x 1) * (R ^ 2 / max (rsq x) (R ^ 2)) - q 3 / 2 * min (rsq x) (R ^ 2)

theorem crossStream_continuous {R : ℝ} (hR : 0 < R) (q : Fin 4 → ℝ) :
    Continuous (crossStream R q) := by
  have h1 := coord_continuous 1
  have h2 := coord_continuous 2
  have hr := rsq_continuous
  have hm : ∀ x : X, max (rsq x) (R ^ 2) ≠ 0 := fun x =>
    (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'
  exact (((continuous_const.mul h2).sub (continuous_const.mul h1)).mul
    (continuous_const.div (hr.max continuous_const) hm)).sub
      (continuous_const.mul (hr.min continuous_const))

/-- On a line across the axis only two points lie on the circle. -/
theorem circle_countable (R c d : ℝ) : {t : ℝ | c ^ 2 + (d + t) ^ 2 = R ^ 2}.Countable := by
  refine Set.Countable.mono (s₂ := {√(R ^ 2 - c ^ 2) - d, -√(R ^ 2 - c ^ 2) - d}) ?_
    (Set.toFinite _).countable
  intro t ht
  have h1 : (d + t) ^ 2 = R ^ 2 - c ^ 2 := by
    have : c ^ 2 + (d + t) ^ 2 = R ^ 2 := ht
    linarith
  have h2 : 0 ≤ R ^ 2 - c ^ 2 := by rw [← h1]; positivity
  have h3 := Real.sq_sqrt h2
  rw [← h3] at h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · left; linarith
  · right; change t = _; linarith

theorem crossStream_inside {R : ℝ} {q : Fin 4 → ℝ} {x : X} (h : rsq x < R ^ 2) (hR : 0 < R) :
    crossStream R q =ᶠ[𝓝 x] fun y => (q 1 * y 2 - q 2 * y 1) - q 3 / 2 * rsq y := by
  filter_upwards [(isOpen_lt rsq_continuous continuous_const).mem_nhds h] with y hy
  have hy' : rsq y < R ^ 2 := hy
  rw [crossStream, max_eq_right hy'.le, min_eq_left hy'.le, div_self (by positivity), mul_one]

theorem crossStream_outside {R : ℝ} {q : Fin 4 → ℝ} {x : X} (h : R ^ 2 < rsq x) :
    crossStream R q =ᶠ[𝓝 x] fun y =>
      (q 1 * y 2 - q 2 * y 1) * (R ^ 2 / rsq y) - q 3 / 2 * R ^ 2 := by
  filter_upwards [(isOpen_lt continuous_const rsq_continuous).mem_nhds h] with y hy
  have hy' : R ^ 2 < rsq y := hy
  rw [crossStream, max_eq_left hy'.le, min_eq_right hy'.le]

theorem coord_line (i j : Fin 3) (x : X) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (x + t • (unitVec i : X)) j) ((unitVec i : X) j) t :=
  (EuclideanSpace.proj j : X →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt i x t)

theorem rsq_line (i : Fin 3) (x : X) (t : ℝ) :
    HasDerivAt (fun t : ℝ => rsq (x + t • (unitVec i : X)))
      (2 * (x + t • (unitVec i : X)) 1 * (unitVec i : X) 1 +
        2 * (x + t • (unitVec i : X)) 2 * (unitVec i : X) 2) t := by
  refine (((coord_line i 1 x t).fun_pow 2).fun_add ((coord_line i 2 x t).fun_pow 2)).congr_deriv ?_
  norm_num

theorem crossStream_deriv {R : ℝ} (hR : 0 < R) (q : Fin 4 → ℝ) (i : Fin 3) (x : X) (t : ℝ)
    (h : rsq (x + t • (unitVec i : X)) ≠ R ^ 2) :
    HasDerivAt (fun t : ℝ => crossStream R q (x + t • (unitVec i : X)))
      (crossField R q (x + t • (unitVec i : X)) 1 * (unitVec i : X) 2 -
        crossField R q (x + t • (unitVec i : X)) 2 * (unitVec i : X) 1) t := by
  have h1 := coord_line i 1 x t
  have h2 := coord_line i 2 x t
  have hr := rsq_line i x t
  have hline : Tendsto (fun t : ℝ => x + t • (unitVec i : X)) (𝓝 t)
      (𝓝 (x + t • (unitVec i : X))) := (line_hasDerivAt i x t).continuousAt
  have hlin := (h2.const_mul (q 1)).fun_sub (h1.const_mul (q 2))
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hd := hlin.sub (hr.const_mul (q 3 / 2))
    refine (hd.congr_of_eventuallyEq (hline.eventually (crossStream_inside hlt hR))).congr_deriv ?_
    rw [crossField, ite_eq_left hlt]
    simp
    ring
  · have hne : rsq (x + t • (unitVec i : X)) ≠ 0 :=
      (lt_trans (by positivity : (0 : ℝ) < R ^ 2) hgt).ne'
    have hd := (hlin.fun_mul ((hasDerivAt_const t (R ^ 2)).fun_div hr hne)).sub_const
      (q 3 / 2 * R ^ 2)
    refine (hd.congr_of_eventuallyEq (hline.eventually (crossStream_outside hgt))).congr_deriv ?_
    set y := x + t • (unitVec i : X) with hy
    have hr2 : rsq y = y 1 ^ 2 + y 2 ^ 2 := rfl
    have c1 : crossField R q y 1 =
        R ^ 2 / rsq y ^ 2 * (2 * (q 1 * y 1 + q 2 * y 2) * y 1 - q 1 * rsq y) := by
      rw [crossField, ite_eq_right (not_lt.2 hgt.le)]; rfl
    have c2 : crossField R q y 2 =
        R ^ 2 / rsq y ^ 2 * (2 * (q 1 * y 1 + q 2 * y 2) * y 2 - q 2 * rsq y) := by
      rw [crossField, ite_eq_right (not_lt.2 hgt.le)]; rfl
    rw [c1, c2]
    generalize (unitVec i : X) 1 = e₁
    generalize (unitVec i : X) 2 = e₂
    field_simp
    rw [hr2]
    ring

/-- The cross-sectional field carries no flux out of any slab. -/
theorem crossField_test {R : ℝ} (hR : 0 < R) (q : Fin 4 → ℝ) {a b : ℝ} {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {K : ℝ} (hK : ∀ x, K < rsq x → φ x = 0) :
    ∫ x in slab a b, ⟪crossField R q x, grad φ x⟫_ℝ = 0 := by
  rcases le_total b a with hba | hab
  · have : slab a b = ∅ := by
      ext x; simp only [slab, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro h; linarith
    rw [this]; simp
  -- the test function vanishes far out in the slab
  set M : ℝ := |a| + |b| + |K| + 1 with hM
  have hfar : ∀ x ∈ slab a b, M < ‖x‖ → φ =ᶠ[𝓝 x] 0 := by
    intro x hx hn
    have h0 : |x 0| ≤ |a| + |b| := by
      rw [abs_le]
      constructor
      · linarith [hx.1, neg_abs_le a, abs_nonneg b]
      · linarith [hx.2, le_abs_self b, abs_nonneg a]
    have h1 : K < rsq x := by
      by_contra hh
      have h2 : ‖x‖ ^ 2 ≤ M ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have h3 : x 0 ^ 2 ≤ (|a| + |b|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
        have h4 : rsq x ≤ |K| := (not_lt.1 hh).trans (le_abs_self K)
        unfold rsq at h4
        have h5 := abs_nonneg K
        have h6 : 0 ≤ |a| + |b| := by positivity
        rw [hM]; nlinarith
      exact absurd (le_of_sq_le_sq h2 (by positivity)) (not_le.2 hn)
    filter_upwards [(isOpen_lt continuous_const rsq_continuous).mem_nhds h1] with y hy
    exact hK y hy
  have hSi {i : Fin 3} (hi : i ≠ 0) (x : X) (t : ℝ) :
      x + t • (unitVec i : X) ∈ slab a b ↔ x ∈ slab a b := by
    have : (x + t • (unitVec i : X)) 0 = x 0 := by
      change x 0 + t * (unitVec i : X) 0 = x 0
      rw [CurlTests.unit_coord, ite_eq_right hi.symm]; ring
    simp only [slab, Set.mem_ofPred_eq, this]
  -- integrability
  have hCm : MemLp (crossField R q) 2 ((volume : Measure X).restrict (slab a b)) :=
    (memLp_two_iff_integrable_sq_norm (crossField_measurable R q).aestronglyMeasurable).2
      (crossField_energy hR q hab).1
  have hgm : MemLp (grad φ) 2 ((volume : Measure X).restrict (slab a b)) := by
    have hb : MemLp ((Metric.closedBall (0 : X) M).indicator (grad φ)) 2 (volume : Measure X) := by
      rw [memLp_indicator_iff_restrict Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
        memLp_two_iff_integrable_sq_norm (grad_continuous' hφ).aestronglyMeasurable]
      exact ((grad_continuous' hφ).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    refine (hb.restrict (slab a b)).ae_eq ?_
    filter_upwards [ae_restrict_mem (slab_measurable a b)] with x hx
    by_cases h : x ∈ Metric.closedBall (0 : X) M
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      have h1 := hfar x hx (by rwa [mem_closedBall_zero_iff, not_le] at h)
      ext j
      exact (vanish_near h1 0 j).1.symm
  have hprod (i j : Fin 3) : IntegrableOn (fun x => crossField R q x i * grad φ x j)
      (slab a b) volume :=
    ((EuclideanSpace.proj i : X →L[ℝ] ℝ).comp_memLp' hCm).integrable_mul
      ((EuclideanSpace.proj j : X →L[ℝ] ℝ).comp_memLp' hgm)
  have h := swap_derivatives (S := slab a b) (A := crossStream R q)
    (Ai := fun x => crossField R q x 1) (Aj := fun x => -crossField R q x 2) (i := 2) (j := 1)
    (slab_measurable a b) (hSi (by decide)) (hSi (by decide)) (crossStream_continuous hR q)
    (fun x => ⟨_, circle_countable R (x 1) (x 2), fun t ht => by
      have h1 := crossStream_deriv hR q 2 x t (fun hh => ht (by
        simpa [rsq, unitVec] using hh))
      simpa [CurlTests.unit_coord] using h1⟩)
    (fun x => ⟨_, circle_countable R (x 2) (x 1), fun t ht => by
      have h1 := crossStream_deriv hR q 1 x t (fun hh => ht (by
        have h2 : rsq (x + t • (unitVec 1 : X)) = (x 1 + t) ^ 2 + x 2 ^ 2 := by simp [rsq, unitVec]
        rw [h2] at hh
        change x 2 ^ 2 + (x 1 + t) ^ 2 = R ^ 2
        linarith))
      simpa [CurlTests.unit_coord] using h1⟩)
    hφ hfar (hprod 1 1) (by
      refine (hprod 2 2).neg.congr (Eventually.of_forall fun x => ?_)
      simp)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hz : crossField R q x 0 = 0 := by
    unfold crossField; split_ifs <;> simp
  simp only [PiLp.inner_apply, Fin.sum_univ_three, hz]
  simp
  ring

end Wake
end

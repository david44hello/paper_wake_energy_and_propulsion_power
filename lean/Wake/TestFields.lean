-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.PeriodicDense
public import Wake.Limit

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l : ℝ}

/-! ### Finite rows of translates -/

/-- The sum of the first `K` translates of a field. -/
def block (l : ℝ) (g : X → X) (K : ℕ) (x : X) : X :=
  ∑ j ∈ Finset.range K, g (shift (-(j * l)) x)

/-- The map `j ↦ -j` from the naturals to the integers. -/
def negCast : ℕ ↪ ℤ := ⟨fun j => -(j : ℤ), fun i j h => by simpa using h⟩

theorem sum_negCast {E : Type*} [AddCommMonoid E] (φ : X → E) (K : ℕ) (x : X) :
    ∑ j ∈ (Finset.range K).map negCast, φ (shift (j * l) x) =
      ∑ j ∈ Finset.range K, φ (shift (-(j * l)) x) := by
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  change φ (shift (((-(j : ℤ) : ℤ) : ℝ) * l) x) = _
  push_cast; rw [neg_mul]

/-- The translates of a field of compact support overlap a bounded number of times. -/
theorem translates_bound (hl : 0 < l) {E : Type*} [NormedAddCommGroup E] {φ : X → E}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Finset ℤ) (x : X), ∑ j ∈ s, ‖φ (shift (j * l) x)‖ ≤ B := by
  classical
  obtain ⟨t, ht⟩ := translates_finite hl hc (l + 1)
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hc
  have hbase (s : Finset ℤ) (x : X) (hx : x ∈ box 0 l) :
      ∑ j ∈ s, ‖φ (shift (j * l) x)‖ ≤ t.card * max M 0 := by
    have hx' : |x 0| < l + 1 := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
    calc ∑ j ∈ s, ‖φ (shift (j * l) x)‖
        = ∑ j ∈ s.filter (· ∈ t), ‖φ (shift (j * l) x)‖ := by
          refine (Finset.sum_filter_of_ne fun j _ hne => ?_).symm
          by_contra hj
          exact hne (by rw [ht x hx' j hj, norm_zero])
      _ ≤ ∑ j ∈ t, ‖φ (shift (j * l) x)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => (Finset.mem_filter.1 hj).2) fun _ _ _ => norm_nonneg _
      _ ≤ t.card • max M 0 :=
          Finset.sum_le_card_nsmul _ _ _ fun j _ => (hM _).trans (le_max_left _ _)
      _ = _ := nsmul_eq_mul _ _
  refine ⟨t.card * max M 0, by positivity, fun s x => ?_⟩
  have h := hbase (s.map (Equiv.addRight ⌊x 0 / l⌋).toEmbedding) (wrap l x) (wrap_mem_box hl x)
  rw [Finset.sum_map] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
  congr 2
  rw [wrap, shift_shift]
  congr 1
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight]; push_cast; ring

theorem block_test {g : X → X} (hg : SolTest g) (K : ℕ) : SolTest (block l g K) :=
  SolTest.sum _ fun _ => hg.shift _

theorem block_deriv {g : X → X} (hg : SolTest g) (K : ℕ) (i j : Axis) (x : X) :
    Strain.derivEntry (block l g K) i j x =
      ∑ k ∈ Finset.range K, Strain.derivEntry g i j (shift (-(k * l)) x) := by
  have h1 : fderiv ℝ (block l g K) x =
      ∑ k ∈ Finset.range K, fderiv ℝ (fun y => g (shift (-(k * l)) y)) x :=
    fderiv_fun_sum fun k _ => (hg.shift _).smooth.differentiable (by simp) x
  unfold Strain.derivEntry
  rw [h1]
  simp only [fderiv_comp_shift]
  let L : (X →L[ℝ] X) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j : X →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ X (unitVec i))
  exact map_sum L _ _

theorem deriv_continuous {g : X → X} (hg : SolTest g) (i j : Axis) :
    Continuous (Strain.derivEntry g i j) :=
  (EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp
    ((hg.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem deriv_compact {g : X → X} (hg : SolTest g) (i j : Axis) :
    HasCompactSupport (Strain.derivEntry g i j) :=
  (hg.compact.fderiv_apply ℝ (unitVec i)).comp_left
    (g := fun v : X => v j) (by simp)

/-- The rows and their derivatives are bounded, independently of their length. -/
theorem block_bound (hl : 0 < l) {g : X → X} (hg : SolTest g) : ∃ B : ℝ, 0 ≤ B ∧
    (∀ K x, ‖block l g K x‖ ≤ B) ∧ ∀ K i j x, |Strain.derivEntry (block l g K) i j x| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := translates_bound hl hg.smooth.continuous hg.compact
  have h := fun i j => translates_bound hl (deriv_continuous hg i j) (deriv_compact hg i j)
  choose D hD0 hD using h
  have hsum (i j : Axis) : D i j ≤ ∑ i, ∑ j, D i j :=
    (Finset.single_le_sum (fun j _ => hD0 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, D i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hD0 i j) (Finset.mem_univ i))
  have hS : 0 ≤ ∑ i, ∑ j, D i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD0 i j
  refine ⟨B + ∑ i, ∑ j, D i j, by positivity, fun K x => ?_, fun K i j x => ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    rw [← sum_negCast (fun y => ‖g y‖)]
    linarith [hB ((Finset.range K).map negCast) x]
  · rw [block_deriv hg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_negCast (fun y => |Strain.derivEntry g i j y|)]
    have := hD i j ((Finset.range K).map negCast) x
    simp only [Real.norm_eq_abs] at this
    linarith [hsum i j]

theorem ball_of_support {R : ℝ} (hR : 0 < R) {x : X} (h0 : |x 0| ≤ R) (h1 : rsq x ≤ R ^ 2)
    {R' : ℝ} (hR' : 2 * R ≤ R') : x ∈ Metric.closedBall (0 : X) R' := by
  rw [mem_closedBall_zero_iff]
  refine le_trans (le_of_sq_le_sq ?_ (by positivity)) hR'
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have h2 : x 0 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  unfold rsq at h1
  nlinarith

/-- The support of a row: its end and its volume. -/
theorem block_support (hl : 0 < l) {g : X → X} (hg : SolTest g) : ∃ R V : ℝ, 0 < R ∧ 0 ≤ V ∧
    ∀ K, (∀ x ∈ tsupport (block l g K), x 0 ≤ K * l + R) ∧
      (volume : Measure X).real (tsupport (block l g K)) ≤ V * (K + 1) := by
  obtain ⟨R, hR, hs⟩ := support_box hg.compact
  set Q : Set X := Metric.closedBall 0 (2 * (R + l)) with hQ
  have hQv : (volume : Measure X) Q ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨R, (volume : Measure X).real Q, hR, measureReal_nonneg, fun K => ?_⟩
  set T : Set X := {x | -R ≤ x 0 ∧ x 0 ≤ K * l + R ∧ rsq x ≤ R ^ 2} with hT
  have hTc : IsClosed T :=
    (isClosed_le continuous_const (coord_continuous 0)).inter
      ((isClosed_le (coord_continuous 0) continuous_const).inter
        (isClosed_le rsq_continuous continuous_const))
  have hsub : tsupport (block l g K) ⊆ T := by
    refine closure_minimal (fun x hx => ?_) hTc
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨h1, h2, h3⟩ := hs _ hne
    rw [shift_zero_coord] at h1 h2
    rw [rsq_shift] at h3
    have hjK : (j : ℝ) * l ≤ K * l :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hj).le) hl.le
    have hj0 : 0 ≤ (j : ℝ) * l := by positivity
    exact ⟨by linarith, by linarith, h3.le⟩
  refine ⟨fun x hx => (hsub hx).2.1, ?_⟩
  have hcover : T ⊆ ⋃ i ∈ Finset.range (K + 1), shift (-(i * l)) ⁻¹' Q := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hx
    simp only [Set.mem_iUnion]
    set i := min ⌊x 0 / l⌋₊ K with hi
    refine ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _)), ?_⟩
    refine ball_of_support (by positivity) ?_ ?_ le_rfl
    · rw [shift_zero_coord, abs_le]
      have hiK : (i : ℝ) ≤ K := by exact_mod_cast min_le_right _ _
      by_cases hx0 : 0 ≤ x 0
      · have h4 : (⌊x 0 / l⌋₊ : ℝ) * l ≤ x 0 :=
          (le_div_iff₀ hl).1 (Nat.floor_le (by positivity))
        have h5 : x 0 < (⌊x 0 / l⌋₊ + 1) * l := (div_lt_iff₀ hl).1 (Nat.lt_floor_add_one _)
        rcases le_total ⌊x 0 / l⌋₊ K with h | h
        · have : (i : ℝ) = ⌊x 0 / l⌋₊ := by rw [hi, min_eq_left h]
          rw [this]; constructor <;> linarith
        · have h6 : (i : ℝ) = K := by rw [hi, min_eq_right h]
          have h7 : (K : ℝ) * l ≤ ⌊x 0 / l⌋₊ * l :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl.le
          rw [h6]; constructor <;> linarith
      · have h4 : i = 0 := by
          rw [hi, Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_le.1 hx0).le hl.le)]
          simp
        rw [h4]; push_cast; constructor <;> linarith [not_le.1 hx0]
    · rw [rsq_shift]
      exact h3.trans (pow_le_pow_left₀ hR.le (by linarith) 2)
  have hv (i : ℕ) : (volume : Measure X) (shift (-(i * l)) ⁻¹' Q) = volume Q :=
    (shift_mp _).measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have hle : (volume : Measure X) (tsupport (block l g K)) ≤ (K + 1 : ℕ) * volume Q := by
    calc _ ≤ (volume : Measure X) (⋃ i ∈ Finset.range (K + 1), shift (-(i * l)) ⁻¹' Q) :=
          measure_mono (hsub.trans hcover)
      _ ≤ ∑ i ∈ Finset.range (K + 1), (volume : Measure X) (shift (-(i * l)) ⁻¹' Q) :=
          measure_biUnion_finset_le _ _
      _ = _ := by simp only [hv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h9 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hQv) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h9
  push_cast at h9
  rw [mul_comm]; exact h9

theorem perSum_shift (g : X → X) (i : ℤ) (x : X) :
    perSum l g (shift (i * l) x) = perSum l g x := by
  unfold perSum
  rw [← (Equiv.addRight i).tsum_eq (fun j : ℤ => g (shift (j * l) x))]
  refine tsum_congr fun j => ?_
  rw [shift_shift]
  congr 2
  simp only [Equiv.coe_addRight]; push_cast; ring

theorem perExt_perSum (hl : 0 < l) {g : X → X} {w : PerFlow l}
    (hw : ⇑w =ᵐ[volume.restrict (slab 0 l)] perSum l g) :
    perExt l w =ᵐ[(volume : Measure X)] perSum l g := by
  filter_upwards [ae_wrap hl hw] with x hx
  rw [perExt, hx, wrap]
  have h := perSum_shift (l := l) g (-⌊x 0 / l⌋) x
  push_cast at h
  rwa [neg_mul] at h

/-- A row differs from the periodic field only near its two ends. -/
theorem block_error (hl : 0 < l) {g : X → X} (hg : SolTest g) {w : PerFlow l}
    (hw : ⇑w =ᵐ[volume.restrict (slab 0 l)] perSum l g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ,
    ∫ x, ‖(box 0 (K * l)).indicator (perExt l w) x - block l g K x‖ ^ 2 ≤ C := by
  obtain ⟨R, hR, hs⟩ := support_box hg.compact
  obtain ⟨B, hB0, hB⟩ := translates_bound hl hg.smooth.continuous hg.compact
  set Q : Set X := Metric.closedBall 0 (2 * R) with hQ
  have hQm : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  have hQv : (volume : Measure X) Q ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  set c : X → ℝ := Q.indicator fun _ => (2 * B) ^ 2 with hc
  have hci : Integrable c volume :=
    (integrable_indicator_iff hQm).2 (integrableOn_const hQv)
  have hc0 : ∀ x, 0 ≤ c x := fun x => Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
  refine ⟨(∫ x, c x) + ∫ x, c x, add_nonneg (integral_nonneg hc0) (integral_nonneg hc0),
    fun K => ?_⟩
  have hci' : Integrable (fun x => c (shift (-(K * l)) x)) volume :=
    (shift_mp _).integrable_comp_of_integrable hci
  have hint : ∫ x, (c x + c (shift (-(K * l)) x)) = (∫ x, c x) + ∫ x, c x := by
    rw [integral_add hci hci', integral_shift]
  rw [← hint]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (hci.add hci') ?_
  filter_upwards [perExt_perSum hl hw] with x hx
  change _ ≤ c x + c (shift (-(K * l)) x)
  have hKl : 0 ≤ (K : ℝ) * l := by positivity
  -- the size of both fields
  have hblock : ‖block l g K x‖ ≤ B := by
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_negCast (fun y => ‖g y‖)]
    exact hB _ x
  have hsumle : ‖perSum l g x‖ ≤ B := by
    obtain ⟨s, hs⟩ := perSum_local hl hg.compact (|x 0| + 1)
    rw [hs x (by linarith)]
    exact (norm_sum_le _ _).trans (hB s x)
  have hsize : ‖(box 0 (K * l)).indicator (perExt l w) x - block l g K x‖ ^ 2 ≤ (2 * B) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    have h1 : ‖(box 0 (K * l)).indicator (perExt l w) x‖ ≤ B := by
      by_cases h : x ∈ box 0 (K * l)
      · rw [Set.indicator_of_mem h, hx]; exact hsumle
      · rw [Set.indicator_of_notMem h, norm_zero]; exact hB0
    linarith
  by_cases h1 : x ∈ Q
  · have : c x = (2 * B) ^ 2 := Set.indicator_of_mem h1 _
    linarith [hc0 (shift (-(K * l)) x)]
  by_cases h2 : shift (-(K * l)) x ∈ Q
  · have : c (shift (-(K * l)) x) = (2 * B) ^ 2 := Set.indicator_of_mem h2 _
    linarith [hc0 x]
  -- elsewhere the two fields agree
  have hzero : (box 0 (K * l)).indicator (perExt l w) x - block l g K x = 0 := by
    have hterm (j : ℤ) (h : g (shift (j * l) x) ≠ 0) : |x 0 + j * l| < R ∧ rsq x < R ^ 2 := by
      obtain ⟨a, b, d⟩ := hs _ h
      rw [shift_zero_coord] at a b
      rw [rsq_shift] at d
      exact ⟨abs_lt.2 ⟨a, b⟩, d⟩
    have hbl : block l g K x = ∑ j ∈ (Finset.range K).map negCast, g (shift (j * l) x) :=
      (sum_negCast g K x).symm
    have hn1 (hr : rsq x < R ^ 2) : R < |x 0| := by
      by_contra h
      exact h1 (ball_of_support hR (not_lt.1 h) hr.le le_rfl)
    have hn2 (hr : rsq x < R ^ 2) : R < |x 0 - K * l| := by
      by_contra h
      refine h2 (ball_of_support hR ?_ (by rw [rsq_shift]; exact hr.le) le_rfl)
      rw [shift_zero_coord, ← sub_eq_add_neg]; exact not_lt.1 h
    by_cases hbox : x ∈ box 0 (K * l)
    · rw [Set.indicator_of_mem hbox, hx, sub_eq_zero, hbl, perSum]
      refine tsum_eq_sum fun j hj => ?_
      by_contra hne
      obtain ⟨h3, hr⟩ := hterm j hne
      have h4 := hn1 hr
      have h5 := hn2 hr
      rw [abs_of_nonneg hbox.1] at h4
      rw [abs_of_neg (by linarith [hbox.2])] at h5
      obtain ⟨h6, h7⟩ := abs_lt.1 h3
      apply hj
      rw [Finset.mem_map]
      have hjneg : j ≤ 0 := by
        by_contra hpos
        have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
        nlinarith
      have hjK : -(K : ℤ) < j := by
        by_contra hh
        have : (j : ℝ) ≤ -(K : ℝ) := by exact_mod_cast not_lt.1 hh
        nlinarith
      exact ⟨j.natAbs, Finset.mem_range.2 (by omega), by
        change -(j.natAbs : ℤ) = j; omega⟩
    · rw [Set.indicator_of_notMem hbox, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_contra hne
      have hne' : g (shift (((-(j : ℤ) : ℤ) : ℝ) * l) x) ≠ 0 := by
        push_cast; rwa [neg_mul]
      obtain ⟨h3, hr⟩ := hterm _ hne'
      have h4 := hn1 hr
      have h5 := hn2 hr
      push_cast at h3
      obtain ⟨h6, h7⟩ := abs_lt.1 h3
      have hj0 : 0 ≤ (j : ℝ) * l := by positivity
      have hjK : (j : ℝ) * l ≤ K * l :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hj).le) hl.le
      by_cases h0 : 0 ≤ x 0
      · have h8 : K * l ≤ x 0 := by by_contra h; exact hbox ⟨h0, not_le.1 h⟩
        rw [abs_of_nonneg (by linarith)] at h5
        linarith
      · rw [abs_of_neg (not_le.1 h0)] at h4
        linarith
  rw [hzero, norm_zero]
  have := add_nonneg (hc0 x) (hc0 (shift (-(K * l)) x))
  simpa using this

/-! ### Test fields close to the fields of the hull -/

theorem four_squares (a b c d : X) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le (a + b) c, norm_add_le a b])
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- A field that equals a periodic field on the inner cells, compared with a row of test
fields. -/
theorem competitor_block (hl : 0 < l) {U w : PerFlow l} {g : X → X} (hg : SolTest g)
    (hw : ⇑w =ᵐ[volume.restrict (slab 0 l)] perSum l g) (C : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C' : ℝ, ∀ N : ℕ, m + 1 ≤ N → ∀ v : Flow,
      (∀ᵐ x ∂(volume : Measure X), x ∈ box l (((N : ℝ) - 1) * l) → v x = perExt l U x) →
      ∫ x in (box l (((N : ℝ) - 1) * l))ᶜ, ‖v x‖ ^ 2 ≤ C →
      ∫ x, ‖v x - block l g (N - m) x‖ ^ 2 ≤ 4 * (N * ‖U - w‖ ^ 2) + C' := by
  obtain ⟨C₁, hC₁, herr⟩ := block_error hl hg hw
  refine ⟨4 * (C + m * ‖w‖ ^ 2 + C₁), fun N hN v hv hout => ?_⟩
  set K := N - m with hK
  have hKN : (K : ℝ) = N - m := by rw [hK, Nat.cast_sub (by omega)]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  set S : Set X := box l (((N : ℝ) - 1) * l) with hS
  have hSm : MeasurableSet S := box_measurable _ _
  -- the four energies
  have hinner (y : PerFlow l) (j : ℤ) (n : ℕ) (a b : ℝ) (ha : a = j * l) (hb : b = (j + n) * l) :
      Integrable ((box a b).indicator fun x => ‖perExt l y x‖ ^ 2) volume ∧
      ∫ x, (box a b).indicator (fun x => ‖perExt l y x‖ ^ 2) x = n * ‖y‖ ^ 2 := by
    obtain ⟨h1, h2⟩ := perExt_boxes_sq hl y j n
    rw [ha, hb]
    exact ⟨(integrable_indicator_iff (box_measurable _ _)).2 h1, by
      rw [integral_indicator (box_measurable _ _), h2]⟩
  have hvi : Integrable (fun x => ‖v x‖ ^ 2) (volume : Measure X) :=
    (Lp.memLp v).integrable_norm_pow (by norm_num)
  have hA : Integrable (Sᶜ.indicator fun x => ‖v x‖ ^ 2) volume := hvi.indicator hSm.compl
  have hA' : ∫ x, Sᶜ.indicator (fun x => ‖v x‖ ^ 2) x ≤ C := by
    rw [integral_indicator hSm.compl]; exact hout
  obtain ⟨hB, hB'⟩ := hinner (U - w) 1 (N - 2) l (((N : ℝ) - 1) * l) (by simp) (by
    rw [Nat.cast_sub (by omega)]; push_cast; ring)
  obtain ⟨hG, hG'⟩ := hinner w 0 1 0 l (by simp) (by simp)
  obtain ⟨hH, hH'⟩ := hinner w K (m - 1) (K * l) (((N : ℝ) - 1) * l) (by simp) (by
    rw [Nat.cast_sub hm, Int.cast_natCast, hKN]; push_cast; ring)
  set e : X → X := fun x => (box 0 (K * l)).indicator (perExt l w) x - block l g K x with he
  have hKbox : MemLp ((box 0 (K * l)).indicator (perExt l w)) 2 (volume : Measure X) := by
    rw [memLp_indicator_iff_restrict (box_measurable _ _).nullMeasurableSet]
    exact perExt_memLp hl w _ _
  have hem : MemLp e 2 (volume : Measure X) := hKbox.sub (block_test hg K).memLp
  have hE : Integrable (fun x => ‖e x‖ ^ 2) volume := hem.integrable_norm_pow (by norm_num)
  have hE' : ∫ x, ‖e x‖ ^ 2 ≤ C₁ := herr K
  have hsub : ∀ᵐ x ∂(volume : Measure X), perExt l (U - w : PerFlow l) x =
      perExt l U x - perExt l w x := by
    filter_upwards [ae_wrap hl (Lp.coeFn_sub U w)] with x hx
    simp only [perExt]; rw [hx]; rfl
  have hpt : ∀ᵐ x ∂(volume : Measure X), ‖v x - block l g K x‖ ^ 2 ≤
      4 * (Sᶜ.indicator (fun x => ‖v x‖ ^ 2) x + S.indicator
        (fun x => ‖perExt l (U - w : PerFlow l) x‖ ^ 2) x +
        ((box 0 l).indicator (fun x => ‖perExt l w x‖ ^ 2) x +
          (box (K * l) (((N : ℝ) - 1) * l)).indicator (fun x => ‖perExt l w x‖ ^ 2) x) +
        ‖e x‖ ^ 2) := by
    filter_upwards [hv, hsub] with x h1 h2
    have hlK : l ≤ K * l := by nlinarith
    have hKN' : (K : ℝ) * l ≤ ((N : ℝ) - 1) * l :=
      mul_le_mul_of_nonneg_right (by rw [hKN]; linarith) hl.le
    have hb0 : 0 ≤ (box 0 l).indicator (fun x => ‖perExt l w x‖ ^ 2) x :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
    have hb1 : 0 ≤ (box (K * l) (((N : ℝ) - 1) * l)).indicator
        (fun x => ‖perExt l w x‖ ^ 2) x := Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
    have hex : block l g K x = (box 0 (K * l)).indicator (perExt l w) x - e x := by
      exact (sub_sub_cancel _ _).symm
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hxS), Set.indicator_of_mem hxS]
      by_cases hxK : x ∈ box 0 (K * l)
      · have h3 : v x - block l g K x = 0 + perExt l (U - w : PerFlow l) x + 0 + e x := by
          rw [h1 hxS, h2, hex, Set.indicator_of_mem hxK]; abel
        have h4 := four_squares 0 (perExt l (U - w : PerFlow l) x) 0 (e x)
        rw [← h3] at h4
        simp only [norm_zero] at h4
        linarith
      · have hx2 : x ∈ box (K * l) (((N : ℝ) - 1) * l) := by
          refine ⟨?_, hxS.2⟩
          by_contra h
          exact hxK ⟨hl.le.trans hxS.1, not_le.1 h⟩
        have h3 : v x - block l g K x =
            0 + perExt l (U - w : PerFlow l) x + perExt l w x + e x := by
          rw [h1 hxS, h2, hex, Set.indicator_of_notMem hxK]; abel
        have h4 := four_squares 0 (perExt l (U - w : PerFlow l) x) (perExt l w x) (e x)
        rw [← h3] at h4
        rw [Set.indicator_of_mem hx2]
        simp only [norm_zero] at h4
        linarith
    · rw [Set.indicator_of_mem (Set.mem_compl hxS), Set.indicator_of_notMem hxS]
      by_cases hxK : x ∈ box 0 (K * l)
      · have hx2 : x ∈ box 0 l := by
          refine ⟨hxK.1, ?_⟩
          by_contra h
          exact hxS ⟨not_lt.1 h, hxK.2.trans_le hKN'⟩
        have h3 : v x - block l g K x = v x + 0 + -perExt l w x + e x := by
          rw [hex, Set.indicator_of_mem hxK]; abel
        have h4 := four_squares (v x) 0 (-perExt l w x) (e x)
        rw [← h3] at h4
        rw [Set.indicator_of_mem hx2]
        simp only [norm_zero, norm_neg] at h4
        linarith
      · have h3 : v x - block l g K x = v x + 0 + 0 + e x := by
          rw [hex, Set.indicator_of_notMem hxK]; abel
        have h4 := four_squares (v x) 0 0 (e x)
        rw [← h3] at h4
        simp only [norm_zero] at h4
        linarith
  have hL : Integrable (fun x => ‖v x - block l g K x‖ ^ 2) (volume : Measure X) :=
    ((Lp.memLp v).sub (block_test hg K).memLp).integrable_norm_pow (by norm_num)
  have hRi := (((hA.add hB).add (hG.add hH)).add hE).const_mul 4
  refine (integral_mono_ae hL hRi hpt).trans ?_
  have hval : ∫ x, 4 * (Sᶜ.indicator (fun x => ‖v x‖ ^ 2) x + S.indicator
        (fun x => ‖perExt l (U - w : PerFlow l) x‖ ^ 2) x +
        ((box 0 l).indicator (fun x => ‖perExt l w x‖ ^ 2) x +
          (box (K * l) (((N : ℝ) - 1) * l)).indicator (fun x => ‖perExt l w x‖ ^ 2) x) +
        ‖e x‖ ^ 2) = 4 * ((∫ x, Sᶜ.indicator (fun x => ‖v x‖ ^ 2) x) +
          ((N - 2 : ℕ) : ℝ) * ‖U - w‖ ^ 2 +
          (((1 : ℕ) : ℝ) * ‖w‖ ^ 2 + ((m - 1 : ℕ) : ℝ) * ‖w‖ ^ 2) + ∫ x, ‖e x‖ ^ 2) := by
    rw [integral_const_mul, ← hB', ← hG', ← hH']
    congr 1
    have i1 := integral_add (hA.add hB) (hG.add hH)
    have i2 := integral_add ((hA.add hB).add (hG.add hH)) hE
    have i3 := integral_add hA hB
    have i4 := integral_add hG hH
    simp only [Pi.add_apply] at i1 i2 i3 i4
    rw [i2, i1, i3, i4]
  refine (le_of_eq hval).trans ?_
  have hN2 : ((N - 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have hm2 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; simp
  rw [hm2]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hN2 (sq_nonneg ‖U - w‖)]

/-- **Test fields.** For every motion there are smooth solenoidal fields of compact support that
stay `a` behind the end of the hull, are bounded together with their derivatives, live on a
volume proportional to the length, and approach the field of the hull. -/
theorem exists_test_fields {H : Hull} (hH : H.Regular) (q : Fin 4 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (a : ℝ) : ∃ (m : ℕ) (B V C : ℝ), 0 ≤ B ∧ 0 ≤ V ∧ ∀ (N : ℕ) (hN : 2 ≤ N), m ≤ N →
      ∃ g : X → X, SolTest g ∧ (∀ x, ‖g x‖ ≤ B) ∧
        (∀ i j x, |Strain.derivEntry g i j x| ≤ B) ∧
        (∀ x ∈ tsupport g, x 0 ≤ N * H.length - a) ∧
        (volume : Measure X).real (tsupport g) ≤ V * N ∧
        ∫ x, ‖motionField (H.region' N (by omega) 0) q x - g x‖ ^ 2 ≤ ε * N + C := by
  have hl := H.length_pos
  set u := synth H.field q with hu
  have hus : u ∈ perSol H.length := (H.toCell.synth_isField q).solenoidal
  set θ : ℝ := min 1 (ε / (4 * ‖u‖ + 36)) with hθ
  have hD : 0 < 4 * ‖u‖ + 36 := by positivity
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθε : θ * (4 * ‖u‖ + 36) ≤ ε := (le_div_iff₀ hD).1 (min_le_right _ _)
  obtain ⟨U, C₁, hUs, hUu, hC₁, hcomp⟩ := exists_competitor hH q (sq_pos_of_pos hθ0)
  obtain ⟨C₂, hlow⟩ := lower_bound hH q (sq_pos_of_pos hθ0)
  obtain ⟨g, hg, w, hws, hw, huw⟩ := sums_dense hl hus hθ0
  obtain ⟨B, hB0, hB1, hB2⟩ := block_bound hl hg
  obtain ⟨R, V, hR, hV, hsupp⟩ := block_support hl hg
  obtain ⟨m, hm⟩ := exists_nat_ge ((R + |a|) / H.length)
  have hm' : R + |a| ≤ m * H.length := (div_le_iff₀ hl).1 hm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm'; simp at hm'; linarith [abs_nonneg a]
    · exact h
  obtain ⟨C₃, hC₃⟩ := competitor_block (U := U) hl hg hw C₁ hm1
  have hUu' : ‖U - u‖ ≤ θ := le_of_sq_le_sq hUu hθ0.le
  have hUw : ‖U - w‖ ^ 2 ≤ 4 * θ ^ 2 := by
    have h1 : ‖U - w‖ ≤ θ + θ := by
      have : U - w = (U - u) + (u - w) := by abel
      rw [this]; exact (norm_add_le _ _).trans (add_le_add hUu' huw.le)
    calc ‖U - w‖ ^ 2 ≤ (θ + θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by ring
  have hUn : ‖U‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * ‖u‖ * θ + θ ^ 2 := by
    have h1 : ‖U‖ ≤ ‖u‖ + θ := by
      have : U = u + (U - u) := by abel
      rw [this]; exact (norm_add_le _ _).trans (add_le_add le_rfl hUu')
    calc ‖U‖ ^ 2 ≤ (‖u‖ + θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by ring
  refine ⟨m + 1, B, V, 2 * (C₁ + |C₂|) + 2 * |C₃|, hB0, hV, fun N hN hmN => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKN : ((N - m : ℕ) : ℝ) = N - m := by rw [Nat.cast_sub (by omega)]
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  refine ⟨block H.length g (N - m), block_test hg _, hB1 _, hB2 _, fun x hx => ?_, ?_, ?_⟩
  · have h := (hsupp (N - m)).1 x hx
    rw [hKN] at h
    nlinarith [le_abs_self a]
  · refine (hsupp (N - m)).2.trans (mul_le_mul_of_nonneg_left ?_ hV)
    rw [hKN]; linarith
  obtain ⟨v, hvs, hin, hper, hout⟩ := hcomp N hN
  set F := motionField (H.region' N (by omega) 0) q with hF
  have hset : (H.region' N (by omega) 0).set = H.base N := by
    change shift 0 '' H.base N = H.base N
    ext x; simp
  have hgap := kelvin_gap (D := H.region' N (by omega) 0) (q := q) hvs (by
    change ∀ᵐ x ∂(volume : Measure X), x ∈ (H.region' N (by omega) 0).set → v x = motion q x
    rw [hset]; exact hin)
  rw [← hF] at hgap
  -- the energy of the competitor
  have hvE : ‖v‖ ^ 2 ≤ ((N : ℝ) - 2) * ‖U‖ ^ 2 + C₁ := by
    have hvi : Integrable (fun x => ‖v x‖ ^ 2) (volume : Measure X) :=
      (Lp.memLp v).integrable_norm_pow (by norm_num)
    rw [sq_integral, ← integral_add_compl
      (box_measurable H.length (((N : ℝ) - 1) * H.length)) hvi]
    refine add_le_add (le_of_eq ?_) hout
    have h1 := (perExt_boxes_sq hl U 1 (N - 2)).2
    have h2 : box (((1 : ℤ) : ℝ) * H.length) ((((1 : ℤ) : ℝ) + ((N - 2 : ℕ) : ℝ)) * H.length) =
        box H.length (((N : ℝ) - 1) * H.length) := by
      rw [Nat.cast_sub hN]; push_cast; congr 1 <;> ring
    rw [h2] at h1
    have h3 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub hN]; simp
    rw [← h3, ← h1]
    refine setIntegral_congr_ae (box_measurable _ _) ?_
    filter_upwards [hper] with x hx hm
    rw [hx hm]
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hgapE : ‖v - F‖ ^ 2 ≤ N * (2 * ‖u‖ * θ + 2 * θ ^ 2) + (C₁ + |C₂|) := by
    have h1 := hlow N hN
    rw [← hF, ← hu] at h1
    have h2 : ((N : ℝ) - 2) * ‖U‖ ^ 2 ≤
        ((N : ℝ) - 2) * (‖u‖ ^ 2 + 2 * ‖u‖ * θ + θ ^ 2) := mul_le_mul_of_nonneg_left hUn hN2
    have h3 : 0 ≤ 2 * ‖u‖ * θ + 2 * θ ^ 2 := by positivity
    nlinarith [le_abs_self C₂]
  have hblock := hC₃ N (by omega) v hper hout
  -- the triangle inequality
  have hvi : MemLp (fun x => v x - F x) 2 (volume : Measure X) := (Lp.memLp v).sub (Lp.memLp F)
  have hbi : MemLp (fun x => v x - block H.length g (N - m) x) 2 (volume : Measure X) :=
    (Lp.memLp v).sub (block_test hg _).memLp
  have hFi : MemLp (fun x => F x - block H.length g (N - m) x) 2 (volume : Measure X) :=
    (Lp.memLp F).sub (block_test hg _).memLp
  have hvF : ∫ x, ‖v x - F x‖ ^ 2 = ‖v - F‖ ^ 2 := by
    rw [sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub v F] with x hx
    rw [hx]; rfl
  have htri : ∫ x, ‖F x - block H.length g (N - m) x‖ ^ 2 ≤
      2 * (∫ x, ‖v x - F x‖ ^ 2) + 2 * ∫ x, ‖v x - block H.length g (N - m) x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hvi.integrable_norm_pow (by norm_num)).const_mul 2)
        ((hbi.integrable_norm_pow (by norm_num)).const_mul 2)]
    refine integral_mono (hFi.integrable_norm_pow (by norm_num))
      (((hvi.integrable_norm_pow (by norm_num)).const_mul 2).add
        ((hbi.integrable_norm_pow (by norm_num)).const_mul 2)) fun x => ?_
    simp only
    set y := v x - F x with hy
    set z := v x - block H.length g (N - m) x with hz
    have h1 : F x - block H.length g (N - m) x = z - y := by rw [hy, hz]; abel
    rw [h1]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z y) 2
    nlinarith [sq_nonneg (‖y‖ - ‖z‖)]
  rw [hvF] at htri
  refine htri.trans ?_
  have h4 : (N : ℝ) * ‖U - w‖ ^ 2 ≤ N * (4 * θ ^ 2) := mul_le_mul_of_nonneg_left hUw hN0
  have h5 : 4 * ‖u‖ * θ + 36 * θ ^ 2 ≤ ε := by nlinarith
  have h6 := mul_le_mul_of_nonneg_right h5 hN0
  nlinarith [le_abs_self C₃]

end Wake
end

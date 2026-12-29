-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open MeasureTheory Real Filter
open scoped Topology ENNReal

namespace Wake

/-- Closed disks in the plane. -/
def planeDisk (r : ℝ) : Set (ℝ × ℝ) := {y | y.1 ^ 2 + y.2 ^ 2 ≤ r ^ 2}

theorem planeDisk_measurable (r : ℝ) : MeasurableSet (planeDisk r) :=
  measurableSet_le (by fun_prop) measurable_const

theorem planeDisk_finite (r : ℝ) : volume (planeDisk r) ≠ ∞ := by
  have hsub : planeDisk r ⊆ Metric.closedBall (0 : ℝ × ℝ) |r| := by
    intro y hy
    have h : y.1 ^ 2 + y.2 ^ 2 ≤ r ^ 2 := hy
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨sq_le_sq.1 (by nlinarith [sq_nonneg y.2]), sq_le_sq.1 (by nlinarith [sq_nonneg y.1])⟩
  exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne

theorem planeDisk_mono : Monotone fun n : ℕ => planeDisk n := by
  intro n k h y hy
  have h1 : y.1 ^ 2 + y.2 ^ 2 ≤ (n : ℝ) ^ 2 := hy
  have h2 : (n : ℝ) ≤ k := by exact_mod_cast h
  change y.1 ^ 2 + y.2 ^ 2 ≤ (k : ℝ) ^ 2
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) h2 2)

theorem planeDisk_union : (⋃ n : ℕ, planeDisk n) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (y.1 ^ 2 + y.2 ^ 2 + 1)
  refine ⟨n, ?_⟩
  change y.1 ^ 2 + y.2 ^ 2 ≤ (n : ℝ) ^ 2
  nlinarith [sq_nonneg y.1, sq_nonneg y.2]

theorem planeDisk_large (c : ℝ) : ∃ k : ℕ, ∀ j ≥ k, c < volume.real (planeDisk j) := by
  have h := tendsto_measure_iUnion_atTop (μ := (volume : Measure (ℝ × ℝ))) planeDisk_mono
  have htop : (volume : Measure (ℝ × ℝ)) Set.univ = ∞ := by
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]; simp
  rw [planeDisk_union, htop] at h
  have h1 := (tendsto_order.1 h).1 (ENNReal.ofReal |c|) ENNReal.ofReal_lt_top
  obtain ⟨k, hk⟩ := eventually_atTop.1 h1
  refine ⟨k, fun j hj => (le_abs_self c).trans_lt ?_⟩
  exact (ENNReal.ofReal_lt_iff_lt_toReal (abs_nonneg c) (planeDisk_finite _)).1 (hk j hj)

/-- Change a square integrable function in the plane by a small amount far from the origin, so
that nothing is left outside a large disk and the integral over the disk is zero. -/
theorem plane_trim {m : ℝ × ℝ → ℝ} (hm : MemLp m 2 volume) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) :
    ∃ (b : ℝ × ℝ → ℝ) (r : ℝ), Measurable b ∧ MemLp b 2 volume ∧ R < r ∧
      (∀ y : ℝ × ℝ, y.1 ^ 2 + y.2 ^ 2 ≤ R ^ 2 → b y = 0) ∧
      (∀ᵐ y : ℝ × ℝ, r ^ 2 < y.1 ^ 2 + y.2 ^ 2 → b y = m y) ∧
      ∫ y in {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 ≤ r ^ 2}, (m y - b y) = 0 ∧
      ∫ y, b y ^ 2 ≤ ε := by
  have hm1 := hm.aestronglyMeasurable
  set f := hm1.mk m with hf
  have hfm : Measurable f := hm1.stronglyMeasurable_mk.measurable
  have hae : m =ᵐ[volume] f := hm1.ae_eq_mk
  have hf2 : MemLp f 2 volume := (memLp_congr_ae hae).1 hm
  have hsq : Integrable (fun y => f y ^ 2) volume := hf2.integrable_sq
  -- the tail
  have htail := tendsto_setIntegral_of_antitone (μ := (volume : Measure (ℝ × ℝ)))
    (s := fun n : ℕ => (planeDisk n)ᶜ) (f := fun y => f y ^ 2)
    (fun n => (planeDisk_measurable n).compl)
    (fun n k h => Set.compl_subset_compl.2 (planeDisk_mono h)) ⟨0, hsq.integrableOn⟩
  rw [← Set.compl_iUnion, planeDisk_union, Set.compl_univ, setIntegral_empty] at htail
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_order.1 htail).2 (ε / 8) (by positivity))
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge R
  set n := max n₀ n₁ with hn
  have htn : ∫ y in (planeDisk n)ᶜ, f y ^ 2 < ε / 8 := hn₀ n (le_max_left _ _)
  have hRn : R ≤ n := hn₁.trans (by exact_mod_cast le_max_right n₀ n₁)
  set F := ∫ y in planeDisk n, f y with hF
  obtain ⟨k₀, hk₀⟩ := planeDisk_large (volume.real (planeDisk n) + (1 + 8 * F ^ 2 / ε))
  set k := max k₀ (n + 1) with hk
  have hnk : n ≤ k := (Nat.le_succ n).trans (le_max_right _ _)
  set A := volume.real (planeDisk k \ planeDisk n) with hA
  have hAeq : A = volume.real (planeDisk k) - volume.real (planeDisk n) :=
    measureReal_sdiff (planeDisk_mono hnk) (planeDisk_measurable n) (planeDisk_finite k)
  have hAbig : 1 + 8 * F ^ 2 / ε < A := by
    rw [hAeq]; linarith [hk₀ k (le_max_left _ _)]
  have hq : 0 ≤ 8 * F ^ 2 / ε := by positivity
  have hA0 : 0 < A := by linarith
  have hS : MeasurableSet (planeDisk k \ planeDisk n) :=
    (planeDisk_measurable k).inter (planeDisk_measurable n).compl
  have hSf : volume (planeDisk k \ planeDisk n) ≠ ∞ :=
    ((measure_mono Set.sdiff_subset).trans_lt (planeDisk_finite k).lt_top).ne
  set b₁ : ℝ × ℝ → ℝ := (planeDisk n)ᶜ.indicator f with hb₁
  set b₂ : ℝ × ℝ → ℝ := (planeDisk k \ planeDisk n).indicator fun _ => F / A with hb₂
  have hm₁ : MemLp b₁ 2 volume := hf2.indicator (planeDisk_measurable n).compl.nullMeasurableSet
  have hm₂ : MemLp b₂ 2 volume := memLp_indicator_const 2 hS.nullMeasurableSet _ (Or.inr hSf)
  refine ⟨fun y => b₁ y + b₂ y, k, (hfm.indicator (planeDisk_measurable n).compl).add
    (measurable_const.indicator hS), hm₁.add hm₂, ?_, ?_, ?_, ?_, ?_⟩
  · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast le_max_right k₀ (n + 1)
    linarith
  · intro y hy
    have hyn : y ∈ planeDisk n := by
      change y.1 ^ 2 + y.2 ^ 2 ≤ (n : ℝ) ^ 2
      exact hy.trans (pow_le_pow_left₀ hR.le hRn 2)
    simp only [hb₁, hb₂]
    rw [Set.indicator_of_notMem (fun h : y ∈ (planeDisk n)ᶜ => h hyn),
      Set.indicator_of_notMem (fun h : y ∈ planeDisk k \ planeDisk n => h.2 hyn), add_zero]
  · filter_upwards [hae] with y hy h
    have hyk : y ∉ planeDisk k := fun hh => absurd h (not_lt.2 hh)
    have hyn : y ∈ (planeDisk n)ᶜ := fun hh => hyk (planeDisk_mono hnk hh)
    simp only [hb₁, hb₂]
    rw [Set.indicator_of_mem hyn,
      Set.indicator_of_notMem (fun h : y ∈ planeDisk k \ planeDisk n => hyk h.1), add_zero, hy]
  · change ∫ y in planeDisk k, (m y - (b₁ y + b₂ y)) = 0
    have hfk : IntegrableOn f (planeDisk n) volume := by
      have hfin : IsFiniteMeasure (volume.restrict (planeDisk n)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (planeDisk_finite n).lt_top⟩
      exact (hf2.restrict (planeDisk n)).integrable (by norm_num)
    have h1 : ∫ y in planeDisk k, (m y - (b₁ y + b₂ y)) =
        ∫ y in planeDisk k, ((planeDisk n).indicator f y - b₂ y) := by
      refine setIntegral_congr_ae (planeDisk_measurable k) ?_
      filter_upwards [hae] with y hy _
      rw [hy]
      by_cases h : y ∈ planeDisk n
      · simp only [hb₁]
        rw [Set.indicator_of_mem h, Set.indicator_of_notMem (fun hh : y ∈ (planeDisk n)ᶜ => hh h),
          zero_add]
      · simp only [hb₁]
        rw [Set.indicator_of_notMem h, Set.indicator_of_mem (show y ∈ (planeDisk n)ᶜ from h)]
        ring
    have i1 : Integrable ((planeDisk n).indicator f) volume :=
      (integrable_indicator_iff (planeDisk_measurable n)).2 hfk
    have i2 : Integrable b₂ volume :=
      (integrable_indicator_iff hS).2 (integrableOn_const hSf)
    rw [h1, integral_sub i1.integrableOn i2.integrableOn,
      setIntegral_indicator (planeDisk_measurable n), setIntegral_indicator hS,
      Set.inter_eq_self_of_subset_right (planeDisk_mono hnk),
      Set.inter_eq_self_of_subset_right Set.sdiff_subset, setIntegral_const, smul_eq_mul,
      ← hA, ← hF]
    field_simp; ring
  · have hpt : ∀ y, (b₁ y + b₂ y) ^ 2 ≤ 2 * b₁ y ^ 2 + 2 * b₂ y ^ 2 := fun y => by
      nlinarith [sq_nonneg (b₁ y - b₂ y)]
    have e1 : ∫ y, b₁ y ^ 2 = ∫ y in (planeDisk n)ᶜ, f y ^ 2 := by
      rw [← integral_indicator (planeDisk_measurable n).compl]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases h : y ∈ (planeDisk n)ᶜ
      · simp only [hb₁, Set.indicator_of_mem h]
      · simp only [hb₁, Set.indicator_of_notMem h]; norm_num
    have e2 : ∫ y, b₂ y ^ 2 = A * (F / A) ^ 2 := by
      have : (fun y => b₂ y ^ 2) = (planeDisk k \ planeDisk n).indicator fun _ => (F / A) ^ 2 := by
        funext y
        by_cases h : y ∈ planeDisk k \ planeDisk n
        · simp only [hb₂, Set.indicator_of_mem h]
        · simp only [hb₂, Set.indicator_of_notMem h]; norm_num
      rw [this, integral_indicator hS, setIntegral_const, smul_eq_mul]
    calc ∫ y, (b₁ y + b₂ y) ^ 2 ≤ ∫ y, (2 * b₁ y ^ 2 + 2 * b₂ y ^ 2) :=
          integral_mono (hm₁.add hm₂).integrable_sq
            ((hm₁.integrable_sq.const_mul 2).add (hm₂.integrable_sq.const_mul 2)) hpt
      _ = 2 * (∫ y in (planeDisk n)ᶜ, f y ^ 2) + 2 * (A * (F / A) ^ 2) := by
          rw [integral_add (hm₁.integrable_sq.const_mul 2) (hm₂.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul, e1, e2]
      _ ≤ ε := by
          have h3 : A * (F / A) ^ 2 = F ^ 2 / A := by field_simp
          have h4 : F ^ 2 / A ≤ ε / 8 := by
            rw [div_le_iff₀ hA0]
            have h5 : 8 * F ^ 2 / ε * (ε / 8) = F ^ 2 := by field_simp
            nlinarith
          rw [h3]; linarith

end Wake
end

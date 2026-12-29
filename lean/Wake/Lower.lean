-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Region
public import Wake.Geometry
public import Wake.Upper

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l : ℝ}

/-! ### Integrals of periodic functions -/

theorem periodic_int {F : X → ℝ} (hF : ∀ x, F (shift l x) = F x) (j : ℤ) (x : X) :
    F (shift (j * l) x) = F x := by
  have hnat (n : ℕ) (x : X) : F (shift (n * l) x) = F x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
        have : shift ((n + 1 : ℕ) * l) x = shift l (shift (n * l) x) := by
          rw [shift_shift]; congr 1; push_cast; ring
        rw [this, hF, ih]
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · exact_mod_cast hnat n x
  · have h := hnat n (shift (((-(n : ℤ) : ℤ) : ℝ) * l) x)
    rw [shift_shift] at h
    have h0 : (n : ℝ) * l + ((-(n : ℤ) : ℤ) : ℝ) * l = 0 := by push_cast; ring
    rw [h0, shift_zero] at h
    exact h.symm

theorem periodic_box (hl : 0 < l) {F : X → ℝ} (hF : ∀ x, F (shift l x) = F x)
    (hi : IntegrableOn F (box 0 l) volume) (j : ℤ) :
    IntegrableOn F (box (j * l) ((j + 1) * l)) volume ∧
      ∫ x in box (j * l) ((j + 1) * l), F x = ∫ x in box 0 l, F x := by
  have he : Set.EqOn (fun x => F (shift (j * l) x)) F (box 0 l) := fun x _ => periodic_int hF j x
  constructor
  · rw [← (shift_mp (j * l)).integrableOn_comp_preimage (shift_emb _), box_shift j hl]
    exact (integrableOn_congr_fun he (box_measurable _ _)).2 hi
  · rw [← setIntegral_shift (j * l), box_shift j hl, setIntegral_congr_fun (box_measurable _ _) he]

theorem periodic_boxes (hl : 0 < l) {F : X → ℝ} (hF : ∀ x, F (shift l x) = F x)
    (hi : IntegrableOn F (box 0 l) volume) (j : ℤ) (n : ℕ) :
    IntegrableOn F (box (j * l) ((j + (n : ℝ)) * l)) volume ∧
      ∫ x in box (j * l) ((j + (n : ℝ)) * l), F x = n * ∫ x in box 0 l, F x := by
  induction n with
  | zero =>
      have h : box (j * l) ((j + ((0 : ℕ) : ℝ)) * l) = ∅ := by ext x; simp [box]
      rw [h]; simp
  | succ n ih =>
      have hd : Disjoint (box (j * l) ((j + (n : ℝ)) * l))
          (box (((j + n : ℤ) : ℝ) * l) ((((j + n : ℤ) : ℝ) + 1) * l)) := by
        rw [Set.disjoint_left]
        rintro x ⟨_, h⟩ ⟨k, _⟩
        push_cast at k
        exact absurd h (not_lt.2 k)
      have h := periodic_box hl hF hi (j + n)
      rw [box_succ hl]
      refine ⟨ih.1.union h.1, ?_⟩
      rw [setIntegral_union hd (box_measurable _ _) ih.1 h.1, ih.2, h.2]
      push_cast; ring

theorem perGradients_rep {g : PerFlow l} (hg : g ∈ perGradients l) : ∃ f : X → ℝ,
    PeriodicTest l f ∧ ⇑g =ᵐ[volume.restrict (slab 0 l)] grad f := by
  unfold perGradients at hg
  induction hg using Submodule.span_induction with
  | mem g h => exact h
  | zero =>
      refine ⟨0, ⟨contDiff_const, fun _ => rfl, 0, fun _ _ => rfl⟩, ?_⟩
      filter_upwards [Lp.coeFn_zero X 2 (volume.restrict (slab 0 l))] with x hx
      rw [hx]; ext i; simp [grad]
  | add a b _ _ ha hb =>
      obtain ⟨f, hf, hfa⟩ := ha
      obtain ⟨g, hg, hgb⟩ := hb
      obtain ⟨R, hR⟩ := hf.compact
      obtain ⟨S, hS⟩ := hg.compact
      refine ⟨f + g, ⟨hf.smooth.add hg.smooth, fun x => ?_, max R S, fun x hx => ?_⟩, ?_⟩
      · simp only [Pi.add_apply, hf.periodic, hg.periodic]
      · simp only [Pi.add_apply, hR x ((le_max_left _ _).trans_lt hx),
          hS x ((le_max_right _ _).trans_lt hx), add_zero]
      · filter_upwards [Lp.coeFn_add a b, hfa, hgb] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, grad_add hf.smooth hg.smooth]
  | smul c a _ ha =>
      obtain ⟨f, hf, hfa⟩ := ha
      obtain ⟨R, hR⟩ := hf.compact
      refine ⟨c • f, ⟨contDiff_const.smul hf.smooth, fun x => ?_, R, fun x hx => ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, hf.periodic]
      · simp only [Pi.smul_apply, hR x hx, smul_zero]
      · filter_upwards [Lp.coeFn_smul c a, hfa] with x h1 h2
        rw [h1, Pi.smul_apply, h2, grad_smul hf.smooth]

/-! ### A smooth cutoff for the hull -/

theorem smoothTransition_deriv_bound : ∃ K : ℝ, 0 ≤ K ∧
    ∀ s, |deriv Real.smoothTransition s| ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · exact (hK s hs).trans (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition s = 0 := by
      rcases lt_or_ge s 0 with h | h
      · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with t ht
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
        rw [this.deriv_eq]; simp
      · have h1 : 1 < s := by
          by_contra hh; exact hs ⟨h, not_lt.1 hh⟩
        have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h1] with t ht
          exact Real.smoothTransition.one_of_one_le (le_of_lt ht)
        rw [this.deriv_eq]; simp
    rw [h0, abs_zero]; exact le_max_right _ _

/-- One on the inner cells, zero outside the `N` cells. -/
def hullCut (l : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (l⁻¹ * s) - Real.smoothTransition (l⁻¹ * s - ((N : ℝ) - 1))

theorem hullCut_contDiff (l : ℝ) (N : ℕ) : ContDiff ℝ ∞ (hullCut l N) := by
  unfold hullCut
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem hullCut_facts (hl : 0 < l) {K : ℝ} (hK : ∀ s, |deriv Real.smoothTransition s| ≤ K)
    {N : ℕ} (hN : 2 ≤ N) (s : ℝ) :
    |hullCut l N s| ≤ 1 ∧ |deriv (hullCut l N) s| ≤ 2 * (l⁻¹ * K) ∧
      (s ≤ 0 ∨ N * l ≤ s → hullCut l N s = 0) ∧
      (l ≤ s ∧ s ≤ ((N : ℝ) - 1) * l → hullCut l N s = 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hinv : 0 < l⁻¹ := inv_pos.2 hl
  have hmul (c : ℝ) : l⁻¹ * (c * l) = c := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hullCut
    rw [abs_le]
    constructor <;> linarith [Real.smoothTransition.nonneg (l⁻¹ * s),
      Real.smoothTransition.le_one (l⁻¹ * s),
      Real.smoothTransition.nonneg (l⁻¹ * s - ((N : ℝ) - 1)),
      Real.smoothTransition.le_one (l⁻¹ * s - ((N : ℝ) - 1))]
  · have hd (t : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) t).hasDerivAt
    have h1 : HasDerivAt (fun s => l⁻¹ * s) l⁻¹ s := by
      simpa using (hasDerivAt_id s).const_mul l⁻¹
    have h2 := (hd (l⁻¹ * s)).comp s h1
    have h3 := (hd (l⁻¹ * s - ((N : ℝ) - 1))).comp s (h1.sub_const _)
    have h4 : HasDerivAt (hullCut l N) (deriv Real.smoothTransition (l⁻¹ * s) * l⁻¹ -
        deriv Real.smoothTransition (l⁻¹ * s - ((N : ℝ) - 1)) * l⁻¹) s := h2.sub h3
    rw [h4.deriv, ← sub_mul, abs_mul, abs_of_pos hinv]
    have h5 := abs_sub (deriv Real.smoothTransition (l⁻¹ * s))
      (deriv Real.smoothTransition (l⁻¹ * s - ((N : ℝ) - 1)))
    have h6 := hK (l⁻¹ * s)
    have h7 := hK (l⁻¹ * s - ((N : ℝ) - 1))
    calc _ ≤ (K + K) * l⁻¹ := mul_le_mul_of_nonneg_right (h5.trans (add_le_add h6 h7)) hinv.le
      _ = _ := by ring
  · rintro (h | h)
    · unfold hullCut
      have h1 : l⁻¹ * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hinv.le h
      rw [Real.smoothTransition.zero_of_nonpos h1,
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    · unfold hullCut
      have h1 : (N : ℝ) ≤ l⁻¹ * s := by
        rw [← hmul N]; exact mul_le_mul_of_nonneg_left h hinv.le
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rintro ⟨h1, h2⟩
    unfold hullCut
    have h3 : 1 ≤ l⁻¹ * s := by
      rw [← hmul 1, one_mul]; exact mul_le_mul_of_nonneg_left h1 hinv.le
    have h4 : l⁻¹ * s ≤ (N : ℝ) - 1 := by
      rw [← hmul ((N : ℝ) - 1)]; exact mul_le_mul_of_nonneg_left h2 hinv.le
    rw [Real.smoothTransition.one_of_one_le h3, Real.smoothTransition.zero_of_nonpos (by linarith),
      sub_zero]

/-! ### Dirichlet's principle for a region -/

open Classical in
/-- Any test function gives a lower bound for the energy of the field of a motion. -/
theorem dirichlet_bound (D : Region) (q : Fin 4 → ℝ) {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    Integrable (D.set.piecewise (fun x => ‖motion q x‖ ^ 2 - 2 * ⟪motion q x, grad ψ x⟫_ℝ)
        fun x => -‖grad ψ x‖ ^ 2) volume ∧
      ∫ x, D.set.piecewise (fun x => ‖motion q x‖ ^ 2 - 2 * ⟪motion q x, grad ψ x⟫_ℝ)
        (fun x => -‖grad ψ x‖ ^ 2) x ≤ ‖motionField D q‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := motionField_facts D q
  set u := motionField D q
  have hg := grad_memLp hψ hc
  have hDm := D.isOpen.measurableSet
  have hin : MemLp (D.set.indicator (motion q)) 2 (volume : Measure X) := by
    refine ((Lp.memLp u).indicator hDm.nullMeasurableSet).ae_eq ?_
    have h3' : ∀ᵐ x ∂(volume : Measure X), x ∈ D.set → u x = motion q x := h3
    filter_upwards [h3'] with x hx
    by_cases h : x ∈ D.set
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hx h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have hiu : Integrable (fun x => ‖u x‖ ^ 2) (volume : Measure X) :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  have hiug := integrable_inner_of_memLp (Lp.memLp u) hg
  have himg := integrable_inner_of_memLp hin hg
  have himm : Integrable (fun x => ‖D.set.indicator (motion q) x‖ ^ 2) (volume : Measure X) :=
    hin.integrable_norm_pow (by norm_num)
  have hgg : Integrable (fun x => ‖grad ψ x‖ ^ 2) (volume : Measure X) :=
    hg.integrable_norm_pow (by norm_num)
  have hpt : ∀ x, D.set.piecewise (fun x => ‖motion q x‖ ^ 2 - 2 * ⟪motion q x, grad ψ x⟫_ℝ)
      (fun x => -‖grad ψ x‖ ^ 2) x = ‖D.set.indicator (motion q) x‖ ^ 2 -
        2 * ⟪D.set.indicator (motion q) x, grad ψ x⟫_ℝ -
          D.setᶜ.indicator (fun x => ‖grad ψ x‖ ^ 2) x := by
    intro x
    by_cases h : x ∈ D.set
    · rw [Set.piecewise_eq_of_mem _ _ _ h, Set.indicator_of_mem h,
        Set.indicator_of_notMem (fun hh : x ∈ D.setᶜ => hh h), sub_zero]
    · rw [Set.piecewise_eq_of_notMem _ _ _ h, Set.indicator_of_notMem h,
        Set.indicator_of_mem (show x ∈ D.setᶜ from h)]
      simp
  have hint : Integrable (D.set.piecewise
      (fun x => ‖motion q x‖ ^ 2 - 2 * ⟪motion q x, grad ψ x⟫_ℝ)
      fun x => -‖grad ψ x‖ ^ 2) volume := by
    refine ((himm.sub (himg.const_mul 2)).sub (hgg.indicator hDm.compl)).congr
      (Eventually.of_forall fun x => ?_)
    rw [hpt]; rfl
  refine ⟨hint, ?_⟩
  -- the pairing of the field with the gradient vanishes
  have hz : ∫ x, ⟪u x, grad ψ x⟫_ℝ = 0 := mem_sol_iff.1 h1 ψ hψ hc
  have hle : ∀ᵐ x ∂(volume : Measure X), D.set.piecewise
      (fun x => ‖motion q x‖ ^ 2 - 2 * ⟪motion q x, grad ψ x⟫_ℝ)
      (fun x => -‖grad ψ x‖ ^ 2) x ≤ ‖u x‖ ^ 2 - 2 * ⟪u x, grad ψ x⟫_ℝ := by
    have h3' : ∀ᵐ x ∂(volume : Measure X), x ∈ D.set → u x = motion q x := h3
    filter_upwards [h3'] with x hx
    by_cases h : x ∈ D.set
    · rw [Set.piecewise_eq_of_mem _ _ _ h, hx h]
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]
      have := norm_sub_sq_real (u x) (grad ψ x)
      nlinarith [sq_nonneg ‖u x - grad ψ x‖]
  calc _ ≤ ∫ x, (‖u x‖ ^ 2 - 2 * ⟪u x, grad ψ x⟫_ℝ) :=
        integral_mono_ae hint (hiu.sub (hiug.const_mul 2)) hle
    _ = ‖u‖ ^ 2 := by
        rw [integral_sub hiu (hiug.const_mul 2), integral_const_mul, hz, mul_zero, sub_zero,
          sq_integral]

end Wake
end

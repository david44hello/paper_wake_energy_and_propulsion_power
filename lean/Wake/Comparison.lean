-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Isolated
public import Wake.TheoremSix

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### Fields as limits of projections -/

theorem outer_sup (D : Region) : D.outer = (gradients ⊔ vanish D.setᶜ)ᗮ := by
  rw [← Submodule.inf_orthogonal, vanish_dual D.isOpen.measurableSet]; rfl

theorem project_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : Submodule ℝ H} [W.HasOrthogonalProjection] {a : H} (ha : a ∈ Wᗮ) (b : H) :
    W.starProjection (a + b) = W.starProjection b := by
  rw [map_add, (Submodule.starProjection_apply_eq_zero_iff W).2 ha, zero_add]

/-- The field of a region is a limit of projections of fields supported in the region. -/
theorem isolated_limit (D : Region) (q : Fin 4 → ℝ) : ∃ b : ℕ → Flow,
    (∀ n, b n ∈ vanish D.setᶜ) ∧
      Tendsto (fun n => sol.starProjection (b n)) atTop (𝓝 (motionField D q)) := by
  obtain ⟨h1, h2, -⟩ := motionField_facts D q
  rw [outer_sup, Submodule.orthogonal_orthogonal_eq_closure] at h2
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 h2
  have hx' (n : ℕ) : ∃ a ∈ gradients, ∃ b ∈ vanish D.setᶜ, a + b = x n :=
    Submodule.mem_sup.1 (hx n)
  choose a ha b hb hab using hx'
  refine ⟨b, hb, ?_⟩
  have h3 := (sol.starProjection.continuous.tendsto (motionField D q)).comp hlim
  rw [Submodule.starProjection_eq_self_iff.2 h1] at h3
  refine h3.congr fun n => ?_
  have h4 : a n ∈ solᗮ := Submodule.le_orthogonal_orthogonal _ (ha n)
  rw [Function.comp_apply, ← hab n, project_sum h4]

/-- The field of a cell is a limit of projections of fields supported in the cell. -/
theorem periodic_limit (C : Cell) (q : Fin 4 → ℝ) : ∃ b : ℕ → PerFlow C.length,
    (∀ n, b n ∈ perVanish C.length C.liftᶜ) ∧
      Tendsto (fun n => (perSol C.length).starProjection (b n)) atTop
        (𝓝 (synth C.field q)) := by
  have hF := C.synth_isField q
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hF.gradient
  have hx' (n : ℕ) : ∃ a ∈ perGradients C.length, ∃ b ∈ perVanish C.length C.liftᶜ,
      a + b = x n := Submodule.mem_sup.1 (hx n)
  choose a ha b hb hab using hx'
  refine ⟨b, hb, ?_⟩
  have h3 := ((perSol C.length).starProjection.continuous.tendsto (synth C.field q)).comp hlim
  rw [Submodule.starProjection_eq_self_iff.2 hF.solenoidal] at h3
  refine h3.congr fun n => ?_
  have h4 : a n ∈ (perSol C.length)ᗮ := Submodule.le_orthogonal_orthogonal _ (ha n)
  rw [Function.comp_apply, ← hab n, project_sum h4]

/-! ### Comparison of a cell with a single body -/

/-- Both fields equal the rigid motion on the body, so they agree on sources in the body. -/
theorem source_pairing (C : Cell) (E : Region) (hE : E.set = C.cell) (q : Fin 4 → ℝ) {b : Flow}
    (hb : b ∈ vanish E.setᶜ) :
    ⟪motionField E q, b⟫_ℝ = ⟪synth C.field q, cut (slab 0 C.length) b⟫_ℝ := by
  have hb' : ∀ᵐ x ∂(volume : Measure X), x ∈ E.setᶜ → b x = 0 := hb
  have hU : ∀ᵐ x ∂(volume : Measure X), x ∈ E.set → motionField E q x = motion q x :=
    (motionField_facts E q).2.2
  have hW := (C.synth_isField q).interior
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x, ⟪motionField E q x, b x⟫_ℝ =
      ∫ x in slab 0 C.length, ⟪motionField E q x, b x⟫_ℝ := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [hb'] with x hx h
    rw [hx (fun hh => h (by rw [hE] at hh; exact hh.2)), inner_zero_right]
  refine h1.trans ?_
  apply integral_congr_ae
  filter_upwards [cut_rep (slab 0 C.length) b, ae_restrict_of_ae hb', ae_restrict_of_ae hU, hW,
    ae_restrict_mem (slab_measurable 0 C.length)] with x h2 h3 h4 h5 h6
  rw [h2]
  by_cases hx : x ∈ E.set
  · have hxl : x ∈ C.lift := by rw [hE] at hx; exact hx.1
    rw [h4 hx, h5 hxl]
  · rw [h3 hx, inner_zero_right, inner_zero_right]

/-- A field on one period, extended by zero. -/
theorem exists_extension {l : ℝ} (c : PerFlow l) : ∃ b : Flow, cut (slab 0 l) b = c ∧
    ∀ᵐ x ∂(volume : Measure X), x ∉ slab 0 l → b x = 0 := by
  have hm := slab_measurable 0 l
  have h1 : MemLp ((slab 0 l).indicator c) 2 (volume : Measure X) :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (Lp.memLp c)
  refine ⟨h1.toLp _, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [cut_rep (slab 0 l) (h1.toLp _), ae_restrict_of_ae h1.coeFn_toLp,
      ae_restrict_mem hm] with x a b d
    rw [a, b, Set.indicator_of_mem d]
  · filter_upwards [h1.coeFn_toLp] with x hx h
    rw [hx, Set.indicator_of_notMem h]

/-- For a body that is small compared with the period, the energy of the periodic field and the
energy of the field of the single body differ by a factor `1 + O((r / l)³)`. -/
theorem isolated_comparison : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (C : Cell) (E : Region) (r : ℝ), 0 < r →
    8 * r ≤ C.length → E.set = C.cell → C.cell ⊆ Metric.ball (middle C.length) r →
    ∀ q : Fin 4 → ℝ,
      ‖motionField E q‖ ^ 2 ≤ (1 + C₀ * (r / C.length) ^ 3) * ‖synth C.field q‖ ^ 2 ∧
      (1 - C₀ * (r / C.length) ^ 3) * ‖synth C.field q‖ ^ 2 ≤ ‖motionField E q‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hcomp⟩ := projection_comparison
  refine ⟨C₀, hC₀, fun C E r hr hrl hE hball q => ?_⟩
  set δ := C₀ * (r / C.length) ^ 3 with hδ
  have hδ0 : 0 ≤ δ := by have := C.length_pos; positivity
  set U := motionField E q with hU
  set W := synth C.field q with hW
  have hUs : U ∈ sol := (motionField_facts E q).1
  have hWs : W ∈ perSol C.length := (C.synth_isField q).solenoidal
  have hu0 : 0 ≤ ‖U‖ ^ 2 := sq_nonneg _
  have hw0 : 0 ≤ ‖W‖ ^ 2 := sq_nonneg _
  have hsupp {b : Flow} (hb : b ∈ vanish E.setᶜ) :
      ∀ᵐ x ∂(volume : Measure X), x ∉ Metric.ball (middle C.length) r → b x = 0 := by
    have hb' : ∀ᵐ x ∂(volume : Measure X), x ∈ E.setᶜ → b x = 0 := hb
    filter_upwards [hb'] with x hx h
    exact hx fun hh => h (hball (by rwa [← hE]))
  constructor
  · obtain ⟨b, hb, hlim⟩ := isolated_limit E q
    have h1 : Tendsto (fun n => ⟪U, sol.starProjection (b n)⟫_ℝ ^ 2) atTop (𝓝 (⟪U, U⟫_ℝ ^ 2)) :=
      (tendsto_const_nhds.inner hlim).pow 2
    have h2 : Tendsto (fun n => ‖W‖ ^ 2 * ((1 + δ) * ‖sol.starProjection (b n)‖ ^ 2)) atTop
        (𝓝 (‖W‖ ^ 2 * ((1 + δ) * ‖U‖ ^ 2))) := ((hlim.norm.pow 2).const_mul _).const_mul _
    have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n => by
      rw [← inner_project hUs, source_pairing C E hE q (hb n), inner_project hWs, ← sq_abs]
      have h4 := (abs_le.1 (hcomp C.length r hr hrl (b n) (hsupp (hb n)))).2
      calc _ ≤ (‖W‖ * ‖(perSol C.length).starProjection (cut (slab 0 C.length) (b n))‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ = ‖W‖ ^ 2 * ‖(perSol C.length).starProjection (cut (slab 0 C.length) (b n))‖ ^ 2 :=
            mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← hδ] at h4; linarith) hw0
    rw [real_inner_self_eq_norm_sq] at h3
    rcases hu0.eq_or_lt with h | h
    · rw [← h]; positivity
    · refine le_of_mul_le_mul_right (le_trans (le_of_eq (sq (‖U‖ ^ 2)).symm)
        (h3.trans (le_of_eq ?_))) h
      ring
  · by_cases hδ1 : 1 - δ ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hδ1 hw0).trans hu0
    rw [not_le] at hδ1
    obtain ⟨c, hc, hlim⟩ := periodic_limit C q
    choose b hbc hbs using fun n => exists_extension (c n)
    have hbv (n : ℕ) : b n ∈ vanish E.setᶜ := by
      have hcn : ∀ᵐ x ∂(volume : Measure X).restrict (slab 0 C.length),
          x ∈ C.liftᶜ → c n x = 0 := hc n
      have h5 := cut_rep (slab 0 C.length) (b n)
      rw [hbc n] at h5
      have h6 := (ae_restrict_iff' (slab_measurable 0 C.length)).1 (h5.and hcn)
      change ∀ᵐ x ∂(volume : Measure X), x ∈ E.setᶜ → b n x = 0
      filter_upwards [h6, hbs n] with x h7 h8 hx
      by_cases hxs : x ∈ slab 0 C.length
      · obtain ⟨h9, h10⟩ := h7 hxs
        rw [← h9]
        refine h10 fun hl => hx ?_
        rw [hE]; exact ⟨hl, hxs⟩
      · exact h8 hxs
    have h1 : Tendsto (fun n => (1 - δ) * ⟪W, (perSol C.length).starProjection (c n)⟫_ℝ ^ 2) atTop
        (𝓝 ((1 - δ) * ⟪W, W⟫_ℝ ^ 2)) := ((tendsto_const_nhds.inner hlim).pow 2).const_mul _
    have h2 : Tendsto (fun n => ‖U‖ ^ 2 * ‖(perSol C.length).starProjection (c n)‖ ^ 2) atTop
        (𝓝 (‖U‖ ^ 2 * ‖W‖ ^ 2)) := (hlim.norm.pow 2).const_mul _
    have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n => by
      have h4 := (abs_le.1 (hcomp C.length r hr hrl (b n) (hsupp (hbv n)))).1
      rw [hbc n, ← hδ] at h4
      rw [← inner_project hWs, ← hbc n, ← source_pairing C E hE q (hbv n), inner_project hUs, hbc n,
        ← sq_abs]
      calc _ ≤ (1 - δ) * (‖U‖ * ‖sol.starProjection (b n)‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2) hδ1.le
        _ = ‖U‖ ^ 2 * ((1 - δ) * ‖sol.starProjection (b n)‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hu0
    rw [real_inner_self_eq_norm_sq] at h3
    rcases hw0.eq_or_lt with h | h
    · rw [← h, mul_zero]; exact hu0
    · refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h3) h
      ring

end Wake
end

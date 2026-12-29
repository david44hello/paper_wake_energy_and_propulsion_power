-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Pairing
public import Wake.PeriodicDense

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l : ℝ}

/-! ### The periodic and the isolated projection -/

/-- The center of the first period. -/
def middle (l : ℝ) : X := (l / 2) • unitVec 0

theorem middle_ball {x : X} (hx : x ∈ Metric.ball (middle l) (l / 2)) : x ∈ slab 0 l := by
  rw [mem_ball_iff_norm] at hx
  have h1 : |(x - middle l) 0| ≤ ‖x - middle l‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0
  have h2 : (x - middle l) 0 = x 0 - l / 2 := by simp [middle, unitVec]
  rw [h2] at h1
  obtain ⟨h3, h4⟩ := abs_lt.1 (h1.trans_lt hx)
  exact ⟨by linarith, by linarith⟩

/-- The field of a source and its periodic copies, without the source itself. -/
def remainder (l : ℝ) (k : Flow) (x : X) : X :=
  perExt l ((perSol l).starProjection (cut (slab 0 l) k)) x - sol.starProjection k x

/-- Pairing of a periodic field with a field that lives in the first period. -/
theorem perExt_pair (hl : 0 < l) (u : PerFlow l) {k : Flow}
    (hk : ∀ᵐ x ∂(volume : Measure X), x ∉ slab 0 l → k x = 0) :
    Integrable (fun x => ⟪perExt l u x, k x⟫_ℝ) volume ∧
      ∫ x, ⟪perExt l u x, k x⟫_ℝ = ⟪u, cut (slab 0 l) k⟫_ℝ := by
  have hm := slab_measurable 0 l
  have hi : IntegrableOn (fun x => ⟪u x, k x⟫_ℝ) (slab 0 l) volume :=
    integrable_inner_of_memLp (Lp.memLp u) ((Lp.memLp k).restrict _)
  have he : (fun x => ⟪perExt l u x, k x⟫_ℝ) =ᵐ[volume]
      (slab 0 l).indicator fun x => ⟪u x, k x⟫_ℝ := by
    filter_upwards [hk] with x hx
    by_cases h : x ∈ slab 0 l
    · rw [Set.indicator_of_mem h, perExt_box hl _ ⟨h.1.le, h.2⟩]
    · rw [Set.indicator_of_notMem h, hx h, inner_zero_right]
  refine ⟨((integrable_indicator_iff hm).2 hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_indicator hm, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cut_rep (slab 0 l) k] with x hx
  rw [hx]

theorem slab_of_ball {k : Flow} {r : ℝ} (hr : r ≤ l / 2)
    (hk : ∀ᵐ x ∂(volume : Measure X), x ∉ Metric.ball (middle l) r → k x = 0) :
    ∀ᵐ x ∂(volume : Measure X), x ∉ slab 0 l → k x = 0 := by
  filter_upwards [hk] with x hx h
  exact hx fun hb => h (middle_ball (Metric.ball_subset_ball hr hb))

/-- Pairing with an element of a subspace sees only the projection. -/
theorem inner_project {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : Submodule ℝ H} [W.HasOrthogonalProjection] {a : H} (ha : a ∈ W) (b : H) :
    ⟪a, b⟫_ℝ = ⟪a, W.starProjection b⟫_ℝ := by
  have h := Submodule.inner_right_of_mem_orthogonal ha (W.sub_starProjection_mem_orthogonal b)
  rw [inner_sub_right, sub_eq_zero] at h
  exact h

/-- The remainder paired with a field in the first period. -/
theorem remainder_pair (hl : 0 < l) (f : Flow) {k : Flow}
    (hk : ∀ᵐ x ∂(volume : Measure X), x ∉ slab 0 l → k x = 0) :
    ∫ x, ⟪remainder l f x, k x⟫_ℝ =
      ⟪(perSol l).starProjection (cut (slab 0 l) f),
        (perSol l).starProjection (cut (slab 0 l) k)⟫_ℝ -
        ⟪sol.starProjection f, sol.starProjection k⟫_ℝ := by
  obtain ⟨h1, h2⟩ := perExt_pair hl ((perSol l).starProjection (cut (slab 0 l) f)) hk
  have h3 : Integrable (fun x => ⟪sol.starProjection f x, k x⟫_ℝ) (volume : Measure X) :=
    integrable_inner_of_memLp (Lp.memLp _) (Lp.memLp k)
  have h4 : ∫ x, ⟪remainder l f x, k x⟫_ℝ = (∫ x, ⟪perExt l ((perSol l).starProjection
      (cut (slab 0 l) f)) x, k x⟫_ℝ) - ∫ x, ⟪sol.starProjection f x, k x⟫_ℝ := by
    rw [← integral_sub h1 h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [remainder, inner_sub_left]
  have h5 : ∫ x, ⟪sol.starProjection f x, k x⟫_ℝ = ⟪sol.starProjection f, k⟫_ℝ := by
    rw [L2.inner_def]
  rw [h4, h2, h5, inner_project ((perSol l).starProjection_apply_mem _),
    inner_project (sol.starProjection_apply_mem _)]

theorem remainder_symm (hl : 0 < l) {f k : Flow}
    (hf : ∀ᵐ x ∂(volume : Measure X), x ∉ slab 0 l → f x = 0)
    (hk : ∀ᵐ x ∂(volume : Measure X), x ∉ slab 0 l → k x = 0) :
    ∫ x, ⟪remainder l f x, k x⟫_ℝ = ∫ x, ⟪remainder l k x, f x⟫_ℝ := by
  rw [remainder_pair hl f hk, remainder_pair hl k hf, real_inner_comm,
    real_inner_comm (sol.starProjection k)]

theorem perExt_locally (hl : 0 < l) (u : PerFlow l) :
    LocallyIntegrable (perExt l u) (volume : Measure X) := by
  intro x
  refine ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds (by simp), ?_⟩
  have hsub : Metric.ball (0 : X) (‖x‖ + 1) ⊆ box (-(‖x‖ + 1)) (‖x‖ + 1) := fun y hy => by
    rw [mem_ball_zero_iff] at hy
    have h1 : |y 0| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0
    obtain ⟨h2, h3⟩ := abs_lt.1 (h1.trans_lt hy)
    exact ⟨h2.le, h3⟩
  have : IsFiniteMeasure ((volume : Measure X).restrict (Metric.ball 0 (‖x‖ + 1))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm : MemLp (perExt l u) 2 ((volume : Measure X).restrict (Metric.ball 0 (‖x‖ + 1))) :=
    (perExt_memLp hl u _ _).mono_measure (Measure.restrict_mono hsub le_rfl)
  exact hm.integrable (by norm_num)

theorem remainder_locally (hl : 0 < l) (k : Flow) :
    LocallyIntegrable (remainder l k) (volume : Measure X) :=
  (perExt_locally hl _).sub ((Lp.memLp _).locallyIntegrable (by norm_num))

/-- Near the source the remainder is harmonic. -/
theorem remainder_harmonic (hl : 0 < l) (k : Flow) :
    WeakHarmonic (remainder l k) (Metric.ball (middle l) (l / 2)) := by
  set u := (perSol l).starProjection (cut (slab 0 l) k) with hu
  set w := sol.starProjection k with hw
  have hus : u ∈ perSol l := (perSol l).starProjection_apply_mem _
  have hws : w ∈ sol := sol.starProjection_apply_mem _
  constructor
  · intro A hA hAc hAt
    have hg := curl_test hA hAc
    set g := Vortex.curl A with hgd
    have hzero : ∀ x, x ∉ slab 0 l → g x = 0 := by
      intro x hx
      by_contra h
      refine hx (middle_ball (hAt ?_))
      by_contra hh
      exact h (by simp [hgd, Vortex.curl, fderiv_of_notMem_tsupport ℝ hh, cross])
    have hgm := hg.memLp
    set G : Flow := hgm.toLp g with hG
    have hGs : ∀ᵐ x ∂(volume : Measure X), x ∉ slab 0 l → G x = 0 := by
      filter_upwards [hgm.coeFn_toLp] with x hx h
      rw [hx, hzero x h]
    have hGsol : G ∈ sol := toLp_mem_sol hgm fun φ hφ _ => hg.inner_grad hφ
    have hGper : cut (slab 0 l) G ∈ perSol l := by
      refine sums_le hl ⟨g, hg, ?_⟩
      filter_upwards [cut_rep (slab 0 l) G, ae_restrict_of_ae hgm.coeFn_toLp,
        ae_restrict_mem (slab_measurable 0 l)] with x h1 h2 h3
      rw [h1, h2, perSum, tsum_eq_single 0]
      · simp
      · intro j hj
        refine hzero _ fun h => ?_
        have h4 := h.1
        have h5 := h.2
        rw [shift_zero_coord] at h4 h5
        rcases lt_or_gt_of_ne hj with h6 | h6
        · have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
          nlinarith [h3.2]
        · have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
          nlinarith [h3.1]
    have h1 := remainder_pair hl k hGs
    have h2 : (perSol l).starProjection (cut (slab 0 l) G) = cut (slab 0 l) G :=
      Submodule.starProjection_eq_self_iff.2 hGper
    have h3 : sol.starProjection G = G := Submodule.starProjection_eq_self_iff.2 hGsol
    rw [h2, h3, ← hu, ← hw] at h1
    have h4 : ⟪u, cut (slab 0 l) G⟫_ℝ = ⟪cut (slab 0 l) k, cut (slab 0 l) G⟫_ℝ := by
      have := Submodule.inner_left_of_mem_orthogonal hGper
        ((perSol l).sub_starProjection_mem_orthogonal (cut (slab 0 l) k))
      rw [inner_sub_left, sub_eq_zero] at this
      exact this.symm
    have h5 : ⟪w, G⟫_ℝ = ⟪k, G⟫_ℝ := by
      have := Submodule.inner_left_of_mem_orthogonal hGsol
        (sol.sub_starProjection_mem_orthogonal k)
      rw [inner_sub_left, sub_eq_zero] at this
      exact this.symm
    have h6 : ⟪cut (slab 0 l) k, cut (slab 0 l) G⟫_ℝ = ⟪k, G⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      have e1 : ∫ x in slab 0 l, ⟪cut (slab 0 l) k x, cut (slab 0 l) G x⟫_ℝ =
          ∫ x in slab 0 l, ⟪k x, G x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [cut_rep (slab 0 l) k, cut_rep (slab 0 l) G] with x a b
        rw [a, b]
      refine e1.trans ?_
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      filter_upwards [hGs] with x hx h
      rw [hx h, inner_zero_right]
    rw [h4, h5, h6, sub_self] at h1
    rw [← h1]
    apply integral_congr_ae
    filter_upwards [hgm.coeFn_toLp] with x hx
    rw [hx]
  · intro φ hφ hφc _
    have hgm := grad_memLp hφ hφc
    have h1 := per_solenoidal hl hus hφ hφc
    have h2 := mem_sol_iff.1 hws φ hφ hφc
    have i1 := perExt_integrable hl u hgm (grad_compact hφc)
    have i2 : Integrable (fun x => ⟪w x, grad φ x⟫_ℝ) (volume : Measure X) :=
      integrable_inner_of_memLp (Lp.memLp w) hgm
    have h3 : ∫ x, ⟪remainder l k x, grad φ x⟫_ℝ =
        (∫ x, ⟪perExt l u x, grad φ x⟫_ℝ) - ∫ x, ⟪w x, grad φ x⟫_ℝ := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [remainder, inner_sub_left]
      rfl
    rw [h3, h1, h2, sub_self]

/-- The remainder near the source has at most a fixed multiple of the energy of the source. -/
theorem remainder_energy (hl : 0 < l) (k : Flow) :
    MemLp (remainder l k) 2 ((volume : Measure X).restrict (Metric.ball (middle l) (l / 2))) ∧
      ∫ x in Metric.ball (middle l) (l / 2), ‖remainder l k x‖ ^ 2 ≤ 4 * ‖k‖ ^ 2 := by
  set u := (perSol l).starProjection (cut (slab 0 l) k) with hu
  set w := sol.starProjection k with hw
  set S := Metric.ball (middle l) (l / 2) with hS
  have hSbox : S ⊆ box 0 l := fun x hx => ⟨(middle_ball hx).1.le, (middle_ball hx).2⟩
  have hm1 : MemLp (perExt l u) 2 ((volume : Measure X).restrict S) :=
    (perExt_memLp hl u 0 l).mono_measure (Measure.restrict_mono hSbox le_rfl)
  have hm2 : MemLp w 2 ((volume : Measure X).restrict S) := (Lp.memLp w).restrict S
  have hm : MemLp (remainder l k) 2 ((volume : Measure X).restrict S) := hm1.sub hm2
  refine ⟨hm, ?_⟩
  have i1 : IntegrableOn (fun x => ‖perExt l u x‖ ^ 2) S volume :=
    hm1.integrable_norm_pow (by norm_num)
  have i2 : IntegrableOn (fun x => ‖w x‖ ^ 2) S volume := hm2.integrable_norm_pow (by norm_num)
  have h1 : ∫ x in S, ‖perExt l u x‖ ^ 2 ≤ ‖k‖ ^ 2 := by
    have hbox := perExt_box_sq hl u 0
    have hb : box (((0 : ℤ) : ℝ) * l) ((((0 : ℤ) : ℝ) + 1) * l) = box 0 l := by simp
    rw [hb] at hbox
    refine (setIntegral_mono_set hbox.1 (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall hSbox)).trans ?_
    rw [hbox.2]
    refine pow_le_pow_left₀ (norm_nonneg _) (((perSol l).norm_starProjection_apply_le _).trans ?_) 2
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [cut_norm_sq, sq_integral]
    exact setIntegral_le_integral ((Lp.memLp k).integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun x => sq_nonneg _)
  have h2 : ∫ x in S, ‖w x‖ ^ 2 ≤ ‖k‖ ^ 2 := by
    calc _ ≤ ‖w‖ ^ 2 := by
          rw [sq_integral]
          exact setIntegral_le_integral ((Lp.memLp w).integrable_norm_pow (by norm_num))
            (Eventually.of_forall fun x => sq_nonneg _)
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (sol.norm_starProjection_apply_le _) 2
  calc ∫ x in S, ‖remainder l k x‖ ^ 2 ≤
        ∫ x in S, (2 * ‖perExt l u x‖ ^ 2 + 2 * ‖w x‖ ^ 2) := by
        refine integral_mono (hm.integrable_norm_pow (by norm_num))
          ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
        have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (perExt l u x) (w x)) 2
        change ‖perExt l u x - w x‖ ^ 2 ≤ _
        nlinarith [sq_nonneg (‖perExt l u x‖ - ‖w x‖)]
    _ = 2 * (∫ x in S, ‖perExt l u x‖ ^ 2) + 2 * ∫ x in S, ‖w x‖ ^ 2 := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

/-- For a source that is small compared with the period, the periodic projection has almost the
energy of the isolated one. -/
theorem projection_comparison : ∃ C : ℝ, 0 ≤ C ∧ ∀ (l r : ℝ), 0 < r → 8 * r ≤ l → ∀ f : Flow,
    (∀ᵐ x ∂(volume : Measure X), x ∉ Metric.ball (middle l) r → f x = 0) →
    |‖(perSol l).starProjection (cut (slab 0 l) f)‖ ^ 2 - ‖sol.starProjection f‖ ^ 2| ≤
      C * (r / l) ^ 3 * ‖sol.starProjection f‖ ^ 2 := by
  obtain ⟨C, hC, hpair⟩ := harmonic_pairing
  refine ⟨16 * C, by positivity, fun l r hr hrl f hf => ?_⟩
  have hl : 0 < l := by linarith
  have hfs := slab_of_ball (by linarith : r ≤ l / 2) hf
  set S := Metric.ball (middle l) (l / 2) with hS
  have hSm : MeasurableSet S := Metric.isOpen_ball.measurableSet
  obtain ⟨hDm, -⟩ := remainder_energy hl f
  set a := ‖sol.starProjection f‖ ^ 2 with ha
  have ha0 : 0 ≤ a := sq_nonneg _
  set q := C * (r / (l / 2)) ^ 3 with hq
  have hq0 : 0 ≤ q := by positivity
  -- the remainder, cut to the ball
  have hkm : MemLp (S.indicator (remainder l f)) 2 (volume : Measure X) :=
    (memLp_indicator_iff_restrict hSm.nullMeasurableSet).2 hDm
  set k : Flow := hkm.toLp _ with hk
  have hkS : ∀ᵐ x ∂(volume : Measure X), x ∉ S → k x = 0 := by
    filter_upwards [hkm.coeFn_toLp] with x hx h
    rw [hx, Set.indicator_of_notMem h]
  have hks := slab_of_ball le_rfl hkS
  set N := ∫ x in S, ‖remainder l f x‖ ^ 2 with hN
  have hN0 : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
  have hkN : ‖k‖ ^ 2 = N := by
    rw [sq_integral, hN, ← integral_indicator hSm]
    apply integral_congr_ae
    filter_upwards [hkm.coeFn_toLp] with x hx
    rw [hx]
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero]; norm_num
  have hself : ∫ x, ⟪remainder l f x, k x⟫_ℝ = N := by
    rw [hN, ← integral_indicator hSm]
    apply integral_congr_ae
    filter_upwards [hkm.coeFn_toLp] with x hx
    rw [hx]
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, real_inner_self_eq_norm_sq]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, inner_zero_right]
  -- first use: the energy of the remainder
  have h1 := hpair (middle l) r (l / 2) hr (by linarith) (remainder l k) (remainder_locally hl k)
    (remainder_energy hl k).1 (remainder_harmonic hl k) f hf
  rw [← remainder_symm hl hfs hks, hself, ← hq, ← ha] at h1
  have h2 : N ^ 2 ≤ 4 * q * a * N := by
    refine h1.trans ?_
    have h3 := (remainder_energy hl k).2
    rw [hkN] at h3
    calc q * (∫ x in S, ‖remainder l k x‖ ^ 2) * a ≤ q * (4 * N) * a := by gcongr
      _ = _ := by ring
  have h4 : N ≤ 4 * q * a := by
    rcases hN0.eq_or_lt with h | h
    · rw [← h]; positivity
    · rw [sq] at h2; exact le_of_mul_le_mul_right h2 h
  -- second use: the pairing with the source itself
  have h5 := hpair (middle l) r (l / 2) hr (by linarith) (remainder l f) (remainder_locally hl f)
    hDm (remainder_harmonic hl f) f hf
  rw [remainder_pair hl f hfs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← hq,
    ← ha] at h5
  have h6 : (‖(perSol l).starProjection (cut (slab 0 l) f)‖ ^ 2 - a) ^ 2 ≤ (2 * q * a) ^ 2 := by
    refine h5.trans ?_
    calc q * N * a ≤ q * (4 * q * a) * a := by gcongr
      _ = _ := by ring
  have h7 := abs_le_of_sq_le_sq h6 (by positivity)
  refine h7.trans (le_of_eq ?_)
  rw [hq]
  field_simp
  ring

end Wake
end

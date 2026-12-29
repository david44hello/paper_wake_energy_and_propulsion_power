-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Lower

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l : ℝ}

theorem perTest_value_memLp {f : X → ℝ} (hf : PeriodicTest l f) :
    MemLp f 2 ((volume : Measure X).restrict (slab 0 l)) := by
  obtain ⟨R, hR⟩ := hf.compact
  have hfc := hf.smooth.continuous
  set K : Set X := nearPart (l + 1) (√(max R 0)) with hK
  have hKb : Bornology.IsBounded K := nearPart_bounded _ _
  have hKm : MeasurableSet K := nearPart_measurable _ _
  have h1 : MemLp (K.indicator f) 2 (volume : Measure X) := by
    rw [memLp_indicator_iff_restrict hKm.nullMeasurableSet,
      memLp_two_iff_integrable_sq_norm hfc.aestronglyMeasurable]
    exact ((hfc.norm.pow 2).continuousOn.integrableOn_compact hKb.isCompact_closure).mono_set
      subset_closure
  refine (h1.restrict (slab 0 l)).ae_eq ?_
  filter_upwards [ae_restrict_mem (slab_measurable 0 l)] with x hx
  by_cases h : x ∈ K
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    refine (hR x ?_).symm
    by_contra hh
    apply h
    refine ⟨⟨hx.1.le, by linarith [hx.2]⟩, ?_⟩
    change rsq x ≤ √(max R 0) ^ 2
    rw [Real.sq_sqrt (le_max_right _ _)]
    exact (not_lt.1 hh).trans (le_max_left _ _)

theorem grad_periodic {f : X → ℝ} (hf : PeriodicTest l f) (x : X) :
    grad f (shift l x) = grad f x := by
  rw [← grad_comp_shift]
  congr 1; funext y; exact hf.periodic y

/-- Almost every point avoids the faces of all cells. -/
theorem ae_off_faces (l : ℝ) : ∀ᵐ x ∂(volume : Measure X), ∀ j : ℤ, x 0 ≠ j * l :=
  ae_all_iff.2 fun j => by rw [ae_iff]; simpa using plane_null (j * l)

open Classical in
/-- Dirichlet lower bound for long hulls. -/
theorem lower_bound {H : Hull} (hH : H.Regular) (q : Fin 4 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (N : ℕ) (hN : 2 ≤ N),
      ((N : ℝ) - 2) * (‖synth H.field q‖ ^ 2 - ε) - C ≤
        ‖motionField (H.region' N (by omega) 0) q‖ ^ 2 := by
  set l := H.length with hl
  have hl0 : 0 < l := H.length_pos
  set u := synth H.field q with hu
  have hF := H.toCell.synth_isField q
  -- approximate the field by a gradient plus a field in the cell
  obtain ⟨t, ht, hd⟩ := Metric.mem_closure_iff.1 hF.gradient (√ε) (Real.sqrt_pos.2 hε)
  obtain ⟨g, hg, w, hw, hgw⟩ := Submodule.mem_sup.1 ht
  obtain ⟨f, hf, hgf⟩ := perGradients_rep hg
  have hw' : ∀ᵐ x ∂volume.restrict (slab 0 l), x ∈ H.liftᶜ → w x = 0 := hw
  have hgm := perTest_memLp hf
  have hfm := perTest_value_memLp hf
  have hgp : ∀ x, grad f (shift l x) = grad f x := grad_periodic hf
  have hfp : ∀ x, f (shift l x) = f x := hf.periodic
  obtain ⟨K, hK0, hK⟩ := smoothTransition_deriv_bound
  set p : X → ℝ := H.lift.piecewise (fun x => ‖motion q x‖ ^ 2 - 2 * ⟪motion q x, grad f x⟫_ℝ)
    (fun x => -‖grad f x‖ ^ 2) with hp
  have hpper : ∀ x, p (shift l x) = p x := by
    intro x
    by_cases h : x ∈ H.lift
    · have h' : shift l x ∈ H.lift := (H.periodic x).2 h
      simp only [hp, Set.piecewise_eq_of_mem _ _ _ h, Set.piecewise_eq_of_mem _ _ _ h',
        motion_shift, hgp]
    · have h' : shift l x ∉ H.lift := fun hh => h ((H.periodic x).1 hh)
      simp only [hp, Set.piecewise_eq_of_notMem _ _ _ h, Set.piecewise_eq_of_notMem _ _ _ h',
        hgp]
  -- one cell
  have hsq : Integrable (fun x => ‖u x‖ ^ 2) (volume.restrict (slab 0 l)) :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  have hug : Integrable (fun x => ⟪u x, grad f x⟫_ℝ) (volume.restrict (slab 0 l)) :=
    integrable_inner_of_memLp (Lp.memLp u) hgm
  have hdiff : Integrable (fun x => ‖u x - grad f x‖ ^ 2) (volume.restrict (slab 0 l)) :=
    ((Lp.memLp u).sub hgm).integrable_norm_pow (by norm_num)
  have hpae : ∀ᵐ x ∂volume.restrict (slab 0 l), p x = ‖u x‖ ^ 2 - 2 * ⟪u x, grad f x⟫_ℝ -
      H.liftᶜ.indicator (fun x => ‖u x - grad f x‖ ^ 2) x := by
    filter_upwards [hF.interior] with x hx
    by_cases h : x ∈ H.lift
    · rw [hp, Set.piecewise_eq_of_mem _ _ _ h, Set.indicator_of_notMem
        (fun hh : x ∈ H.liftᶜ => hh h), sub_zero, hx h]
    · rw [hp, Set.piecewise_eq_of_notMem _ _ _ h,
        Set.indicator_of_mem (show x ∈ H.liftᶜ from h), norm_sub_sq_real]
      ring
  have hI : Integrable (fun x => ‖u x‖ ^ 2 - 2 * ⟪u x, grad f x⟫_ℝ) (volume.restrict (slab 0 l)) :=
    hsq.sub (hug.const_mul 2)
  have hcellint : Integrable p (volume.restrict (slab 0 l)) := by
    refine (hI.sub (hdiff.indicator H.isOpen.measurableSet.compl)).congr ?_
    filter_upwards [hpae] with x hx
    rw [hx]; rfl
  have hcell : ‖u‖ ^ 2 - ε ≤ ∫ x in slab 0 l, p x := by
    rw [integral_congr_ae hpae, integral_sub hI
      (hdiff.indicator H.isOpen.measurableSet.compl), integral_sub hsq (hug.const_mul 2),
      integral_const_mul, mem_perSol_iff.1 hF.solenoidal f hf, mul_zero, sub_zero]
    have hn : ‖u‖ ^ 2 = ∫ x in slab 0 l, ‖u x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
      rfl
    have hdn : ‖u - t‖ ^ 2 = ∫ x in slab 0 l, ‖u x - t x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u t] with x hx
      rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq]
    have hdlt : ‖u - t‖ ^ 2 ≤ ε := by
      rw [dist_eq_norm] at hd
      calc ‖u - t‖ ^ 2 ≤ √ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd.le 2
        _ = ε := Real.sq_sqrt hε.le
    have hle : ∫ x in slab 0 l, H.liftᶜ.indicator (fun x => ‖u x - grad f x‖ ^ 2) x ≤
        ∫ x in slab 0 l, ‖u x - t x‖ ^ 2 := by
      refine integral_mono_ae (hdiff.indicator H.isOpen.measurableSet.compl)
        (((Lp.memLp u).sub (Lp.memLp t)).integrable_norm_pow (by norm_num)) ?_
      filter_upwards [hw', hgf, Lp.coeFn_add g w] with x h1 h2 h3
      by_cases h : x ∈ H.liftᶜ
      · rw [Set.indicator_of_mem h, ← hgw, h3, Pi.add_apply, h1 h, h2, add_zero]
      · rw [Set.indicator_of_notMem h]; positivity
    linarith
  have hpbox : IntegrableOn p (box 0 l) volume := by rw [IntegrableOn, restrict_box]; exact hcellint
  -- the ends
  set G : X → ℝ := fun x => 2 * ‖grad f x‖ ^ 2 + 2 * (2 * (l⁻¹ * K)) ^ 2 * f x ^ 2 with hG
  have hGper : ∀ x, G (shift l x) = G x := fun x => by
    simp only [hG, hgp, hfp]
  have hGbox : IntegrableOn G (box 0 l) volume := by
    rw [IntegrableOn, restrict_box]
    exact ((hgm.integrable_norm_pow (by norm_num)).const_mul 2).add (hfm.integrable_sq.const_mul _)
  have hG0 : ∀ x, 0 ≤ G x := fun x => by positivity
  refine ⟨2 * ∫ x in box 0 l, G x, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set ψ : X → ℝ := fun x => hullCut l N (x 0) * f x with hψ
  have hψs : ContDiff ℝ ∞ ψ :=
    ((hullCut_contDiff l N).comp (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).contDiff).mul hf.smooth
  have hψc : HasCompactSupport ψ := by
    obtain ⟨R, hR⟩ := hf.compact
    refine HasCompactSupport.of_support_subset_isCompact
      (nearPart_bounded (N * l + 1) (√(max R 0))).isCompact_closure fun x hx => subset_closure ?_
    have hx1 : hullCut l N (x 0) ≠ 0 := fun h => hx (by simp [hψ, h])
    have hx2 : f x ≠ 0 := fun h => hx (by simp [hψ, h])
    have h3 := (hullCut_facts hl0 hK hN (x 0)).2.2.1
    have h4 : ¬ (x 0 ≤ 0 ∨ N * l ≤ x 0) := fun h => hx1 (h3 h)
    push Not at h4
    refine ⟨⟨h4.1.le, by linarith [h4.2]⟩, ?_⟩
    change rsq x ≤ √(max R 0) ^ 2
    rw [Real.sq_sqrt (le_max_right _ _)]
    refine le_trans ?_ (le_max_left _ _)
    by_contra hh; exact hx2 (hR x (not_le.1 hh))
  have hψg : ∀ x : X, grad ψ x = hullCut l N (x 0) • grad f x +
      (deriv (hullCut l N) (x 0) * f x) • unitVec 0 := fun x =>
    grad_axial_mul (((hullCut_contDiff l N).differentiable (by simp) (x 0)).hasDerivAt)
      (hf.smooth.differentiable (by simp) x)
  obtain ⟨hjint, hjle⟩ := dirichlet_bound (H.region' N (by omega) 0) q hψs hψc
  refine le_trans ?_ hjle
  set j : X → ℝ := (H.region' N (by omega) 0).set.piecewise
    (fun x => ‖motion q x‖ ^ 2 - 2 * ⟪motion q x, grad ψ x⟫_ℝ) (fun x => -‖grad ψ x‖ ^ 2) with hj
  have hset : (H.region' N (by omega) 0).set = H.base N := by
    change shift 0 '' H.base N = H.base N
    ext x; simp
  set M : Set X := box l (((N : ℝ) - 1) * l) with hM
  have hMm : MeasurableSet M := box_measurable _ _
  have hbox : M = box (((1 : ℤ) : ℝ) * l) ((((1 : ℤ) : ℝ) + ((N - 2 : ℕ) : ℝ)) * l) := by
    rw [hM, Nat.cast_sub hN]; push_cast; congr 1 <;> ring
  -- inner cells
  have hinner : ∫ x in M, j x = ((N : ℝ) - 2) * ∫ x in slab 0 l, p x := by
    have h1 : ∫ x in M, j x = ∫ x in M, p x := by
      refine setIntegral_congr_ae hMm ?_
      filter_upwards [ae_off_faces l, closure_lift_ae hH.cell] with x h1 h2 hx
      have hx0 : l < x 0 := lt_of_le_of_ne hx.1 (Ne.symm (by simpa using h1 1))
      have hxN : x 0 < N * l := hx.2.trans_le (by nlinarith)
      have hone : hullCut l N =ᶠ[𝓝 (x 0)] fun _ => 1 := by
        filter_upwards [Ioo_mem_nhds hx0 hx.2] with s hs
        exact (hullCut_facts hl0 hK hN s).2.2.2 ⟨hs.1.le, hs.2.le⟩
      have hgr : grad ψ x = grad f x := by
        rw [hψg, hone.eq_of_nhds, hone.deriv_eq]; simp
      have hiff : x ∈ (H.region' N (by omega) 0).set ↔ x ∈ H.lift := by
        rw [hset]
        constructor
        · intro hb; exact h2 (H.union_cells (interior_subset hb) hxN).2
        · intro hb
          have hfl := mem_box_floor hl0 x
          refine H.lift_subset_base (j := ⌊x 0 / l⌋) ?_ ?_ hb
            ⟨lt_of_le_of_ne hfl.1 (Ne.symm (h1 _)), hfl.2⟩
          · exact Int.floor_nonneg.2 (div_nonneg (hl0.trans hx0).le hl0.le)
          · rw [Int.floor_lt, div_lt_iff₀ hl0]; exact_mod_cast hxN
      by_cases h : x ∈ H.lift
      · rw [hj, hp, Set.piecewise_eq_of_mem _ _ _ h, Set.piecewise_eq_of_mem _ _ _ (hiff.2 h), hgr]
      · rw [hj, hp, Set.piecewise_eq_of_notMem _ _ _ h,
          Set.piecewise_eq_of_notMem _ _ _ (fun hh => h (hiff.1 hh)), hgr]
    rw [h1, hbox, (periodic_boxes hl0 hpper hpbox 1 (N - 2)).2, Nat.cast_sub hN,
      setIntegral_congr_set (box_ae_slab 0 l)]
    norm_num
  -- end cells
  have houter : -(2 * ∫ x in box 0 l, G x) ≤ ∫ x in Mᶜ, j x := by
    have b1 := periodic_box hl0 hGper hGbox 0
    have b2 := periodic_box hl0 hGper hGbox ((N : ℤ) - 1)
    set S₁ := box (((0 : ℤ) : ℝ) * l) ((((0 : ℤ) : ℝ) + 1) * l) with hS₁
    set S₂ := box ((((N : ℤ) - 1 : ℤ) : ℝ) * l) (((((N : ℤ) - 1 : ℤ) : ℝ) + 1) * l) with hS₂
    have i1 : Integrable (S₁.indicator G) (volume : Measure X) :=
      (integrable_indicator_iff (box_measurable _ _)).2 b1.1
    have i2 : Integrable (S₂.indicator G) (volume : Measure X) :=
      (integrable_indicator_iff (box_measurable _ _)).2 b2.1
    have hpos : ∀ (S : Set X) (x : X), 0 ≤ S.indicator G x := fun S x =>
      Set.indicator_nonneg (fun y _ => hG0 y) x
    have hle : ∀ᵐ x ∂(volume : Measure X), x ∈ Mᶜ →
        -(S₁.indicator G x + S₂.indicator G x) ≤ j x := by
      filter_upwards [ae_off_faces l] with x hface hx
      have hjge : -‖grad ψ x‖ ^ 2 ≤ j x := by
        by_cases h : x ∈ (H.region' N (by omega) 0).set
        · rw [hj, Set.piecewise_eq_of_mem _ _ _ h]
          have := norm_sub_sq_real (motion q x) (grad ψ x)
          nlinarith [sq_nonneg ‖motion q x - grad ψ x‖]
        · rw [hj, Set.piecewise_eq_of_notMem _ _ _ h]
      refine le_trans (neg_le_neg ?_) hjge
      by_cases hr0 : 0 < x 0 ∧ x 0 < N * l
      · have hbd : ‖grad ψ x‖ ^ 2 ≤ G x := by
          obtain ⟨c1, c2, _, _⟩ := hullCut_facts hl0 hK hN (x 0)
          rw [hψg]
          have t1 := norm_add_le (hullCut l N (x 0) • grad f x)
            ((deriv (hullCut l N) (x 0) * f x) • (unitVec 0 : X))
          rw [norm_smul, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul] at t1
          have t2 : |hullCut l N (x 0)| * ‖grad f x‖ ≤ ‖grad f x‖ :=
            mul_le_of_le_one_left (norm_nonneg _) c1
          have t3 : |deriv (hullCut l N) (x 0)| * |f x| ≤ 2 * (l⁻¹ * K) * |f x| :=
            mul_le_mul_of_nonneg_right c2 (abs_nonneg _)
          have t4 := pow_le_pow_left₀ (norm_nonneg _) (t1.trans (add_le_add t2 t3)) 2
          refine t4.trans ?_
          simp only [hG]
          have t5 : (2 * (l⁻¹ * K) * |f x|) ^ 2 = (2 * (l⁻¹ * K)) ^ 2 * f x ^ 2 := by
            rw [mul_pow, sq_abs]
          nlinarith [sq_nonneg (‖grad f x‖ - 2 * (l⁻¹ * K) * |f x|)]
        by_cases h1 : x 0 < l
        · have : x ∈ S₁ := ⟨by simpa using hr0.1.le, by simpa using h1⟩
          rw [Set.indicator_of_mem this]
          linarith [hpos S₂ x]
        · have h2 : ((N : ℝ) - 1) * l ≤ x 0 := by
            by_contra hlt; exact hx ⟨not_lt.1 h1, not_le.1 hlt⟩
          have : x ∈ S₂ := by
            constructor
            · push_cast; linarith
            · push_cast; linarith [hr0.2]
          rw [Set.indicator_of_mem this]
          linarith [hpos S₁ x]
      · have hzero : hullCut l N =ᶠ[𝓝 (x 0)] fun _ => 0 := by
          have hcase : x 0 < 0 ∨ N * l < x 0 := by
            rcases lt_or_ge 0 (x 0) with h | h
            · right
              refine lt_of_le_of_ne ?_ (Ne.symm (by exact_mod_cast hface N))
              by_contra hh; exact hr0 ⟨h, not_le.1 hh⟩
            · left; exact lt_of_le_of_ne h (by simpa using hface 0)
          rcases hcase with h | h
          · filter_upwards [Iio_mem_nhds h] with s hs
            exact (hullCut_facts hl0 hK hN s).2.2.1 (Or.inl (le_of_lt hs))
          · filter_upwards [Ioi_mem_nhds h] with s hs
            exact (hullCut_facts hl0 hK hN s).2.2.1 (Or.inr (le_of_lt hs))
        rw [hψg, hzero.eq_of_nhds, hzero.deriv_eq]
        simpa using add_nonneg (hpos S₁ x) (hpos S₂ x)
    have hsum : ∫ x in Mᶜ, (S₁.indicator G x + S₂.indicator G x) ≤ 2 * ∫ x in box 0 l, G x := by
      calc ∫ x in Mᶜ, (S₁.indicator G x + S₂.indicator G x)
          ≤ ∫ x, (S₁.indicator G x + S₂.indicator G x) :=
            setIntegral_le_integral (i1.add i2)
              (Eventually.of_forall fun x => add_nonneg (hpos S₁ x) (hpos S₂ x))
        _ = 2 * ∫ x in box 0 l, G x := by
            rw [integral_add i1 i2, integral_indicator (box_measurable _ _),
              integral_indicator (box_measurable _ _), b1.2, b2.2]; ring
    calc -(2 * ∫ x in box 0 l, G x)
        ≤ -∫ x in Mᶜ, (S₁.indicator G x + S₂.indicator G x) := neg_le_neg hsum
      _ = ∫ x in Mᶜ, -(S₁.indicator G x + S₂.indicator G x) := (integral_neg _).symm
      _ ≤ ∫ x in Mᶜ, j x := by
          refine integral_mono_ae (i1.add i2).neg.integrableOn hjint.integrableOn ?_
          exact (ae_restrict_iff' hMm.compl).2 hle
  have htot := integral_add_compl hMm hjint
  change _ ≤ ∫ x, j x
  rw [← htot, hinner]
  have hmono : ((N : ℝ) - 2) * (‖u‖ ^ 2 - ε) ≤ ((N : ℝ) - 2) * ∫ x in slab 0 l, p x :=
    mul_le_mul_of_nonneg_left hcell (by linarith)
  linarith

/-! ### Theorem 1 -/

/-- The energy of the field of a rigid motion per cell. -/
theorem energy_limit {H : Hull} (hH : H.Regular) (q : Fin 4 → ℝ) :
    Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹ *
      ‖motionField (H.region' (n + 2) (by omega) 0) q‖ ^ 2) atTop
      (𝓝 (‖synth H.field q‖ ^ 2)) := by
  set m := ‖synth H.field q‖ with hm
  have hcast : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hinv := tendsto_inv_atTop_zero.comp hcast
  rw [tendsto_order]
  constructor
  · intro a ha
    set ε := (m ^ 2 - a) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨C, hC⟩ := lower_bound hH q hε0
    have hlim : Tendsto (fun n : ℕ => (1 - 2 * ((n + 2 : ℕ) : ℝ)⁻¹) * (m ^ 2 - ε) -
        ((n + 2 : ℕ) : ℝ)⁻¹ * C) atTop (𝓝 ((1 - 2 * 0) * (m ^ 2 - ε) - 0 * C)) :=
      ((tendsto_const_nhds.sub (hinv.const_mul 2)).mul_const _).sub (hinv.mul_const C)
    have hlt : a < (1 - 2 * 0) * (m ^ 2 - ε) - 0 * C := by rw [hε]; linarith
    filter_upwards [(tendsto_order.1 hlim).1 a hlt] with n hn
    refine hn.trans_le ?_
    have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left (hC (n + 2) (by omega)) (inv_nonneg.2 hpos.le)
    refine le_trans (le_of_eq ?_) h
    rw [← hm]
    field_simp
  · intro a ha
    have hcont : Continuous fun e : ℝ => (m + √e) ^ 2 := by fun_prop
    have h0 := (tendsto_order.1 (hcont.tendsto 0)).2 a (by simpa using ha)
    obtain ⟨ε, hεa, hε0⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hε0' : 0 < ε := hε0
    obtain ⟨U, C, _, hU, hC0, hcomp⟩ := exists_competitor hH q hε0'
    have hUn : ‖U‖ ^ 2 ≤ (m + √ε) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h1 : ‖U - synth H.field q‖ ≤ √ε := Real.le_sqrt_of_sq_le hU
      have h2 := norm_add_le (synth H.field q) (U - synth H.field q)
      rw [add_sub_cancel] at h2
      linarith
    have hlim : Tendsto (fun n : ℕ => (m + √ε) ^ 2 + ((n + 2 : ℕ) : ℝ)⁻¹ * C) atTop
        (𝓝 ((m + √ε) ^ 2 + 0 * C)) := tendsto_const_nhds.add (hinv.mul_const C)
    filter_upwards [(tendsto_order.1 hlim).2 a (by rw [zero_mul, add_zero]; exact hεa)] with n hn
    refine lt_of_le_of_lt ?_ hn
    set N := n + 2 with hNdef
    have hN : 2 ≤ N := by omega
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨v, hvs, hva, hvi, hvo⟩ := hcomp N hN
    have hset : (H.region' N (by omega) 0).set = H.base N := by
      change shift 0 '' H.base N = H.base N
      ext x; simp
    have hk := kelvin (D := H.region' N (by omega) 0) (q := q) hvs (by
      change ∀ᵐ x ∂(volume : Measure X), x ∈ (H.region' N (by omega) 0).set → v x = motion q x
      rw [hset]; exact hva)
    have hvint : Integrable (fun x => ‖v x‖ ^ 2) (volume : Measure X) :=
      (Lp.memLp v).integrable_norm_pow (by norm_num)
    have hbox : box H.length (((N : ℝ) - 1) * H.length) =
        box (((1 : ℤ) : ℝ) * H.length) ((((1 : ℤ) : ℝ) + ((N - 2 : ℕ) : ℝ)) * H.length) := by
      rw [Nat.cast_sub hN]; push_cast; congr 1 <;> ring
    have hin : ∫ x in box H.length (((N : ℝ) - 1) * H.length), ‖v x‖ ^ 2 =
        ((N : ℝ) - 2) * ‖U‖ ^ 2 := by
      have h1 : ∫ x in box H.length (((N : ℝ) - 1) * H.length), ‖v x‖ ^ 2 =
          ∫ x in box H.length (((N : ℝ) - 1) * H.length), ‖perExt H.length U x‖ ^ 2 := by
        refine setIntegral_congr_ae (box_measurable _ _) ?_
        filter_upwards [hvi] with x hx hm
        rw [hx hm]
      rw [h1, hbox, (perExt_boxes_sq H.length_pos U 1 (N - 2)).2, Nat.cast_sub hN]; norm_num
    have hsplit := integral_add_compl
      (box_measurable H.length (((N : ℝ) - 1) * H.length)) hvint
    rw [hin, ← sq_integral] at hsplit
    have hpos : (0 : ℝ) < N := by linarith
    have hfinal : ‖motionField (H.region' N (by omega) 0) q‖ ^ 2 ≤ N * (m + √ε) ^ 2 + C := by
      have h1 : ((N : ℝ) - 2) * ‖U‖ ^ 2 ≤ N * (m + √ε) ^ 2 := by
        calc ((N : ℝ) - 2) * ‖U‖ ^ 2 ≤ N * ‖U‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hUn hpos.le
      linarith
    calc (N : ℝ)⁻¹ * ‖motionField (H.region' N (by omega) 0) q‖ ^ 2
        ≤ (N : ℝ)⁻¹ * (N * (m + √ε) ^ 2 + C) :=
          mul_le_mul_of_nonneg_left hfinal (inv_nonneg.2 hpos.le)
      _ = (m + √ε) ^ 2 + (N : ℝ)⁻¹ * C := by field_simp

end Wake
end

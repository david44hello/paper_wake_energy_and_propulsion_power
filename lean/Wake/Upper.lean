-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Region
public import Wake.EndDomain
public import Wake.Trim

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-- The hull as a region. -/
def Hull.region' (H : Hull) (N : ℕ) (hN : 1 ≤ N) (a : ℝ) : Region where
  set := H.set N a
  isOpen := (H.region_facts' N hN a).1
  nonempty := (H.region_facts' N hN a).2.1
  bounded := (H.region_facts' N hN a).2.2

theorem three_sq (a b c : X) : ‖a + b - c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have h2 : ‖a + b - c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

theorem four_sq (a b c d : X) : ‖d + (a + b - c)‖ ^ 2 ≤
    2 * (3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2)) + 2 * ‖d‖ ^ 2 := by
  have h1 := three_sq a b c
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le d (a + b - c)) 2
  nlinarith [sq_nonneg (‖d‖ - ‖a + b - c‖)]

theorem integral_four {μ : Measure X} {a b c d : X → ℝ} (ha : Integrable a μ)
    (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) :
    ∫ x, (2 * (3 * (a x + b x + c x)) + 2 * d x) ∂μ =
      2 * (3 * ((∫ x, a x ∂μ) + (∫ x, b x ∂μ) + ∫ x, c x ∂μ)) + 2 * ∫ x, d x ∂μ := by
  have h1 : Integrable (fun x => a x + b x) μ := ha.add hb
  have h2 : Integrable (fun x => a x + b x + c x) μ := h1.add hc
  have h4 : Integrable (fun x => 2 * (3 * (a x + b x + c x))) μ := (h2.const_mul 3).const_mul 2
  rw [integral_add h4 (hd.const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add h1 hc, integral_add ha hb]

theorem cylField_shift (R : ℝ) (q : Fin 4 → ℝ) (a : ℝ) (x : X) :
    cylField R q (shift a x) = cylField R q x := by
  simp only [cylField, axialField, crossField, rsq_shift, shift_one_coord, shift_two_coord]

/-- A competitor for the hull that equals a periodic field `U` on the inner cells. The energy
outside the inner cells is bounded independently of the number of cells. -/
theorem exists_competitor {H : Hull} (hH : H.Regular) (q : Fin 4 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : PerFlow H.length) (C : ℝ), U ∈ perSol H.length ∧
      ‖U - synth H.field q‖ ^ 2 ≤ ε ∧ 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∃ v ∈ sol,
        (∀ᵐ x ∂(volume : Measure X), x ∈ H.base N → v x = motion q x) ∧
        (∀ᵐ x ∂(volume : Measure X), x ∈ box H.length (((N : ℝ) - 1) * H.length) →
          v x = perExt H.length U x) ∧
        ∫ x in (box H.length (((N : ℝ) - 1) * H.length))ᶜ, ‖v x‖ ^ 2 ≤ C := by
  set l := H.length with hl
  have hl0 : 0 < l := H.length_pos
  set R : ℝ := max H.radius H.capRadius + 1 with hR
  have hR0 : 0 < R := by
    have := H.radius_pos.trans_le (le_max_left H.radius H.capRadius); linarith
  have hRr : H.radius ^ 2 < R ^ 2 := by
    have := le_max_left H.radius H.capRadius
    nlinarith [H.radius_pos]
  have hRc : H.capRadius ^ 2 < R ^ 2 := by
    have := le_max_right H.radius H.capRadius
    nlinarith [H.capRadius_nonneg]
  obtain ⟨V, hVs, hVe, _⟩ := cylField_facts hl0 hR0 q
  have hu := H.toCell.synth_isField q
  have hYs : synth H.field q - V ∈ perSol l := Submodule.sub_mem _ hu.solenoidal hVs
  obtain ⟨Y, r, hr, hT, hYe, hYin⟩ := exists_trimmed hl0 hYs hR0 hε
  -- the trimmed difference vanishes in the cell
  have hY0 : ∀ᵐ x ∂(volume : Measure X).restrict (slab 0 l), x ∈ H.lift → Y x = 0 := by
    filter_upwards [hYin, hu.interior, hVe, Lp.coeFn_sub (synth H.field q) V] with x h1 h2 h3 h4 hx
    have hrx := H.within x hx
    rw [h1 (hrx.trans hRr.le), h4, Pi.sub_apply, h2 hx, h3, cylField_inside (hrx.trans_lt hRr),
      sub_self]
  have hY0c : ∀ᵐ x ∂(volume : Measure X), x ∈ box 0 l → x ∈ closure H.lift → Y x = 0 := by
    filter_upwards [(ae_restrict_iff' (slab_measurable 0 l)).1 hY0, (box_ae_slab 0 l).mem_iff,
      closure_lift_ae hH.cell] with x h1 h2 h3 hb hc
    exact h1 (h2.1 hb) (h3 hc)
  obtain ⟨A₀, hA₀⟩ := (nearPart_bounded l r).subset_closedBall (0 : X)
  have hnear : ∀ x ∈ nearPart l r, ‖x‖ ≤ A₀ := fun x hx => mem_closedBall_zero_iff.1 (hA₀ hx)
  -- left end
  obtain ⟨A, hA, hP⟩ := Hull.left_poincare hH A₀
  obtain ⟨z, hz0, hz⟩ := exists_end_field hl0 hT
    (H.left_open.inter Metric.isOpen_ball).measurableSet
    (Metric.isBounded_ball.subset Set.inter_subset_right) (by
      filter_upwards [hY0c] with x h1 hx hn
      rw [h1 hx.1 ?_]; · rfl
      apply H.left_support hx.1
      intro h
      exact hn ⟨h, mem_ball_zero_iff.2 ((hnear x hx).trans_lt hA)⟩) hP
  -- right end
  obtain ⟨A', hA', hP'⟩ := Hull.right_poincare hH (A₀ + l)
  obtain ⟨w, hw0, hw⟩ := exists_end_field hl0 hT
    (G := shift (-l) ⁻¹' (H.rightExterior ∩ Metric.ball 0 A'))
    ((H.right_open.inter Metric.isOpen_ball).preimage (shift_continuous _)).measurableSet
    (by
      refine (Metric.isBounded_closedBall (x := (0 : X)) (r := A' + l)).subset fun x hx => ?_
      have h1 : ‖shift (-l) x‖ < A' := mem_ball_zero_iff.1 hx.2
      rw [mem_closedBall_zero_iff]
      have h2 : x = shift (-l) x + l • unitVec 0 := by
        simp only [shift, neg_smul]; abel
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg hl0.le]
      linarith) (by
      filter_upwards [hY0c, (box_ae_slab 0 l).mem_iff] with x h1 h2 hx hn
      rw [h1 hx.1 ?_]; · rfl
      apply H.right_support (h2.1 hx.1)
      intro h
      refine hn ⟨h, mem_ball_zero_iff.2 ?_⟩
      rw [shift]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_unitVec, mul_one, norm_neg, Real.norm_of_nonneg hl0.le]
      linarith [hnear x hx]) (hP'.translate (-l))
  refine ⟨Y + V, 2 * (3 * (2 * ‖Y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2)) + 2 * (2 * ‖V‖ ^ 2 +
      H.capLength * (π * R ^ 2) * (q 0 ^ 2 + 2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2) +
      3 * π * R ^ 3 * q 0 ^ 2), Submodule.add_mem _ hT.sol hVs, ?_, ?_, fun N hN => ?_⟩
  · have : Y + V - synth H.field q = Y - (synth H.field q - V) := by abel
    rw [this]; exact hYe
  · have := H.capLength_nonneg; positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNl : ((N : ℝ) - 1) * l ≤ N * l := by nlinarith
  set L : ℝ := N * l + H.capLength with hL
  have hL0 : 0 ≤ L := by have := H.capLength_nonneg; positivity
  set e : ℝ := (π * R ^ 2) * (q 0 ^ 2 + 2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2) with he
  obtain ⟨v₀, hv₀s, hv₀c, hv₀e, _⟩ := capsule_facts hR0 hL0 q
  obtain ⟨Z, hZs, hZ⟩ := exists_glued hl0 hT.sol hz hw (N := N) (by omega)
  set k : ℝ := (((N : ℤ) - 1 : ℤ) : ℝ) * l with hk
  have hk' : k = ((N : ℝ) - 1) * l := by rw [hk]; push_cast; ring
  have hrR : R ^ 2 < r ^ 2 := by nlinarith
  have hw0' := ae_shift (-k) hw0
  have hYw : ∀ᵐ x ∂(volume : Measure X), x ∈ closure H.lift → perExt l Y x = 0 := by
    have h1 : ∀ᵐ x ∂(volume : Measure X).restrict (slab 0 l), x ∈ closure H.lift → Y x = 0 := by
      rw [ae_restrict_iff' (slab_measurable 0 l)]
      filter_upwards [hY0c, (box_ae_slab 0 l).mem_iff] with x h1 h2 hs hc
      exact h1 (h2.2 hs) hc
    filter_upwards [ae_wrap hl0 h1] with x hx hc
    apply hx
    have h2 := (H.closure_lift_shift (-⌊x 0 / l⌋) x).2 hc
    rw [wrap]; push_cast at h2; rwa [neg_mul] at h2
  have hVw : ∀ᵐ x ∂(volume : Measure X), perExt l V x = cylField R q x := by
    filter_upwards [ae_wrap hl0 hVe] with x hx
    rw [perExt, hx, wrap, cylField_shift]
  have hUw : ∀ᵐ x ∂(volume : Measure X), perExt l (Y + V : PerFlow l) x =
      perExt l Y x + perExt l V x := by
    filter_upwards [ae_wrap hl0 (Lp.coeFn_add Y V)] with x hx
    rw [perExt, hx]; rfl
  have hrep : ∀ᵐ x ∂(volume : Measure X), (v₀ + Z : Flow) x = v₀ x +
      (plateau l N (x 0) • perExt l Y x + z x - w (shift (-k) x)) := by
    filter_upwards [Lp.coeFn_add v₀ Z, hZ] with x h1 h2
    rw [h1, Pi.add_apply, h2]
  -- energy of the cylinder field outside the inner cells
  have hbox : box l (((N : ℝ) - 1) * l) =
      box (((1 : ℤ) : ℝ) * l) ((((1 : ℤ) : ℝ) + ((N - 2 : ℕ) : ℝ)) * l) := by
    rw [Nat.cast_sub hN]; push_cast; congr 1 <;> ring
  have hVbox := perExt_boxes_sq hl0 V 1 (N - 2)
  rw [← hbox] at hVbox
  set K : Set X := box l (((N : ℝ) - 1) * l) with hK
  have hKm : MeasurableSet K := box_measurable _ _
  have hinK : ∀ x ∈ K, x ∈ slab 0 L := fun x hx =>
    ⟨hl0.trans_le hx.1, by have := H.capLength_nonneg; linarith [hx.2]⟩
  have hv₀K : ∫ x in K, ‖v₀ x‖ ^ 2 = ((N : ℝ) - 2) * ‖V‖ ^ 2 := by
    have h1 : ∫ x in K, ‖v₀ x‖ ^ 2 = ∫ x in K, ‖perExt l V x‖ ^ 2 := by
      refine setIntegral_congr_ae hKm ?_
      filter_upwards [hv₀c, hVw] with x h1 h2 hx
      rw [h1 (hinK x hx), h2]
    rw [h1, hVbox.2, Nat.cast_sub hN]; norm_num
  have hv₀i : Integrable (fun x => ‖v₀ x‖ ^ 2) (volume : Measure X) :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  have hv₀out : ∫ x in Kᶜ, ‖v₀ x‖ ^ 2 =
      2 * ‖V‖ ^ 2 + H.capLength * e + 3 * π * R ^ 3 * q 0 ^ 2 := by
    have h1 := integral_add_compl hKm hv₀i
    rw [← sq_integral, hv₀e, hv₀K] at h1
    have h2 : ‖V‖ ^ 2 = l * e := by rw [‹‖V‖ ^ 2 = _›, he]; ring
    have h3 : L * (π * R ^ 2) * (q 0 ^ 2 + 2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2) =
        L * e := by rw [he]; ring
    rw [h3, hL] at h1
    rw [h2] at h1 ⊢
    linarith
  -- energy of the glued part outside the inner cells
  have hYtwo : ∫ x in Kᶜ, ‖plateau l N (x 0) • perExt l Y x‖ ^ 2 ≤ 2 * ‖Y‖ ^ 2 := by
    have b1 := perExt_box_sq hl0 Y 0
    have b2 := perExt_box_sq hl0 Y ((N : ℤ) - 1)
    set S₁ := box (((0 : ℤ) : ℝ) * l) ((((0 : ℤ) : ℝ) + 1) * l)
    set S₂ := box ((((N : ℤ) - 1 : ℤ) : ℝ) * l) (((((N : ℤ) - 1 : ℤ) : ℝ) + 1) * l)
    have hle : ∀ x ∈ Kᶜ, ‖plateau l N (x 0) • perExt l Y x‖ ^ 2 ≤
        S₁.indicator (fun x => ‖perExt l Y x‖ ^ 2) x +
          S₂.indicator (fun x => ‖perExt l Y x‖ ^ 2) x := by
      intro x hx
      have hpos : ∀ S : Set X, 0 ≤ S.indicator (fun x => ‖perExt l Y x‖ ^ 2) x := fun S =>
        Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
      have hone : ‖plateau l N (x 0) • perExt l Y x‖ ^ 2 ≤ ‖perExt l Y x‖ ^ 2 := by
        rw [norm_smul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_left (norm_nonneg _) (plateau_abs hl0 N _)) 2
      by_cases hr0 : 0 < x 0 ∧ x 0 < N * l
      · by_cases h1 : x 0 < l
        · have : x ∈ S₁ := ⟨by simpa using hr0.1.le, by simpa using h1⟩
          rw [Set.indicator_of_mem this]
          linarith [hpos S₂]
        · have h2 : ((N : ℝ) - 1) * l ≤ x 0 := by
            by_contra hlt
            exact hx ⟨not_lt.1 h1, not_le.1 hlt⟩
          have : x ∈ S₂ := by
            constructor
            · push_cast; linarith
            · push_cast; linarith [hr0.2]
          rw [Set.indicator_of_mem this]
          linarith [hpos S₁]
      · rw [plateau_outside hl0 (by omega)]
        · rw [zero_smul, norm_zero, zero_pow two_ne_zero]
          exact add_nonneg (hpos S₁) (hpos S₂)
        · by_contra hh
          push Not at hh
          exact hr0 hh
    have i1 : Integrable (S₁.indicator fun x => ‖perExt l Y x‖ ^ 2) (volume : Measure X) :=
      (integrable_indicator_iff (box_measurable _ _)).2 b1.1
    have i2 : Integrable (S₂.indicator fun x => ‖perExt l Y x‖ ^ 2) (volume : Measure X) :=
      (integrable_indicator_iff (box_measurable _ _)).2 b2.1
    calc ∫ x in Kᶜ, ‖plateau l N (x 0) • perExt l Y x‖ ^ 2
        ≤ ∫ x in Kᶜ, (S₁.indicator (fun x => ‖perExt l Y x‖ ^ 2) x +
            S₂.indicator (fun x => ‖perExt l Y x‖ ^ 2) x) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            (i1.add i2).integrableOn ?_
          filter_upwards [ae_restrict_mem hKm.compl] with x hx
          exact hle x hx
      _ ≤ ∫ x, (S₁.indicator (fun x => ‖perExt l Y x‖ ^ 2) x +
            S₂.indicator (fun x => ‖perExt l Y x‖ ^ 2) x) :=
          setIntegral_le_integral (i1.add i2) (Eventually.of_forall fun x =>
            add_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)
              (Set.indicator_nonneg (fun _ _ => sq_nonneg _) x))
      _ = 2 * ‖Y‖ ^ 2 := by
          rw [integral_add i1 i2, integral_indicator (box_measurable _ _),
            integral_indicator (box_measurable _ _), b1.2, b2.2]; ring
  refine ⟨v₀ + Z, sol.add_mem hv₀s hZs, ?_, ?_, ?_⟩
  · filter_upwards [hrep, hv₀c, hz0, hw0', hYw] with x h1 h2 h3 h4 h5 hx
    obtain ⟨p1, p2, p3⟩ := H.base_within hx
    have hrs : rsq x < R ^ 2 := p3.elim (fun h => h.trans_lt hRr) fun h => h.trans_lt hRc
    have hz1 : z x = 0 := h3 (by
      rintro (h | h)
      · exact H.left_disjoint hN h.1 hx
      · exact absurd (show r ^ 2 < rsq x from h.2) (not_lt.2 (hrs.trans hrR).le))
    have hw1 : w (shift (-k) x) = 0 := h4 (by
      rintro (h | h)
      · have h6 : shift (-l) (shift (-k) x) ∈ H.rightExterior := h.1
        rw [shift_shift] at h6
        have h7 : -l + -k = -(N * H.length) := by rw [hk', ← hl]; ring
        rw [h7] at h6
        exact H.right_disjoint hN h6 hx
      · have h6 : r ^ 2 < rsq (shift (-k) x) := h.2
        rw [rsq_shift] at h6
        exact absurd h6 (not_lt.2 (hrs.trans hrR).le))
    have hp1 : plateau l N (x 0) • perExt l Y x = 0 := by
      by_cases h : x 0 < N * l
      · rw [h5 (H.union_cells (interior_subset hx) h).2, smul_zero]
      · rw [plateau_outside hl0 (by omega) (Or.inr (not_lt.1 h)), zero_smul]
    rw [h1, h2 ⟨p1, p2⟩, cylField_inside hrs, hp1, hz1, hw1]; simp
  · filter_upwards [hrep, hv₀c, hz0, hw0', hVw, hUw] with x h1 h2 h3 h4 h5 h6 hx
    have hz1 : z x = 0 := h3 (by
      rintro (h | h)
      · exact absurd (show x 0 < H.length from h.1.1) (not_lt.2 hx.1)
      · exact absurd h.1.2 (not_lt.2 hx.1))
    have hneg : (shift (-k) x) 0 < 0 := by
      rw [shift_zero_coord, hk']; linarith [hx.2]
    have hw1 : w (shift (-k) x) = 0 := h4 (by
      rintro (h | h)
      · have h7 : -H.length < (shift (-l) (shift (-k) x)) 0 := h.1.1
        rw [shift_zero_coord] at h7
        linarith
      · exact absurd h.1.1 (not_le.2 hneg))
    rw [h1, h2 (hinK x hx), hz1, hw1, plateau_inside hl0 hx.1 hx.2.le, one_smul, h6, h5]
    abel
  · have hzi : Integrable (fun x => ‖z x‖ ^ 2) (volume : Measure X) :=
      (Lp.memLp _).integrable_norm_pow (by norm_num)
    have hwi : Integrable (fun x => ‖w (shift (-k) x)‖ ^ 2) (volume : Measure X) :=
      ((Lp.memLp w).comp_measurePreserving (shift_mp (-k))).integrable_norm_pow (by norm_num)
    have hpm : MemLp (fun x => plateau l N (x 0) • perExt l Y x) 2 (volume : Measure X) := by
      have h1 := ((Lp.memLp Z).sub (Lp.memLp z)).add
        ((Lp.memLp w).comp_measurePreserving (shift_mp (-k)))
      refine h1.ae_eq ?_
      filter_upwards [hZ] with x hx
      simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, hx]
      abel
    have hpi : Integrable (fun x => ‖plateau l N (x 0) • perExt l Y x‖ ^ 2) (volume : Measure X) :=
      hpm.integrable_norm_pow (by norm_num)
    have hz2 : ∫ x in Kᶜ, ‖z x‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [sq_integral]
      exact setIntegral_le_integral hzi (Eventually.of_forall fun x => sq_nonneg _)
    have hw2 : ∫ x in Kᶜ, ‖w (shift (-k) x)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [sq_integral, ← integral_shift (-k) fun x => ‖w x‖ ^ 2]
      exact setIntegral_le_integral hwi (Eventually.of_forall fun x => sq_nonneg _)
    have hmajor : Integrable (fun x => 2 * (3 * (‖plateau l N (x 0) • perExt l Y x‖ ^ 2 +
        ‖z x‖ ^ 2 + ‖w (shift (-k) x)‖ ^ 2)) + 2 * ‖v₀ x‖ ^ 2) (volume : Measure X) :=
      ((((hpi.add hzi).add hwi).const_mul 3).const_mul 2).add (hv₀i.const_mul 2)
    calc ∫ x in Kᶜ, ‖(v₀ + Z : Flow) x‖ ^ 2
        ≤ ∫ x in Kᶜ, (2 * (3 * (‖plateau l N (x 0) • perExt l Y x‖ ^ 2 + ‖z x‖ ^ 2 +
            ‖w (shift (-k) x)‖ ^ 2)) + 2 * ‖v₀ x‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            hmajor.integrableOn (ae_restrict_of_ae ?_)
          filter_upwards [hrep] with x hx
          simp only [hx]
          exact four_sq _ _ _ _
      _ = 2 * (3 * ((∫ x in Kᶜ, ‖plateau l N (x 0) • perExt l Y x‖ ^ 2) +
            (∫ x in Kᶜ, ‖z x‖ ^ 2) + ∫ x in Kᶜ, ‖w (shift (-k) x)‖ ^ 2)) +
            2 * ∫ x in Kᶜ, ‖v₀ x‖ ^ 2 := by
          exact integral_four hpi.integrableOn hzi.integrableOn hwi.integrableOn hv₀i.integrableOn
      _ ≤ _ := by
          rw [hv₀out]
          have h9 : H.capLength * (π * R ^ 2) *
              (q 0 ^ 2 + 2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2) = H.capLength * e := by
            rw [he]; ring
          rw [h9]
          linarith

end Wake
end

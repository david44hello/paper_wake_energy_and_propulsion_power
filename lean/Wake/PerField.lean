-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Glue
public import Wake.CrossField
public import Vortex.Minimum
public import Vortex.Projection

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l : ℝ}

/-! ### Rigid motions in coordinates -/

theorem motion_eq (q : Fin 4 → ℝ) (x : X) :
    motion q x = !₂[q 0, q 1 - q 3 * x 2, q 2 + q 3 * x 1] := by
  ext i
  fin_cases i <;>
    simp [motion, mode, emb, Rigid.rigid, Fin.sum_univ_four, unitVec, cross, crossProduct]; ring

theorem motion_continuous (q : Fin 4 → ℝ) : Continuous (motion q) := by
  have h : motion q = fun x : X => !₂[q 0, q 1 - q 3 * x 2, q 2 + q 3 * x 1] :=
    funext (motion_eq q)
  rw [h]
  have h1 := coord_continuous 1
  have h2 := coord_continuous 2
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_const.sub (continuous_const.mul h2)
  · exact continuous_const.add (continuous_const.mul h1)

theorem motion_shift (q : Fin 4 → ℝ) (a : ℝ) (x : X) : motion q (shift a x) = motion q x := by
  simp [motion_eq]

/-- A rigid motion that vanishes almost everywhere on a nonempty open set is zero. -/
theorem motion_zero {q : Fin 4 → ℝ} {S : Set X} (hS : IsOpen S) (hne : S.Nonempty)
    (h : ∀ᵐ x ∂(volume : Measure X), x ∈ S → motion q x = 0) : q = 0 := by
  have hall : ∀ x ∈ S, motion q x = 0 := by
    have h1 : (motion q) =ᵐ[volume.restrict S] fun _ => 0 :=
      (ae_restrict_iff' hS.measurableSet).2 h
    exact Measure.eqOn_open_of_ae_eq h1 hS (motion_continuous q).continuousOn continuousOn_const
  obtain ⟨p, hp⟩ := hne
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 hS p hp
  have hp' : p + (e / 2) • unitVec 1 ∈ S := by
    apply hb
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    simp [unitVec, abs_of_pos he, he]
  have h0 := hall p hp
  have h1 := hall _ hp'
  rw [motion_eq] at h0 h1
  have a0 := congrFun (congrArg WithLp.ofLp h0) 0
  have a1 := congrFun (congrArg WithLp.ofLp h0) 1
  have a2 := congrFun (congrArg WithLp.ofLp h0) 2
  have b2 := congrFun (congrArg WithLp.ofLp h1) 2
  simp [unitVec] at a0 a1 a2 b2
  have h3 : q 3 = 0 := by
    have : q 3 * (e / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  rw [h3] at a1 a2
  ext i; fin_cases i
  · exact a0
  · simpa using a1
  · simpa using a2
  · exact h3

/-! ### Membership in the periodic solenoidal space -/

theorem perTest_memLp {f : X → ℝ} (hf : PeriodicTest l f) :
    MemLp (grad f) 2 ((volume : Measure X).restrict (slab 0 l)) := by
  obtain ⟨R, hR⟩ := hf.compact
  have hgc : Continuous (grad f) := by
    have h := hf.smooth.continuous_fderiv (by simp)
    unfold grad; fun_prop
  set K : Set X := nearPart (l + 1) (√(max R 0)) with hK
  have hKb : Bornology.IsBounded K := nearPart_bounded _ _
  have hKm : MeasurableSet K := nearPart_measurable _ _
  have h1 : MemLp (K.indicator (grad f)) 2 (volume : Measure X) := by
    rw [memLp_indicator_iff_restrict hKm.nullMeasurableSet,
      memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable]
    exact ((hgc.norm.pow 2).continuousOn.integrableOn_compact hKb.isCompact_closure).mono_set
      subset_closure
  refine (h1.restrict (slab 0 l)).ae_eq ?_
  filter_upwards [ae_restrict_mem (slab_measurable 0 l)] with x hx
  by_cases h : x ∈ K
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    have hr : R < rsq x := by
      by_contra hh
      apply h
      refine ⟨⟨hx.1.le, by linarith [hx.2]⟩, ?_⟩
      change rsq x ≤ √(max R 0) ^ 2
      rw [Real.sq_sqrt (le_max_right _ _)]
      exact (not_lt.1 hh).trans (le_max_left _ _)
    have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const rsq_continuous).mem_nhds hr] with y hy
      exact hR y hy
    ext i; simp [grad, hev.fderiv_eq]

theorem mem_perSol_iff {u : PerFlow l} : u ∈ perSol l ↔
    ∀ f : X → ℝ, PeriodicTest l f → ∫ x in slab 0 l, ⟪u x, grad f x⟫_ℝ = 0 := by
  constructor
  · intro hu f hf
    have h := (Submodule.mem_orthogonal' _ _).1 hu ((perTest_memLp hf).toLp _)
      (Submodule.subset_span ⟨f, hf, MemLp.coeFn_toLp _⟩)
    rw [L2.inner_def] at h
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards [(perTest_memLp hf).coeFn_toLp] with x hx
    rw [hx]
  · intro h
    have hle : perGradients l ≤ (Submodule.span ℝ {u})ᗮ := by
      unfold perGradients
      apply Submodule.span_le.mpr
      rintro g ⟨f, hf, hg⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [L2.inner_def]
      refine Eq.trans ?_ (h f hf)
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
    exact (Submodule.mem_orthogonal _ _).2 fun g hg =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hg)

theorem toLp_mem_perSol {f : X → X} (hf : MemLp f 2 ((volume : Measure X).restrict (slab 0 l)))
    (h : ∀ g : X → ℝ, PeriodicTest l g → ∫ x in slab 0 l, ⟪f x, grad g x⟫_ℝ = 0) :
    hf.toLp f ∈ perSol l := by
  apply mem_perSol_iff.2
  intro g hg
  refine Eq.trans ?_ (h g hg)
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-! ### Axial fields that do not depend on the axial coordinate -/

/-- The axial field with the given profile. -/
def axialField (b : ℝ × ℝ → ℝ) (x : X) : X := b (x 1, x 2) • unitVec 0

theorem slab_indicator_pt {E : Type*} [Zero E] (f : X → E) (s : ℝ) (y : ℝ × ℝ) :
    (slab 0 l).indicator f (pt (s, y)) = (Set.Ioo 0 l).indicator (fun s => f (pt (s, y))) s := by
  by_cases h : s ∈ Set.Ioo 0 l
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show pt (s, y) ∈ slab 0 l from h)]
  · have h2 : pt (s, y) ∉ slab 0 l := fun hh => h hh
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h2]

theorem axial_sq (hl : 0 ≤ l) {b : ℝ × ℝ → ℝ} (hb : MemLp b 2 volume) (_hbm : Measurable b) :
    IntegrableOn (fun x : X => b (x 1, x 2) ^ 2) (slab 0 l) volume ∧
      ∫ x in slab 0 l, b (x 1, x 2) ^ 2 = l * ∫ y, b y ^ 2 := by
  have hb2 : Integrable (fun y => b y ^ 2) volume := hb.integrable_sq
  have hprod : Integrable (fun p : ℝ × ℝ × ℝ => (Set.Ioo 0 l).indicator (fun _ => (1 : ℝ)) p.1 *
      b p.2 ^ 2) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).mul_prod hb2
  have he : (fun p : ℝ × ℝ × ℝ => (slab 0 l).indicator (fun x : X => b (x 1, x 2) ^ 2) (pt p)) =
      fun p => (Set.Ioo 0 l).indicator (fun _ => (1 : ℝ)) p.1 * b p.2 ^ 2 := by
    funext ⟨s, y⟩
    rw [slab_indicator_pt]
    by_cases h : s ∈ Set.Ioo 0 l
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  constructor
  · rw [← integrable_indicator_iff (slab_measurable 0 l), ← pt_mp.integrable_comp_emb pt_emb]
    rw [← he] at hprod; exact hprod
  · rw [← integral_indicator (slab_measurable 0 l), ← integral_pt, he, Measure.volume_eq_prod,
      integral_prod_mul (fun s => (Set.Ioo 0 l).indicator (fun _ => (1 : ℝ)) s) fun y => b y ^ 2,
      integral_indicator measurableSet_Ioo]
    simp [hl]

theorem norm_unitVec (i : Axis) : ‖unitVec i‖ = 1 := by simp [unitVec]

theorem axialField_measurable {b : ℝ × ℝ → ℝ} (hbm : Measurable b) :
    Measurable (axialField b) :=
  (hbm.comp ((coord_measurable 1).prodMk (coord_measurable 2))).smul_const _

theorem axialField_memLp (hl : 0 ≤ l) {b : ℝ × ℝ → ℝ} (hb : MemLp b 2 volume)
    (hbm : Measurable b) :
    MemLp (axialField b) 2 ((volume : Measure X).restrict (slab 0 l)) := by
  rw [memLp_two_iff_integrable_sq_norm (axialField_measurable hbm).aestronglyMeasurable]
  refine (axial_sq hl hb hbm).1.congr (Eventually.of_forall fun x => ?_)
  simp [axialField, norm_smul, norm_unitVec]

theorem axialField_test (hl : 0 ≤ l) {b : ℝ × ℝ → ℝ} (hb : MemLp b 2 volume)
    (hbm : Measurable b) {f : X → ℝ} (hf : PeriodicTest l f) :
    ∫ x in slab 0 l, ⟪axialField b x, grad f x⟫_ℝ = 0 := by
  have hi : Integrable (fun x => ⟪axialField b x, grad f x⟫_ℝ)
      ((volume : Measure X).restrict (slab 0 l)) :=
    integrable_inner_of_memLp (axialField_memLp hl hb hbm) (perTest_memLp hf)
  rw [← integral_indicator (slab_measurable 0 l),
    integral_axial ((integrable_indicator_iff (slab_measurable 0 l)).2 hi)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  have he (s : ℝ) : ⟪axialField b (pt (s, y)), grad f (pt (s, y))⟫_ℝ =
      b y * grad f (pt (s, y)) 0 := by
    rw [axialField, inner_smul_left, real_inner_comm, inner_unitVec]; rfl
  simp only [slab_indicator_pt, he, Pi.zero_apply]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hl]
  have hder (s : ℝ) : HasDerivAt (fun s => f (pt (s, y))) (grad f (pt (s, y)) 0) s :=
    (hf.smooth.differentiable (by simp) (pt (s, y))).hasFDerivAt.comp_hasDerivAt s
      (pt_hasDerivAt y s)
  have hcont : Continuous fun s => grad f (pt (s, y)) 0 := by
    have hgc : Continuous (grad f) := by
      have h := hf.smooth.continuous_fderiv (by simp)
      unfold grad; fun_prop
    exact (coord_continuous 0).comp (hgc.comp (pt_continuous.comp
      (continuous_id.prodMk continuous_const)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hcont.intervalIntegrable _ _)]
  have hp : pt (l, y) = shift l (pt (0, y)) := by
    ext i; fin_cases i <;> simp [pt, shift, unitVec]
  rw [hp, hf.periodic, sub_self, mul_zero]

/-! ### The periodic field of a cylinder -/

/-- Profile of the axial part: one inside the radius. -/
def disk (R : ℝ) (y : ℝ × ℝ) : ℝ := if y.1 ^ 2 + y.2 ^ 2 < R ^ 2 then 1 else 0

/-- The field of a cylinder of radius `R` in rigid motion. -/
def cylField (R : ℝ) (q : Fin 4 → ℝ) (x : X) : X :=
  axialField (fun y => q 0 * disk R y) x + crossField R q x

theorem cylField_inside {R : ℝ} {q : Fin 4 → ℝ} {x : X} (h : rsq x < R ^ 2) :
    cylField R q x = motion q x := by
  have hd : disk R (x 1, x 2) = 1 := ite_eq_left h
  rw [cylField, axialField, crossField, ite_eq_left h, motion_eq, hd]
  ext i; fin_cases i <;> simp [unitVec]

theorem disk_measurable (R : ℝ) : Measurable (disk R) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const

theorem disk_area {R : ℝ} (hR : 0 < R) :
    MemLp (disk R) 2 volume ∧ ∫ y, disk R y ^ 2 = π * R ^ 2 := by
  have hS : MeasurableSet {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < R ^ 2} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hv : (volume : Measure (ℝ × ℝ)) {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < R ^ 2} =
      ENNReal.ofReal (π * R ^ 2) := by
    have h := Complex.volume_ball (0 : ℂ) R
    have hpre : (volume : Measure (ℝ × ℝ)) {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < R ^ 2} =
        volume (Metric.ball (0 : ℂ) R) := by
      rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage hS.nullMeasurableSet]
      congr 1; ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_ball_zero_iff,
        Complex.measurableEquivRealProd_apply]
      rw [← sq_lt_sq₀ (norm_nonneg z) hR.le, Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [hpre, h, mul_comm π, ENNReal.ofReal_mul (sq_nonneg R), ENNReal.ofReal_pow hR.le]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have he : disk R = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < R ^ 2}.indicator fun _ => 1 := by
    funext y; rfl
  have he2 : (fun y => disk R y ^ 2) =
      {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < R ^ 2}.indicator fun _ => 1 := by
    funext y; rw [he]
    by_cases h : y ∈ {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < R ^ 2}
    · simp only [Set.indicator_of_mem h, one_pow]
    · simp only [Set.indicator_of_notMem h]; norm_num
  constructor
  · rw [he]
    exact memLp_indicator_const 2 hS.nullMeasurableSet 1
      (Or.inr (by rw [hv]; exact ENNReal.ofReal_ne_top))
  · rw [he2, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, Measure.real, hv,
      ENNReal.toReal_ofReal (by positivity)]

/-- The energy of the cylinder field on one period. -/
theorem cylField_facts (hl : 0 < l) {R : ℝ} (hR : 0 < R) (q : Fin 4 → ℝ) :
    ∃ u ∈ perSol l, ⇑u =ᵐ[volume.restrict (slab 0 l)] cylField R q ∧
      ‖u‖ ^ 2 = l * (π * R ^ 2) *
        (q 0 ^ 2 + 2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2) := by
  have hdm : Measurable fun y => q 0 * disk R y := (disk_measurable R).const_mul _
  have hd : MemLp (fun y => q 0 * disk R y) 2 volume := (disk_area hR).1.const_mul _
  have hA := axialField_memLp hl.le hd hdm
  obtain ⟨hCi, hCe⟩ := crossField_energy hR q hl.le
  have hC : MemLp (crossField R q) 2 ((volume : Measure X).restrict (slab 0 l)) := by
    rw [memLp_two_iff_integrable_sq_norm (crossField_measurable R q).aestronglyMeasurable]
    exact hCi
  have hF : MemLp (cylField R q) 2 ((volume : Measure X).restrict (slab 0 l)) := hA.add hC
  refine ⟨hF.toLp _, toLp_mem_perSol hF fun f hf => ?_, hF.coeFn_toLp, ?_⟩
  · obtain ⟨K, hK⟩ := hf.compact
    have hg := perTest_memLp hf
    have h1 := integral_add (integrable_inner_of_memLp hA hg) (integrable_inner_of_memLp hC hg)
    rw [axialField_test hl.le hd hdm hf, crossField_test hR q hf.smooth hK, add_zero] at h1
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [cylField, inner_add_left]
  · have hpt (x : X) : ‖cylField R q x‖ ^ 2 =
        (q 0 * disk R (x 1, x 2)) ^ 2 + ‖crossField R q x‖ ^ 2 := by
      have hz : crossField R q x 0 = 0 := by
        unfold crossField; split_ifs <;> simp
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, cylField, axialField, PiLp.add_apply, PiLp.smul_apply,
        unitVec_zero_zero, unitVec_zero_one, unitVec_zero_two, smul_eq_mul, hz]
      ring
    have hn : ‖hF.toLp (cylField R q)‖ ^ 2 = ∫ x in slab 0 l, ‖cylField R q x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    have ha := axial_sq hl.le hd hdm
    rw [hn]
    simp only [hpt]
    rw [integral_add ha.1 hCi, ha.2, hCe]
    simp only [mul_pow]
    rw [integral_const_mul, (disk_area hR).2]; ring

/-! ### Existence and uniqueness of the periodic field -/

/-- Periodic solenoidal fields that vanish in the cell. -/
def Cell.outer (C : Cell) : Submodule ℝ (PerFlow C.length) :=
  perSol C.length ⊓ perVanish C.length C.lift

theorem perVanish_inner {S : Set X} {u v : PerFlow l} (hu : u ∈ perVanish l S)
    (hv : v ∈ perVanish l Sᶜ) : ⟪u, v⟫_ℝ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  have hu' : ∀ᵐ x ∂volume.restrict (slab 0 l), x ∈ S → u x = 0 := hu
  have hv' : ∀ᵐ x ∂volume.restrict (slab 0 l), x ∈ Sᶜ → v x = 0 := hv
  filter_upwards [hu', hv'] with x h k
  by_cases hx : x ∈ S
  · simp [h hx]
  · simp [k hx]

theorem perVanish_dual {S : Set X} (hS : MeasurableSet S) :
    (perVanish l Sᶜ)ᗮ = perVanish l S := by
  refine le_antisymm ?_ fun u hu => (Submodule.mem_orthogonal' _ _).2
    fun _ hv => perVanish_inner hu hv
  intro u hu
  let w := ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _
  have hw : ⇑w =ᵐ[volume.restrict (slab 0 l)] S.indicator u := MemLp.coeFn_toLp _
  have hwm : w ∈ perVanish l Sᶜ := by
    change ∀ᵐ x ∂volume.restrict (slab 0 l), x ∈ Sᶜ → w x = 0
    filter_upwards [hw] with x he hx
    exact he.trans (Set.indicator_of_notMem hx _)
  have hsub : u - w ∈ perVanish l S := by
    change ∀ᵐ x ∂volume.restrict (slab 0 l), x ∈ S → (u - w : PerFlow l) x = 0
    filter_upwards [hw, Lp.coeFn_sub u w] with x he hs hx
    rw [hs]
    simp [he, hx]
  have he := perVanish_inner hsub hwm
  rw [inner_sub_left, Submodule.inner_left_of_mem_orthogonal hwm hu, zero_sub,
    neg_eq_zero, inner_self_eq_zero] at he
  rwa [he, sub_zero] at hsub

theorem Cell.outer_eq (C : Cell) : C.outer =
    (perGradients C.length ⊔ perVanish C.length C.liftᶜ)ᗮ := by
  rw [← Submodule.inf_orthogonal, perVanish_dual C.isOpen.measurableSet]; rfl

instance (C : Cell) : CompleteSpace C.outer := by
  have h : IsClosed (C.outer : Set (PerFlow C.length)) := by
    rw [C.outer_eq]; exact Submodule.isClosed_orthogonal _
  exact h.completeSpace_coe

theorem Cell.closure_eq (C : Cell) :
    (perGradients C.length ⊔ perVanish C.length C.liftᶜ).topologicalClosure = C.outerᗮ := by
  rw [C.outer_eq, Submodule.orthogonal_orthogonal_eq_closure]

theorem Cell.isField_iff (C : Cell) {q : Fin 4 → ℝ} {u : PerFlow C.length} : C.IsField q u ↔
    u ∈ perSol C.length ∧
      (∀ᵐ x ∂volume.restrict (slab 0 C.length), x ∈ C.lift → u x = motion q x) ∧ u ∈ C.outerᗮ := by
  rw [← C.closure_eq]
  exact ⟨fun h => ⟨h.solenoidal, h.interior, h.gradient⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem Cell.isField_unique (C : Cell) {q : Fin 4 → ℝ} {u v : PerFlow C.length}
    (hu : C.IsField q u) (hv : C.IsField q v) : u = v := by
  rw [C.isField_iff] at hu hv
  have hm : u - v ∈ C.outer := by
    refine ⟨Submodule.sub_mem _ hu.1 hv.1, ?_⟩
    change ∀ᵐ x ∂volume.restrict (slab 0 C.length), x ∈ C.lift → (u - v : PerFlow C.length) x = 0
    filter_upwards [hu.2.1, hv.2.1, Lp.coeFn_sub u v] with x h k he hx
    rw [he, Pi.sub_apply, h hx, k hx, sub_self]
  have h0 := Submodule.inner_right_of_mem_orthogonal hm (Submodule.sub_mem _ hu.2.2 hv.2.2)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- Any periodic solenoidal field with the right values in the cell projects to the field of
the motion. -/
theorem Cell.isField_project (C : Cell) {q : Fin 4 → ℝ} {v : PerFlow C.length}
    (hv : v ∈ perSol C.length)
    (hi : ∀ᵐ x ∂volume.restrict (slab 0 C.length), x ∈ C.lift → v x = motion q x) :
    C.IsField q (v - C.outer.starProjection v) := by
  rw [C.isField_iff]
  have hp := C.outer.starProjection_apply_mem v
  refine ⟨Submodule.sub_mem _ hv hp.1, ?_, C.outer.sub_starProjection_mem_orthogonal v⟩
  have hz : ∀ᵐ x ∂volume.restrict (slab 0 C.length), x ∈ C.lift →
      C.outer.starProjection v x = 0 := hp.2
  filter_upwards [hi, hz, Lp.coeFn_sub v (C.outer.starProjection v)] with x h k he hx
  rw [he, Pi.sub_apply, h hx, k hx, sub_zero]

theorem Cell.exists_field (C : Cell) (q : Fin 4 → ℝ) : ∃ u, C.IsField q u := by
  have hR : 0 < C.radius + 1 := by linarith [C.radius_pos]
  obtain ⟨v, hv, he, _⟩ := cylField_facts C.length_pos hR q
  refine ⟨_, C.isField_project hv ?_⟩
  filter_upwards [he] with x hx hm
  rw [hx]
  apply cylField_inside
  have := C.within x hm
  nlinarith [C.radius_pos]

theorem Cell.field_isField (C : Cell) (i : Fin 4) : C.IsField (Pi.single i 1) (C.field i) := by
  have h := C.exists_field (Pi.single i 1)
  rw [Cell.field, dite_eq_left h]
  exact h.choose_spec

/-- Linear combinations of the mode fields are the fields of the rigid motions. -/
theorem Cell.synth_isField (C : Cell) (q : Fin 4 → ℝ) : C.IsField q (synth C.field q) := by
  have h (i : Fin 4) := C.isField_iff.1 (C.field_isField i)
  rw [C.isField_iff]
  refine ⟨synth_mem (fun i => (h i).1) q, ?_, synth_mem (fun i => (h i).2.2) q⟩
  have hall : ∀ᵐ x ∂volume.restrict (slab 0 C.length), ∀ i, x ∈ C.lift →
      C.field i x = motion (Pi.single i 1) x := ae_all_iff.2 fun i => (h i).2.1
  have hs : ∀ᵐ x ∂volume.restrict (slab 0 C.length), ∀ i,
      (q i • C.field i : PerFlow C.length) x = q i • C.field i x :=
    ae_all_iff.2 fun i => Lp.coeFn_smul (q i) (C.field i)
  unfold synth
  filter_upwards [hall, hs, Lp.coeFn_finsetSum Finset.univ fun i => q i • C.field i]
    with x he hq hu hx
  rw [hu, Finset.sum_apply, motion]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq i, he i hx]
  congr 1
  simp [motion, Pi.single_apply, Finset.sum_ite_eq']

/-- Every rigid motion has exactly one periodic field, so the density is well defined. -/
theorem Cell.exists_unique_field (C : Cell) (q : Fin 4 → ℝ) : ∃! u, C.IsField q u := by
  obtain ⟨u, hu⟩ := C.exists_field q
  exact ⟨u, hu, fun v hv => C.isField_unique hv hu⟩

theorem Cell.density_eq (C : Cell) (ρ : ℝ) : C.density ρ = tensor (ρ / C.length) C.field := rfl

theorem Cell.density_quadratic (C : Cell) (ρ : ℝ) (q : Fin 4 → ℝ) {u : PerFlow C.length}
    (hu : C.IsField q u) : q ⬝ᵥ (C.density ρ *ᵥ q) = ρ / C.length * ‖u‖ ^ 2 := by
  rw [C.density_eq, tensor_pairing, C.isField_unique hu (C.synth_isField q),
    real_inner_self_eq_norm_sq]

/-- The period times the quadratic form of the density is twice the kinetic energy of one period:
the part of the rigid motion in the cell and the part of the field outside. -/
theorem Cell.density_form (C : Cell) {ρ : ℝ} (q : Fin 4 → ℝ)
    {u : PerFlow C.length} (hu : C.IsField q u) :
    C.length * (q ⬝ᵥ (C.density ρ *ᵥ q)) =
      ρ * (∫ x in C.cell, ‖motion q x‖ ^ 2) +
        ρ * ∫ x in slab 0 C.length \ C.lift, ‖u x‖ ^ 2 := by
  have hsq : IntegrableOn (fun x => ‖u x‖ ^ 2) (slab 0 C.length) volume :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  have hn : ‖u‖ ^ 2 = ∫ x in slab 0 C.length, ‖u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  have hsplit := integral_inter_add_sdiff C.isOpen.measurableSet hsq
  have hcell : ∫ x in slab 0 C.length ∩ C.lift, ‖u x‖ ^ 2 = ∫ x in C.cell, ‖motion q x‖ ^ 2 := by
    rw [Cell.cell, Set.inter_comm]
    refine setIntegral_congr_ae (C.isOpen.measurableSet.inter (slab_measurable _ _)) ?_
    have h := (ae_restrict_iff' (slab_measurable 0 C.length)).1 hu.interior
    filter_upwards [h] with x hx hm
    rw [hx hm.2 hm.1]
  rw [C.density_quadratic ρ q hu, hn, ← hsplit, hcell]
  field_simp [C.length_pos.ne']

theorem Cell.cell_open (C : Cell) : IsOpen C.cell := C.isOpen.inter (slab_open _ _)

theorem Cell.lift_shift (C : Cell) (j : ℤ) (x : X) : shift (j * C.length) x ∈ C.lift ↔
    x ∈ C.lift := by
  have hnat (n : ℕ) (x : X) : shift (n * C.length) x ∈ C.lift ↔ x ∈ C.lift := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
        have : shift ((n + 1 : ℕ) * C.length) x = shift C.length (shift (n * C.length) x) := by
          rw [shift_shift]; congr 1; push_cast; ring
        rw [this, C.periodic, ih]
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · exact_mod_cast hnat n x
  · have h := hnat n (shift (((-(n : ℤ) : ℤ) : ℝ) * C.length) x)
    rw [shift_shift] at h
    have h0 : (n : ℝ) * C.length + ((-(n : ℤ) : ℤ) : ℝ) * C.length = 0 := by push_cast; ring
    rw [h0, shift_zero] at h
    exact h.symm

theorem Cell.cell_nonempty (C : Cell) : C.cell.Nonempty := by
  obtain ⟨x, hx⟩ := C.nonempty
  have hw : wrap C.length x ∈ C.lift := by
    have h := (C.lift_shift (-⌊x 0 / C.length⌋) x).2 hx
    rw [wrap]; push_cast at h; rwa [neg_mul] at h
  have hb := wrap_mem_box C.length_pos x
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 C.isOpen _ hw
  set t : ℝ := min (e / 2) ((C.length - (wrap C.length x) 0) / 2) with ht
  have htpos : 0 < t := lt_min (by linarith) (by linarith [hb.2])
  refine ⟨shift t (wrap C.length x), hball ?_, ?_⟩
  · rw [mem_ball_iff_norm, shift, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one,
      Real.norm_of_nonneg htpos.le]
    linarith [min_le_left (e / 2) ((C.length - (wrap C.length x) 0) / 2)]
  · constructor
    · rw [shift_zero_coord]; linarith [hb.1]
    · rw [shift_zero_coord]
      linarith [min_le_right (e / 2) ((C.length - (wrap C.length x) 0) / 2), hb.2]

/-- The density is symmetric and positive definite when the density of the fluid is positive. -/
theorem Cell.density_posDef (C : Cell) {ρ : ℝ} (hρ : 0 < ρ) : (C.density ρ).PosDef := by
  rw [C.density_eq]
  refine tensor_pos (div_pos hρ C.length_pos) ?_
  apply Fintype.linearIndependent_iff.mpr
  intro q h i
  have h0 : synth C.field q = 0 := h
  have hf := (C.synth_isField q).interior
  rw [h0] at hf
  have hz : ∀ᵐ x ∂(volume : Measure X), x ∈ C.cell → motion q x = 0 := by
    have h1 := (ae_restrict_iff' (slab_measurable 0 C.length)).1
      (hf.and (Lp.coeFn_zero X 2 (volume.restrict (slab 0 C.length))))
    filter_upwards [h1] with x hx hm
    rw [← (hx hm.2).1 hm.1, (hx hm.2).2]; rfl
  exact congrFun (motion_zero C.cell_open C.cell_nonempty hz) i

/-- Kelvin's principle on one period. -/
theorem Cell.kelvin (C : Cell) {q : Fin 4 → ℝ} {u v : PerFlow C.length} (hu : C.IsField q u)
    (hv : v ∈ perSol C.length)
    (hi : ∀ᵐ x ∂volume.restrict (slab 0 C.length), x ∈ C.lift → v x = motion q x) :
    ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [C.isField_unique hu (C.isField_project hv hi)]
  have h := C.outer.norm_sq_eq_add_norm_sq_starProjection v
  rw [Submodule.starProjection_orthogonal_val] at h
  nlinarith [sq_nonneg ‖C.outer.starProjection v‖]

end Wake
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Slices
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l : ℝ}

/-- The translate of a point into the first period. -/
def wrap (l : ℝ) (x : X) : X := shift (-(⌊x 0 / l⌋ * l)) x

/-- Periodic extension of a field given on one period. -/
def perExt (l : ℝ) (u : X → X) (x : X) : X := u (wrap l x)

theorem floor_of_box (hl : 0 < l) {j : ℤ} {x : X} (hx : x ∈ box (j * l) ((j + 1) * l)) :
    ⌊x 0 / l⌋ = j := by
  rw [Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hl).2 hx.1, (div_lt_iff₀ hl).2 hx.2⟩

theorem wrap_of_box (hl : 0 < l) {j : ℤ} {x : X} (hx : x ∈ box (j * l) ((j + 1) * l)) :
    wrap l x = shift (-(j * l)) x := by
  rw [wrap, floor_of_box hl hx]

theorem box_zero_eq : box 0 l = box (((0 : ℤ) : ℝ) * l) ((((0 : ℤ) : ℝ) + 1) * l) := by simp

theorem wrap_box (hl : 0 < l) {x : X} (hx : x ∈ box 0 l) : wrap l x = x := by
  rw [box_zero_eq] at hx
  rw [wrap_of_box hl hx]; simp

theorem mem_box_floor (hl : 0 < l) (x : X) :
    x ∈ box (⌊x 0 / l⌋ * l) ((⌊x 0 / l⌋ + 1) * l) :=
  ⟨(le_div_iff₀ hl).1 (Int.floor_le _), (div_lt_iff₀ hl).1 (Int.lt_floor_add_one _)⟩

theorem wrap_mem_box (hl : 0 < l) (x : X) : wrap l x ∈ box 0 l := by
  have h := mem_box_floor hl x
  constructor
  · simp only [wrap, shift_zero_coord]; linarith [h.1]
  · simp only [wrap, shift_zero_coord]; nlinarith [h.2]

theorem wrap_shift (hl : 0 < l) (j : ℤ) (x : X) : wrap l (shift (j * l) x) = wrap l x := by
  have hf : ⌊(shift (j * l) x) 0 / l⌋ = ⌊x 0 / l⌋ + j := by
    rw [shift_zero_coord, add_div, mul_div_cancel_right₀ _ hl.ne', Int.floor_add_intCast]
  rw [wrap, hf, shift_shift, wrap]
  congr 1; push_cast; ring

theorem perExt_shift (hl : 0 < l) (u : X → X) (j : ℤ) (x : X) :
    perExt l u (shift (j * l) x) = perExt l u x := by rw [perExt, wrap_shift hl, perExt]

theorem perExt_box (hl : 0 < l) (u : X → X) {x : X} (hx : x ∈ box 0 l) :
    perExt l u x = u x := by rw [perExt, wrap_box hl hx]

theorem box_shift (j : ℤ) (_hl : 0 < l) :
    shift (j * l) ⁻¹' box (j * l) ((j + 1) * l) = box 0 l := by
  ext x
  simp only [box, Set.mem_preimage, Set.mem_ofPred_eq, shift_zero_coord]
  constructor
  · rintro ⟨h, k⟩; constructor <;> nlinarith
  · rintro ⟨h, k⟩; constructor <;> nlinarith

theorem box_cover (hl : 0 < l) : (⋃ j : ℤ, box (j * l) ((j + 1) * l)) = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨_, mem_box_floor hl x⟩

theorem box_disjoint (hl : 0 < l) :
    Pairwise (Function.onFun Disjoint fun j : ℤ => box (j * l) ((j + 1) * l)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hy
  exact hij ((floor_of_box hl hx).symm.trans (floor_of_box hl hy))

theorem wrap_measurable (l : ℝ) : Measurable (wrap l) := by
  have h : Measurable (fun x : X => (⌊x 0 / l⌋ : ℤ)) :=
    ((coord_measurable 0).div_const l).floor
  have h2 : Measurable (fun x : X => (-((⌊x 0 / l⌋ : ℝ) * l)) • (unitVec 0 : X)) :=
    (((measurable_from_top (f := fun j : ℤ => (j : ℝ))).comp h).mul_const l).neg.smul_const _
  exact measurable_id.add h2

/-- A property that holds almost everywhere on one period holds almost everywhere after
wrapping. -/
theorem ae_wrap (hl : 0 < l) {p : X → Prop}
    (h : ∀ᵐ x ∂(volume : Measure X).restrict (slab 0 l), p x) : ∀ᵐ x ∂(volume : Measure X),
    p (wrap l x) := by
  have hbox (j : ℤ) : ∀ᵐ x ∂(volume : Measure X), x ∈ box (j * l) ((j + 1) * l) →
      p (wrap l x) := by
    rw [← restrict_box, ae_restrict_iff' (box_measurable 0 l)] at h
    have h2 := (shift_mp (-(j * l))).quasiMeasurePreserving.ae h
    filter_upwards [h2] with x hx hxj
    rw [wrap_of_box hl hxj]
    apply hx
    have := wrap_mem_box hl x
    rwa [wrap_of_box hl hxj] at this
  filter_upwards [ae_all_iff.2 hbox] with x hx
  exact hx _ (mem_box_floor hl x)

/-- Integral over space as a sum over periods. -/
theorem hasSum_periods (hl : 0 < l) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Integrable f volume) :
    HasSum (fun j : ℤ => ∫ x in box 0 l, f (shift (j * l) x)) (∫ x, f x) := by
  have h := hasSum_integral_iUnion (μ := (volume : Measure X)) (f := f)
    (s := fun j : ℤ => box (j * l) ((j + 1) * l)) (fun j => box_measurable _ _)
    (box_disjoint hl) (by rw [box_cover hl]; exact hf.integrableOn)
  rw [box_cover hl, setIntegral_univ] at h
  convert h using 2 with j
  rw [← box_shift j hl]
  exact setIntegral_shift _ f _

/-! ### Square integrability on finitely many periods -/

theorem perExt_aesm (_hl : 0 < l) (u : PerFlow l) :
    StronglyMeasurable (perExt l u) :=
  (Lp.stronglyMeasurable u).comp_measurable (wrap_measurable l)

theorem perFlow_sq (u : PerFlow l) :
    IntegrableOn (fun x => ‖u x‖ ^ 2) (box 0 l) (volume : Measure X) ∧
      ∫ x in box 0 l, ‖u x‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [IntegrableOn, restrict_box]
  refine ⟨(Lp.memLp u).integrable_norm_pow (by norm_num), ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem perExt_box_sq (hl : 0 < l) (u : PerFlow l) (j : ℤ) :
    IntegrableOn (fun x => ‖perExt l u x‖ ^ 2) (box (j * l) ((j + 1) * l)) (volume : Measure X) ∧
      ∫ x in box (j * l) ((j + 1) * l), ‖perExt l u x‖ ^ 2 = ‖u‖ ^ 2 := by
  have he : Set.EqOn (fun x => ‖perExt l u (shift (j * l) x)‖ ^ 2) (fun x => ‖u x‖ ^ 2)
      (box 0 l) := fun x hx => by
    simp only [perExt_shift hl, perExt_box hl _ hx]
  constructor
  · rw [← (shift_mp (j * l)).integrableOn_comp_preimage (shift_emb _), box_shift j hl]
    exact (integrableOn_congr_fun he (box_measurable _ _)).2 (perFlow_sq u).1
  · rw [← setIntegral_shift (j * l), box_shift j hl, setIntegral_congr_fun (box_measurable _ _) he]
    exact (perFlow_sq u).2

theorem box_succ (hl : 0 < l) (j : ℤ) (n : ℕ) :
    box (j * l) ((j + ((n + 1 : ℕ) : ℝ)) * l) =
      box (j * l) ((j + (n : ℝ)) * l) ∪
        box (((j + n : ℤ) : ℝ) * l) ((((j + n : ℤ) : ℝ) + 1) * l) := by
  ext x
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnl : 0 ≤ (n : ℝ) * l := by positivity
  simp only [box, Set.mem_union, Set.mem_ofPred_eq]
  push_cast
  constructor
  · rintro ⟨h, k⟩
    rcases lt_or_ge (x 0) ((j + (n : ℝ)) * l) with h2 | h2
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨h2, by linarith⟩
  · rintro (⟨h, k⟩ | ⟨h, k⟩)
    · exact ⟨h, by nlinarith⟩
    · exact ⟨by nlinarith, by linarith⟩

theorem perExt_boxes_sq (hl : 0 < l) (u : PerFlow l) (j : ℤ) (n : ℕ) :
    IntegrableOn (fun x => ‖perExt l u x‖ ^ 2) (box (j * l) ((j + (n : ℝ)) * l))
        (volume : Measure X) ∧
      ∫ x in box (j * l) ((j + (n : ℝ)) * l), ‖perExt l u x‖ ^ 2 = n * ‖u‖ ^ 2 := by
  induction n with
  | zero =>
      have h : box (j * l) ((j + ((0 : ℕ) : ℝ)) * l) = ∅ := by
        ext x; simp [box]
      rw [h]; simp
  | succ n ih =>
      have hd : Disjoint (box (j * l) ((j + (n : ℝ)) * l))
          (box (((j + n : ℤ) : ℝ) * l) ((((j + n : ℤ) : ℝ) + 1) * l)) := by
        rw [Set.disjoint_left]
        rintro x ⟨_, h⟩ ⟨k, _⟩
        push_cast at k
        exact absurd h (not_lt.2 k)
      have h := perExt_box_sq hl u (j + n)
      rw [box_succ hl]
      refine ⟨ih.1.union h.1, ?_⟩
      rw [setIntegral_union hd (box_measurable _ _) ih.1 h.1, ih.2, h.2]
      push_cast; ring

theorem perExt_memLp (hl : 0 < l) (u : PerFlow l) (a b : ℝ) :
    MemLp (perExt l u) 2 ((volume : Measure X).restrict (box a b)) := by
  rw [memLp_two_iff_integrable_sq_norm (perExt_aesm hl u).aestronglyMeasurable]
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - ⌊a / l⌋ * l) / l)
  refine (perExt_boxes_sq hl u ⌊a / l⌋ n).1.mono_set ?_
  intro x hx
  have h1 : (⌊a / l⌋ : ℝ) * l ≤ a := (le_div_iff₀ hl).1 (Int.floor_le _)
  have h2 : b - ⌊a / l⌋ * l ≤ n * l := (div_le_iff₀ hl).1 hn
  exact ⟨h1.trans hx.1, by nlinarith [hx.2]⟩

theorem integrable_inner_of_memLp {μ : Measure X} {f g : X → X} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => ⟪f x, g x⟫_ℝ) μ := by
  have h := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine h.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x ha hb
  rw [ha, hb]

/-- A compactly supported function vanishes outside a box and far from the axis. -/
theorem support_box {E : Type*} [Zero E] {f : X → E} (hc : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, f x ≠ 0 → -R < x 0 ∧ x 0 < R ∧ rsq x < R ^ 2 := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : X)
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  have h := hR (subset_tsupport f hx)
  rw [mem_ball_zero_iff] at h
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hlt : ‖x‖ < max R 1 := h.trans_le (le_max_left _ _)
  have hs : ‖x‖ ^ 2 < (max R 1) ^ 2 := by
    apply pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  have h0 : x 0 ^ 2 < (max R 1) ^ 2 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 := abs_lt.1 (abs_lt_of_sq_lt_sq h0 (by positivity))
  exact ⟨h1.1, h1.2, by unfold rsq; nlinarith [sq_nonneg (x 0)]⟩

/-- Products of a periodic field with a bounded function of compact support. -/
theorem perExt_integrable (hl : 0 < l) (u : PerFlow l) {g : X → X} (hg : MemLp g 2 volume)
    (hc : HasCompactSupport g) : Integrable (fun x => ⟪perExt l u x, g x⟫_ℝ) volume := by
  obtain ⟨R, hR, hs⟩ := support_box hc
  have h : IntegrableOn (fun x => ⟪perExt l u x, g x⟫_ℝ) (box (-R) R) volume :=
    integrable_inner_of_memLp (perExt_memLp hl u (-R) R) (hg.restrict _)
  rw [← integrableOn_univ]
  refine h.of_forall_sdiff_eq_zero MeasurableSet.univ fun x hx => ?_
  have : g x = 0 := by
    by_contra hne
    have := hs x hne
    exact hx.2 ⟨this.1.le, this.2.1⟩
  simp [this]

theorem grad_compact {φ : X → ℝ} (hc : HasCompactSupport φ) : HasCompactSupport (grad φ) := by
  refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  by_contra h
  exact hx (by ext i; simp [grad, fderiv_of_notMem_tsupport ℝ h])

/-! ### Periodic solenoidal fields are weakly solenoidal in space -/

/-- The sum of all translates of a test function. -/
def periodize (l : ℝ) (ψ : X → ℝ) (x : X) : ℝ := ∑' j : ℤ, ψ (shift (j * l) x)

theorem periodize_finite (hl : 0 < l) {ψ : X → ℝ} (hc : HasCompactSupport ψ) (K : ℝ) :
    ∃ s : Finset ℤ, ∀ x : X, |x 0| < K → ∀ j ∉ s, ψ (shift (j * l) x) = 0 ∧
      grad ψ (shift (j * l) x) = 0 := by
  obtain ⟨R, hR, hs⟩ := support_box hc
  obtain ⟨R', hR', hs'⟩ := support_box (grad_compact hc)
  obtain ⟨n, hn⟩ := exists_nat_ge ((max R R' + K) / l)
  have hn' : max R R' + K ≤ n * l := (div_le_iff₀ hl).1 hn
  refine ⟨Finset.Icc (-(n : ℤ)) n, fun x hx j hj => ?_⟩
  have hbig : (n : ℝ) < |(j : ℝ)| := by
    rw [Finset.mem_Icc, ← abs_le, not_le] at hj
    exact_mod_cast hj
  have hfar : max R R' ≤ |x 0 + j * l| := by
    have h1 : |(j : ℝ) * l| - |x 0| ≤ |x 0 + j * l| := by
      have := abs_sub_abs_le_abs_sub ((j : ℝ) * l) (-(x 0))
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      exact this
    rw [abs_mul, abs_of_pos hl] at h1
    nlinarith
  constructor
  · by_contra h
    have h2 := hs _ h
    rw [shift_zero_coord] at h2
    exact absurd (abs_lt.2 ⟨h2.1, h2.2.1⟩) (not_lt.2 ((le_max_left _ _).trans hfar))
  · by_contra h
    have h2 := hs' _ h
    rw [shift_zero_coord] at h2
    exact absurd (abs_lt.2 ⟨h2.1, h2.2.1⟩) (not_lt.2 ((le_max_right _ _).trans hfar))

theorem periodize_local (hl : 0 < l) {ψ : X → ℝ} (hc : HasCompactSupport ψ) (K : ℝ) :
    ∃ s : Finset ℤ, (∀ x : X, |x 0| < K → ∀ j ∉ s, ψ (shift (j * l) x) = 0 ∧
      grad ψ (shift (j * l) x) = 0) ∧
      ∀ x : X, |x 0| < K → periodize l ψ =ᶠ[𝓝 x] fun y => ∑ j ∈ s, ψ (shift (j * l) y) := by
  obtain ⟨s, hs⟩ := periodize_finite hl hc K
  refine ⟨s, hs, fun x hx => ?_⟩
  have ho : IsOpen {y : X | |y 0| < K} := isOpen_lt (coord_continuous 0).abs continuous_const
  filter_upwards [ho.mem_nhds hx] with y hy
  exact tsum_eq_sum fun j hj => (hs y hy j hj).1

theorem periodize_test (hl : 0 < l) {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : PeriodicTest l (periodize l ψ) where
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨s, _, he⟩ := periodize_local hl hc (|x 0| + 1)
    refine ContDiffAt.congr_of_eventuallyEq ?_ (he x (by linarith))
    exact (ContDiff.sum fun j _ => hψ.comp (shift_contDiff _)).contDiffAt
  periodic := fun x => by
    unfold periodize
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ => ψ (shift (j * l) x))]
    refine tsum_congr fun j => ?_
    rw [shift_shift]
    congr 2
    simp only [Equiv.coe_addRight]; push_cast; ring
  compact := by
    obtain ⟨R, _, hs⟩ := support_box hc
    refine ⟨R ^ 2, fun x hx => ?_⟩
    unfold periodize
    rw [← tsum_zero (α := ℝ) (β := ℤ)]
    refine tsum_congr fun j => ?_
    by_contra h
    have := (hs _ h).2.2
    rw [rsq_shift] at this
    linarith

theorem grad_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (x : X) : grad (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, grad (f i) x := by
  ext k
  simp only [grad, WithLp.ofLp_sum, Finset.sum_apply]
  rw [fderiv_fun_sum fun i _ => (hf i) x]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ (unitVec k)) _ _

/-- A periodic solenoidal field, extended to space, is weakly solenoidal. -/
theorem per_solenoidal (hl : 0 < l) {u : PerFlow l} (hu : u ∈ perSol l) {ψ : X → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, ⟪perExt l u x, grad ψ x⟫_ℝ = 0 := by
  obtain ⟨s, hs, he⟩ := periodize_local hl hc (l + 1)
  have hbox : ∀ x ∈ box 0 l, |x 0| < l + 1 := fun x hx => by
    rw [abs_of_nonneg hx.1]; linarith [hx.2]
  have hgrad : ∀ x ∈ box 0 l, grad (periodize l ψ) x = ∑ j ∈ s, grad ψ (shift (j * l) x) := by
    intro x hx
    have h1 : grad (periodize l ψ) x = grad (fun y => ∑ j ∈ s, ψ (shift (j * l) y)) x := by
      unfold grad; rw [(he x (hbox x hx)).fderiv_eq]
    rw [h1, grad_sum (f := fun j y => ψ (shift (j * l) y)) s fun j =>
      (hψ.comp (shift_contDiff _)).differentiable (by simp)]
    exact Finset.sum_congr rfl fun j _ => grad_comp_shift ψ _ x
  have hint := perExt_integrable hl u (grad_memLp hψ hc) (grad_compact hc)
  have hterm (j : ℤ) : ∫ x in box 0 l, ⟪perExt l u (shift (j * l) x), grad ψ (shift (j * l) x)⟫_ℝ =
      ∫ x in box 0 l, ⟪u x, grad ψ (shift (j * l) x)⟫_ℝ :=
    setIntegral_congr_fun (box_measurable _ _) fun x hx => by
      simp only [perExt_shift hl, perExt_box hl _ hx]
  have hzero : ∀ j ∉ s, ∫ x in box 0 l, ⟪perExt l u (shift (j * l) x),
      grad ψ (shift (j * l) x)⟫_ℝ = 0 := fun j hj =>
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [(hs x (hbox x hx) j hj).2, inner_zero_right]
  have hsum := (hasSum_periods hl hint).unique (hasSum_sum_of_ne_finset_zero hzero)
  rw [hsum]
  have hmem : MemLp (grad (periodize l ψ)) 2 ((volume : Measure X).restrict (slab 0 l)) := by
    have h1 : MemLp (fun x => ∑ j ∈ s, grad ψ (shift (j * l) x)) 2
        ((volume : Measure X).restrict (slab 0 l)) :=
      (memLp_finsetSum s fun j _ =>
        (grad_memLp hψ hc).comp_measurePreserving (shift_mp (j * l))).restrict _
    refine h1.ae_eq ?_
    rw [← restrict_box]
    filter_upwards [ae_restrict_mem (box_measurable 0 l)] with x hx
    exact (hgrad x hx).symm
  have hz := (Submodule.mem_orthogonal' _ _).1 hu (hmem.toLp _)
    (Submodule.subset_span ⟨_, periodize_test hl hψ hc, hmem.coeFn_toLp⟩)
  rw [L2.inner_def] at hz
  refine Eq.trans ?_ hz
  have hi (j : ℤ) : Integrable (fun x => ⟪u x, grad ψ (shift (j * l) x)⟫_ℝ)
      ((volume : Measure X).restrict (slab 0 l)) :=
    integrable_inner_of_memLp (Lp.memLp u)
      (((grad_memLp hψ hc).comp_measurePreserving (shift_mp (j * l))).restrict _)
  have hset (j : ℤ) : ∫ x in box 0 l, ⟪u x, grad ψ (shift (j * l) x)⟫_ℝ =
      ∫ x in slab 0 l, ⟪u x, grad ψ (shift (j * l) x)⟫_ℝ :=
    setIntegral_congr_set (box_ae_slab 0 l)
  rw [Finset.sum_congr rfl fun j _ => (hterm j).trans (hset j),
    ← integral_finsetSum s fun j _ => hi j]
  apply integral_congr_ae
  filter_upwards [hmem.coeFn_toLp, ae_restrict_mem (slab_measurable 0 l)] with x h1 h2
  rw [h1, hgrad x ⟨h2.1.le, h2.2⟩, inner_sum]

end Wake
end

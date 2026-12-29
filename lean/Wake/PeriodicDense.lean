-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.PerField
public import Wake.Harmonic
public import Vortex.WakeDivergence
public import Vortex.Solenoidal

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

variable {l : ℝ}

/-! ### Smooth solenoidal fields of compact support -/

/-- A smooth solenoidal field of compact support. -/
structure SolTest (g : X → X) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  div : ∀ x, Swirl.div g x = 0

theorem div_curl_zero {A : X → X} (hA : ContDiff ℝ ∞ A) (x : X) :
    Swirl.div (Vortex.curl A) x = 0 := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ A) := (contDiff_infty_iff_fderiv.mp hA).2
  have hD : HasFDerivAt (fderiv ℝ A) (fderiv ℝ (fderiv ℝ A) x) x :=
    (hd.differentiable (by simp) x).hasFDerivAt
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ A) x v w = fderiv ℝ (fderiv ℝ A) x w v := by
    have : IsSymmSndFDerivAt ℝ A x := by
      apply hA.contDiffAt.isSymmSndFDerivAt
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
    exact fun v w => this v w
  have hc : HasFDerivAt (Vortex.curl A) (∑ i : Axis, (CurlTests.crossB (unitVec i)).comp
      ((ContinuousLinearMap.apply ℝ X (unitVec i)).comp (fderiv ℝ (fderiv ℝ A) x))) x := by
    have h1 : Vortex.curl A = fun y => ∑ i : Axis,
        CurlTests.crossB (unitVec i) (fderiv ℝ A y (unitVec i)) := rfl
    rw [h1]
    exact HasFDerivAt.fun_sum fun i _ => (CurlTests.crossB (unitVec i)).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ X (unitVec i)).hasFDerivAt.comp x hD)
  unfold Swirl.div
  rw [hc.fderiv]
  change ∑ k : Axis, (∑ i : Axis, (CurlTests.crossB (unitVec i)).comp
      ((ContinuousLinearMap.apply ℝ X (unitVec i)).comp (fderiv ℝ (fderiv ℝ A) x)))
      (unitVec k) k = 0
  have h10 := hs (unitVec 1) (unitVec 0)
  have h20 := hs (unitVec 2) (unitVec 0)
  have h21 := hs (unitVec 2) (unitVec 1)
  simp +decide [Fin.sum_univ_three, CurlTests.crossB_apply, CurlTests.cross0, CurlTests.cross1,
    CurlTests.cross2, CurlTests.unit_coord, h10, h20, h21]
  ring

theorem curl_test {A : X → X} (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) :
    SolTest (Vortex.curl A) where
  smooth := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ A) := (contDiff_infty_iff_fderiv.mp hA).2
    have h1 : Vortex.curl A = fun y => ∑ i : Axis,
        CurlTests.crossB (unitVec i) (fderiv ℝ A y (unitVec i)) := rfl
    rw [h1]
    exact ContDiff.sum fun i _ => (CurlTests.crossB (unitVec i)).contDiff.comp
      (hd.clm_apply contDiff_const)
  compact := by
    refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra h
    exact hx (by simp [Vortex.curl, fderiv_of_notMem_tsupport ℝ h, cross])
  div := div_curl_zero hA

theorem SolTest.zero : SolTest fun _ => 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, fun x => by simp [Swirl.div]⟩

theorem SolTest.add {f g : X → X} (hf : SolTest f) (hg : SolTest g) :
    SolTest fun x => f x + g x := by
  refine ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact, fun x => ?_⟩
  have h := fderiv_fun_add (hf.smooth.differentiable (by simp) x)
    (hg.smooth.differentiable (by simp) x)
  have h1 := hf.div x
  have h2 := hg.div x
  unfold Swirl.div at h1 h2 ⊢
  rw [h]
  have h3 : ∀ i : Fin 3, (fderiv ℝ f x + fderiv ℝ g x) (EuclideanSpace.single i 1) i =
      fderiv ℝ f x (EuclideanSpace.single i 1) i + fderiv ℝ g x (EuclideanSpace.single i 1) i :=
    fun _ => rfl
  simp only [h3, Finset.sum_add_distrib, h1, h2, add_zero]

theorem SolTest.smul {f : X → X} (hf : SolTest f) (c : ℝ) : SolTest fun x => c • f x := by
  refine ⟨hf.smooth.const_smul c, hf.compact.smul_left (f := fun _ => c), fun x => ?_⟩
  have h := fderiv_fun_const_smul (hf.smooth.differentiable (by simp) x) c
  have h1 := hf.div x
  unfold Swirl.div at h1 ⊢
  rw [h]
  have h3 : ∀ i : Fin 3, (c • fderiv ℝ f x) (EuclideanSpace.single i 1) i =
      c * fderiv ℝ f x (EuclideanSpace.single i 1) i := fun _ => rfl
  simp only [h3, ← Finset.mul_sum, h1, mul_zero]

theorem SolTest.shift {f : X → X} (hf : SolTest f) (a : ℝ) :
    SolTest fun x => f (Wake.shift a x) := by
  refine ⟨hf.smooth.comp (shift_contDiff a), compact_comp_shift hf.compact a, fun x => ?_⟩
  unfold Swirl.div
  rw [fderiv_comp_shift]
  exact hf.div _

theorem SolTest.sum {ι : Type*} (s : Finset ι) {f : ι → X → X} (hf : ∀ i, SolTest (f i)) :
    SolTest fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SolTest.zero
  | insert i s hi ih =>
      have h := (hf i).add ih
      simpa only [Finset.sum_insert hi] using h

theorem SolTest.memLp {g : X → X} (hg : SolTest g) : MemLp g 2 (volume : Measure X) :=
  hg.smooth.continuous.memLp_of_hasCompactSupport hg.compact

/-- A solenoidal test field is orthogonal to every smooth gradient. -/
theorem SolTest.inner_grad {g : X → X} (hg : SolTest g) {f : X → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∫ x, ⟪g x, grad f x⟫_ℝ = 0 := by
  obtain ⟨R, hR⟩ := hg.compact.isBounded.subset_ball (0 : X)
  let D : Region := ⟨Metric.ball 0 (max R 1), Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self (by positivity)⟩, Metric.isBounded_ball⟩
  obtain ⟨η⟩ := D.has_cutoff
  have hφ : ContDiff ℝ ∞ fun x => η.value x * f x := η.smooth.mul hf
  have hc : HasCompactSupport fun x => η.value x * f x := η.compact.mul_right
  have h := WakeDivergence.integral_inner_grad (f := g) (φ := fun x => η.value x * f x)
    (hg.smooth.of_le (WithTop.coe_le_coe.mpr le_top))
    (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hc
  have hd : ∀ x, WakeDivergence.div g x = 0 := hg.div
  simp only [hd, zero_mul, integral_zero, neg_zero] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  by_cases hx : x ∈ tsupport g
  · have hxD : x ∈ closure D.set :=
      subset_closure (Metric.ball_subset_ball (le_max_left _ _) (hR hx))
    have he : (fun x => η.value x * f x) =ᶠ[𝓝 x] f := by
      filter_upwards [η.near x hxD] with y hy; rw [hy, one_mul]
    rw [real_inner_comm]
    congr 1
    unfold grad; rw [he.fderiv_eq]
  · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left, inner_zero_right]

/-! ### Sums over all translates -/

/-- The sum of all translates of a field. -/
def perSum (l : ℝ) (g : X → X) (x : X) : X := ∑' j : ℤ, g (shift (j * l) x)

theorem translates_finite (hl : 0 < l) {E : Type*} [Zero E] {g : X → E}
    (hc : HasCompactSupport g) (K : ℝ) :
    ∃ s : Finset ℤ, ∀ x : X, |x 0| < K → ∀ j ∉ s, g (shift (j * l) x) = 0 := by
  obtain ⟨R, hR, hs⟩ := support_box hc
  obtain ⟨n, hn⟩ := exists_nat_ge ((R + K) / l)
  have hn' : R + K ≤ n * l := (div_le_iff₀ hl).1 hn
  refine ⟨Finset.Icc (-(n : ℤ)) n, fun x hx j hj => ?_⟩
  have hbig : (n : ℝ) < |(j : ℝ)| := by
    rw [Finset.mem_Icc, ← abs_le, not_le] at hj
    exact_mod_cast hj
  by_contra h
  have h2 := hs _ h
  rw [shift_zero_coord] at h2
  have h3 : |x 0 + j * l| < R := abs_lt.2 ⟨h2.1, h2.2.1⟩
  have h1 : |(j : ℝ) * l| - |x 0| ≤ |x 0 + j * l| := by
    have := abs_sub_abs_le_abs_sub ((j : ℝ) * l) (-(x 0))
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    exact this
  rw [abs_mul, abs_of_pos hl] at h1
  nlinarith

theorem perSum_local (hl : 0 < l) {g : X → X} (hc : HasCompactSupport g) (K : ℝ) :
    ∃ s : Finset ℤ, ∀ x : X, |x 0| < K → perSum l g x = ∑ j ∈ s, g (shift (j * l) x) := by
  obtain ⟨s, hs⟩ := translates_finite hl hc K
  exact ⟨s, fun x hx => tsum_eq_sum fun j hj => hs x hx j hj⟩

theorem slab_small {x : X} (hx : x ∈ slab 0 l) : |x 0| < l := by
  rw [abs_of_pos hx.1]; exact hx.2

theorem perSum_memLp (hl : 0 < l) {g : X → X} (hg : MemLp g 2 (volume : Measure X))
    (hc : HasCompactSupport g) :
    MemLp (perSum l g) 2 ((volume : Measure X).restrict (slab 0 l)) := by
  obtain ⟨s, hs⟩ := perSum_local hl hc l
  have h1 : MemLp (fun x => ∑ j ∈ s, g (shift (j * l) x)) 2
      ((volume : Measure X).restrict (slab 0 l)) :=
    (memLp_finsetSum s fun j _ => hg.comp_measurePreserving (shift_mp (j * l))).restrict _
  refine h1.ae_eq ?_
  filter_upwards [ae_restrict_mem (slab_measurable 0 l)] with x hx
  exact (hs x (slab_small hx)).symm

/-- The pairing of a periodic field with a field of compact support, folded to one period. -/
theorem unfold_inner (hl : 0 < l) (u : PerFlow l) {g : X → X}
    (hg : MemLp g 2 (volume : Measure X)) (hc : HasCompactSupport g) :
    ∫ x, ⟪perExt l u x, g x⟫_ℝ = ∫ x in slab 0 l, ⟪u x, perSum l g x⟫_ℝ := by
  obtain ⟨s, hs⟩ := translates_finite hl hc (l + 1)
  have hbox : ∀ x ∈ box 0 l, |x 0| < l + 1 := fun x hx => by
    rw [abs_of_nonneg hx.1]; linarith [hx.2]
  have hterm (j : ℤ) : ∫ x in box 0 l, ⟪perExt l u (shift (j * l) x), g (shift (j * l) x)⟫_ℝ =
      ∫ x in box 0 l, ⟪u x, g (shift (j * l) x)⟫_ℝ :=
    setIntegral_congr_fun (box_measurable _ _) fun x hx => by
      simp only [perExt_shift hl, perExt_box hl _ hx]
  have hzero : ∀ j ∉ s, ∫ x in box 0 l, ⟪perExt l u (shift (j * l) x),
      g (shift (j * l) x)⟫_ℝ = 0 := fun j hj =>
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [hs x (hbox x hx) j hj, inner_zero_right]
  have hsum := (hasSum_periods hl (perExt_integrable hl u hg hc)).unique
    (hasSum_sum_of_ne_finset_zero hzero)
  rw [hsum]
  have hi (j : ℤ) : Integrable (fun x => ⟪u x, g (shift (j * l) x)⟫_ℝ)
      ((volume : Measure X).restrict (slab 0 l)) :=
    integrable_inner_of_memLp (Lp.memLp u)
      ((hg.comp_measurePreserving (shift_mp (j * l))).restrict _)
  have hset (j : ℤ) : ∫ x in box 0 l, ⟪u x, g (shift (j * l) x)⟫_ℝ =
      ∫ x in slab 0 l, ⟪u x, g (shift (j * l) x)⟫_ℝ :=
    setIntegral_congr_set (box_ae_slab 0 l)
  rw [Finset.sum_congr rfl fun j _ => (hterm j).trans (hset j),
    ← integral_finsetSum s fun j _ => hi j]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (slab_measurable 0 l)] with x hx
  rw [← inner_sum, perSum, tsum_eq_sum fun j hj => hs x (hbox x ⟨hx.1.le, hx.2⟩) j hj]

/-! ### Density -/

/-- The periodic sums of solenoidal test fields. -/
def sums (hl : 0 < l) : Submodule ℝ (PerFlow l) where
  carrier := {w | ∃ g, SolTest g ∧ ⇑w =ᵐ[volume.restrict (slab 0 l)] perSum l g}
  zero_mem' := by
    refine ⟨_, SolTest.zero, ?_⟩
    filter_upwards [Lp.coeFn_zero X 2 (volume.restrict (slab 0 l))] with x hx
    rw [hx]; simp [perSum]
  add_mem' := by
    rintro v w ⟨f, hf, hv⟩ ⟨g, hg, hw⟩
    refine ⟨_, hf.add hg, ?_⟩
    obtain ⟨s, hs⟩ := translates_finite hl hf.compact l
    obtain ⟨t, ht⟩ := translates_finite hl hg.compact l
    filter_upwards [hv, hw, Lp.coeFn_add v w, ae_restrict_mem (slab_measurable 0 l)]
      with x h1 h2 h3 hx
    rw [h3, Pi.add_apply, h1, h2, perSum, perSum, perSum]
    exact (Summable.tsum_add
      (summable_of_ne_finset_zero (s := s) fun j hj => hs x (slab_small hx) j hj)
      (summable_of_ne_finset_zero (s := t) fun j hj => ht x (slab_small hx) j hj)).symm
  smul_mem' := by
    rintro c v ⟨f, hf, hv⟩
    refine ⟨_, hf.smul c, ?_⟩
    obtain ⟨s, hs⟩ := translates_finite hl hf.compact l
    filter_upwards [hv, Lp.coeFn_smul c v, ae_restrict_mem (slab_measurable 0 l)] with x h1 h2 hx
    rw [h2, Pi.smul_apply, h1, perSum, perSum,
      tsum_eq_sum (s := s) fun j hj => hs x (slab_small hx) j hj,
      tsum_eq_sum (s := s) fun j hj => by rw [hs x (slab_small hx) j hj, smul_zero],
      Finset.smul_sum]

theorem sums_le (hl : 0 < l) : sums hl ≤ perSol l := by
  rintro w ⟨g, hg, hw⟩
  rw [mem_perSol_iff]
  intro f hf
  have hgr := perTest_memLp hf
  have h := unfold_inner hl (hgr.toLp _) hg.memLp hg.compact
  have h1 : ∫ x, ⟪perExt l (hgr.toLp _) x, g x⟫_ℝ = ∫ x, ⟪g x, grad f x⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [ae_wrap hl hgr.coeFn_toLp] with x hx
    rw [perExt, hx, real_inner_comm]
    congr 1
    have hp : ∀ x, grad f (shift l x) = grad f x := fun x => by
      rw [← grad_comp_shift]; congr 1; funext y; exact hf.periodic y
    have hnat (n : ℕ) (x : X) : grad f (shift (n * l) x) = grad f x := by
      induction n generalizing x with
      | zero => simp
      | succ n ih =>
          have : shift ((n + 1 : ℕ) * l) x = shift l (shift (n * l) x) := by
            rw [shift_shift]; congr 1; push_cast; ring
          rw [this, hp, ih]
    have hint (j : ℤ) : grad f (shift (j * l) x) = grad f x := by
      obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
      · exact_mod_cast hnat n x
      · have h := hnat n (shift (((-(n : ℤ) : ℤ) : ℝ) * l) x)
        rw [shift_shift] at h
        have h0 : (n : ℝ) * l + ((-(n : ℤ) : ℤ) : ℝ) * l = 0 := by push_cast; ring
        rw [h0, shift_zero] at h
        exact h.symm
    have h2 := hint (-⌊x 0 / l⌋)
    rw [wrap]
    push_cast at h2
    rwa [neg_mul] at h2
  rw [h1, hg.inner_grad hf.smooth] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards [hw, hgr.coeFn_toLp] with x h2 h3
  rw [h2, h3, real_inner_comm]

/-- A periodic solenoidal field that is orthogonal to all sums vanishes. -/
theorem sums_orthogonal (hl : 0 < l) {h : PerFlow l} (hs : h ∈ perSol l) (ho : h ∈ (sums hl)ᗮ) :
    h = 0 := by
  have hpair {g : X → X} (hg : SolTest g) : ∫ x, ⟪perExt l h x, g x⟫_ℝ = 0 := by
    rw [unfold_inner hl h hg.memLp hg.compact]
    have hm := perSum_memLp hl hg.memLp hg.compact
    have h1 := (Submodule.mem_orthogonal' _ _).1 ho (hm.toLp _) ⟨g, hg, hm.coeFn_toLp⟩
    rw [L2.inner_def] at h1
    refine Eq.trans ?_ h1
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
  have hbig (R : ℝ) (hR : 1 ≤ R) : ∃ n : ℕ, (n : ℝ) ≤ R / l + 1 ∧
      Metric.ball (0 : X) R ⊆ box (((-(n : ℤ) : ℤ) : ℝ) * l)
        ((((-(n : ℤ) : ℤ) : ℝ) + ((2 * n : ℕ) : ℝ)) * l) := by
    refine ⟨⌈R / l⌉₊, (Nat.ceil_lt_add_one (by positivity)).le, fun x hx => ?_⟩
    have h1 : R ≤ ⌈R / l⌉₊ * l := (div_le_iff₀ hl).1 (Nat.le_ceil _)
    rw [mem_ball_zero_iff] at hx
    have h2 : |x 0| < R := by
      have := EuclideanSpace.norm_eq x ▸ hx
      refine lt_of_le_of_lt ?_ hx
      exact PiLp.norm_apply_le x 0
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    constructor
    · push_cast; linarith
    · push_cast; linarith
  have hball (R : ℝ) (hR : 1 ≤ R) :
      MemLp (perExt l h) 2 ((volume : Measure X).restrict (Metric.ball 0 R)) ∧
      ∫ x in Metric.ball 0 R, ‖perExt l h x‖ ^ 2 ≤ (2 * (1 / l + 1) * ‖h‖ ^ 2) * R := by
    obtain ⟨n, hn, hsub⟩ := hbig R hR
    refine ⟨(perExt_memLp hl h _ _).mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
    obtain ⟨h1, h2⟩ := perExt_boxes_sq hl h (-(n : ℤ)) (2 * n)
    refine (setIntegral_mono_set h1 (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall hsub)).trans ?_
    rw [h2]
    push_cast
    have h3 : R / l + 1 ≤ (1 / l + 1) * R := by
      have : R / l = 1 / l * R := by ring
      rw [this]; linarith
    nlinarith [sq_nonneg ‖h‖, hn.trans h3]
  have hloc : LocallyIntegrable (perExt l h) (volume : Measure X) := by
    rw [← locallyIntegrableOn_univ, locallyIntegrableOn_univ]
    intro x
    refine ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds (by simp), ?_⟩
    have hm := (hball (‖x‖ + 1) (by linarith [norm_nonneg x])).1
    have : IsFiniteMeasure ((volume : Measure X).restrict (Metric.ball 0 (‖x‖ + 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
    exact hm.integrable (by norm_num)
  have hw : WeakHarmonic (perExt l h) Set.univ :=
    ⟨fun A hA hc _ => hpair (curl_test hA hc), fun φ hφ hc _ => per_solenoidal hl hs hφ hc⟩
  have hz := liouville hloc hw hball
  apply Lp.ext
  have h1 : ∀ᵐ x ∂(volume : Measure X).restrict (slab 0 l), perExt l h x = 0 :=
    ae_restrict_of_ae hz
  filter_upwards [h1, ae_restrict_mem (slab_measurable 0 l),
    Lp.coeFn_zero X 2 (volume.restrict (slab 0 l))] with x h2 h3 h4
  rw [h4, ← perExt_box hl h ⟨h3.1.le, h3.2⟩, h2]; rfl

/-- Sums of translates of one test field are dense in the periodic solenoidal fields. -/
theorem sums_dense (hl : 0 < l) {u : PerFlow l} (hu : u ∈ perSol l) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g, SolTest g ∧ ∃ w ∈ perSol l, ⇑w =ᵐ[volume.restrict (slab 0 l)] perSum l g ∧
      ‖u - w‖ < δ := by
  have hcl : (sums hl).topologicalClosure ≤ perSol l :=
    Submodule.topologicalClosure_minimal _ (sums_le hl) (Submodule.isClosed_orthogonal _)
  have : CompleteSpace (sums hl).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set K := (sums hl).topologicalClosure with hK
  have hp := K.starProjection_apply_mem u
  have h0 : u - K.starProjection u = 0 := by
    refine sums_orthogonal hl (Submodule.sub_mem _ hu (hcl hp)) ?_
    exact Submodule.orthogonal_le (Submodule.le_topologicalClosure _)
      (K.sub_starProjection_mem_orthogonal u)
  rw [sub_eq_zero] at h0
  rw [← h0] at hp
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 hp δ hδ
  obtain ⟨g, hg, hr⟩ := hw
  exact ⟨g, hg, w, sums_le hl ⟨g, hg, hr⟩, hr, by rwa [dist_eq_norm] at hd⟩

end Wake
end

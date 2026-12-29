-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Sobolev

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### Square integrable functions -/

theorem deriv_off_support {g : X → X} (i j : Axis) {x : X} (hx : x ∉ tsupport g) :
    Strain.derivEntry g i j x = 0 := by
  simp [Strain.derivEntry, fderiv_of_notMem_tsupport ℝ hx]

theorem sum_nine (c : ℝ) : ∑ _i : Axis, ∑ _j : Axis, c = 9 * c := by
  simp; ring

theorem scalar_sq_integrable (f : Lp ℝ 2 (volume : Measure X)) :
    Integrable (fun x => f x ^ 2) (volume : Measure X) := (Lp.memLp f).integrable_sq

theorem scalar_norm_sq (f : Lp ℝ 2 (volume : Measure X)) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [sq]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_sq_integral (f : Lp E 2 (volume : Measure X)) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

/-- A sequence that has the values of the limit on `B` converges if it converges outside `B`. -/
theorem tendsto_of_outside {B : Set X} (hB : MeasurableSet B) {F : ℕ → Lp E 2 (volume : Measure X)}
    {L : Lp E 2 (volume : Measure X)} (hin : ∀ n, ∀ᵐ x ∂volume, x ∈ B → F n x = L x)
    (hout : Tendsto (fun n => ∫ x in Bᶜ, ‖F n x - L x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h (n : ℕ) : ‖F n - L‖ = √(∫ x in Bᶜ, ‖F n x - L x‖ ^ 2) := by
    have h1 : ∫ x in B, ‖(F n - L) x‖ ^ 2 = 0 := by
      have h2 : ∫ x in B, ‖(F n - L) x‖ ^ 2 = ∫ _x in B, (0 : ℝ) := by
        refine setIntegral_congr_ae hB ?_
        filter_upwards [hin n, Lp.coeFn_sub (F n) L] with x h3 h4 hx
        rw [h4, Pi.sub_apply, h3 hx, sub_self, norm_zero, sq, mul_zero]
      rw [h2, integral_zero]
    have h2 : ∫ x in Bᶜ, ‖(F n - L) x‖ ^ 2 = ∫ x in Bᶜ, ‖F n x - L x‖ ^ 2 := by
      refine setIntegral_congr_ae hB.compl ?_
      filter_upwards [Lp.coeFn_sub (F n) L] with x h3 _
      rw [h3, Pi.sub_apply]
    have hi : Integrable (fun x => ‖(F n - L) x‖ ^ 2) (volume : Measure X) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
    rw [← Real.sqrt_sq (norm_nonneg (F n - L)), norm_sq_integral, ← integral_add_compl hB hi, h1,
      h2, zero_add]
  simp only [h]
  have h3 : Tendsto (fun n => √(∫ x in Bᶜ, ‖F n x - L x‖ ^ 2)) atTop (𝓝 (√0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hout
  rwa [Real.sqrt_zero] at h3

open Classical in
/-- The field with the values of `f` on `B` and the values of `g` elsewhere. -/
def glue (B : Set X) (f : X → E) (g : Lp E 2 (volume : Measure X)) :
    Lp E 2 (volume : Measure X) :=
  if h : MemLp (B.piecewise f g) 2 volume then h.toLp _ else g

theorem glue_outside (B : Set X) (f : X → E) (g : Lp E 2 (volume : Measure X)) :
    ∀ᵐ x ∂(volume : Measure X), x ∉ B → glue B f g x = g x := by
  classical
  unfold glue
  split_ifs with h
  · filter_upwards [h.coeFn_toLp] with x hx hxB
    rw [hx, Set.piecewise_eq_of_notMem _ _ _ hxB]
  · exact Eventually.of_forall fun x _ => rfl

theorem glue_inside {B : Set X} (hB : MeasurableSet B) {f : X → E}
    (hf : MemLp f 2 (volume.restrict B)) (g : Lp E 2 (volume : Measure X)) :
    ∀ᵐ x ∂(volume : Measure X), x ∈ B → glue B f g x = f x := by
  classical
  have h : MemLp (B.piecewise f g) 2 volume :=
    MemLp.piecewise hB.nullMeasurableSet hf ((Lp.memLp g).restrict _)
  unfold glue
  rw [dif_pos h]
  filter_upwards [h.coeFn_toLp] with x hx hxB
  rw [hx, Set.piecewise_eq_of_mem _ _ _ hxB]

end

/-! ### The gradient inside the body does not matter -/

/-- Two gradients that are equal outside the set `B`. -/
def SameOutside (B : Set X) (G G' : Strain.DerivTensor) : Prop :=
  ∀ i j, ∀ᵐ x ∂(volume : Measure X), x ∉ B → G i j x = G' i j x

theorem symPart_apply (G : Strain.DerivTensor) (i j : Axis) :
    ∀ᵐ x ∂(volume : Measure X), Strain.symPart G i j x = 1 / 2 * (G i j x + G j i x) := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (G i j + G j i), Lp.coeFn_add (G i j) (G j i)]
    with x h1 h2
  rw [Strain.symPart, h1, Pi.smul_apply, h2, Pi.add_apply, smul_eq_mul]

theorem SameOutside.symPart {B : Set X} {G G' : Strain.DerivTensor} (h : SameOutside B G G')
    (i j : Axis) : ∀ᵐ x ∂(volume : Measure X), x ∉ B →
      Strain.symPart G i j x = Strain.symPart G' i j x := by
  filter_upwards [symPart_apply G i j, symPart_apply G' i j, h i j, h j i] with x h1 h2 h3 h4 hx
  rw [h1, h2, h3 hx, h4 hx]

theorem SameOutside.strain {B : Set X} (hB : MeasurableSet B) {G G' : Strain.DerivTensor}
    (h : SameOutside B G G') (μ : ℝ) :
    RigidBody.fluidStrain μ B G = RigidBody.fluidStrain μ B G' := by
  unfold RigidBody.fluidStrain
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine setIntegral_congr_ae hB.compl ?_
  filter_upwards [h.symPart i j] with x h1 hx
  rw [h1 hx]

/-- The same flow with another gradient inside the body. -/
def Motion.regrade (M : Motion) (G : ℝ → Strain.DerivTensor)
    (h : ∀ t, SameOutside (M.body t) (G t) (M.gradient t)) : Motion :=
  have e (t : ℝ) : RigidBody.fluidStrain M.viscosity (M.body t) (G t) =
    RigidBody.fluidStrain M.viscosity (M.body t) (M.gradient t) :=
      (h t).strain (M.body_measurable t) M.viscosity
  { M with
    gradient := G
    rate_integrable := by simpa only [e] using M.rate_integrable
    energy_inequality := by simpa only [e] using M.energy_inequality }

section
variable {M : Motion} {G : ℝ → Strain.DerivTensor}
  (h : ∀ t, SameOutside (M.body t) (G t) (M.gradient t))

theorem regrade_rate : (M.regrade G h).rate = M.rate :=
  funext fun t => (h t).strain (M.body_measurable t) M.viscosity

theorem Momentum.regrade (hm : Momentum M) : Momentum (M.regrade G h) := by
  intro s t hs hst g hg hgc hdiv hd
  refine (hm s t hs hst g hg hgc hdiv hd).trans (intervalIntegral.integral_congr fun r hr => ?_)
  rw [Set.uIcc_of_le hst] at hr
  have k (i j : Axis) : ∫ x, Strain.symPart (M.gradient r) i j x * Strain.derivEntry g i j x =
      ∫ x, Strain.symPart (G r) i j x * Strain.derivEntry g i j x := by
    refine integral_congr_ae ?_
    filter_upwards [(h r).symPart i j] with x hx
    by_cases hb : x ∈ M.body r
    · have h1 : x ∉ tsupport g := fun h2 =>
        Set.disjoint_left.1 (hd r hr) h2 (subset_closure hb)
      simp only [deriv_off_support i j h1, mul_zero]
    · simp only [hx hb]
  simp only [k]
  rfl

end

/-! ### The body in all periods -/

theorem body_shift (M : Motion) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    M.body (t + n * M.period) = shift (n * (M.speed * M.period)) '' M.body t := by
  have hτ := M.period_pos
  induction n with
  | zero => ext x; simp
  | succ n ih =>
      have h1 : t + ((n + 1 : ℕ) : ℝ) * M.period = t + n * M.period + M.period := by
        push_cast; ring
      have h2 : 0 ≤ t + n * M.period := add_nonneg ht (by positivity)
      rw [h1, M.body_periodic _ h2, ih, Set.image_image]
      refine Set.image_congr fun x _ => ?_
      rw [shift_shift]; congr 1; push_cast; ring

/-- Every time is a time of the first period plus a number of periods. -/
theorem exists_phase (M : Motion) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, ∃ s ∈ Set.Icc 0 M.period, t = s + n * M.period := by
  have hτ := M.period_pos
  refine ⟨⌊t / M.period⌋₊, t - ⌊t / M.period⌋₊ * M.period, ⟨?_, ?_⟩, by ring⟩
  · linarith [(le_div_iff₀ hτ).1 (Nat.floor_le (div_nonneg ht hτ.le))]
  · linarith [(div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one (t / M.period))]

theorem body_volume (M : Motion) : ∃ V : ℝ, 0 ≤ V ∧ ∀ t, 0 ≤ t →
    volume (M.body t) < ⊤ ∧ (volume : Measure X).real (M.body t) ≤ V := by
  obtain ⟨R, hR⟩ := M.body_bounded
  refine ⟨(volume : Measure X).real (Metric.closedBall 0 R), measureReal_nonneg, fun t ht => ?_⟩
  obtain ⟨n, s, hs, rfl⟩ := exists_phase M ht
  have h1 : volume (M.body (s + n * M.period)) = volume (M.body s) := by
    rw [body_shift M hs.1 n, shift_image_eq]
    exact (shift_mp _).measure_preimage (M.body_measurable s).nullMeasurableSet
  have h2 : volume (M.body s) ≤ volume (Metric.closedBall (0 : X) R) := measure_mono (hR s hs)
  have h3 : volume (Metric.closedBall (0 : X) R) < ⊤ := measure_closedBall_lt_top
  refine ⟨h1 ▸ h2.trans_lt h3, ?_⟩
  rw [Measure.real, h1]
  exact ENNReal.toReal_mono h3.ne h2

/-! ### The surface velocity -/

section
variable {M : Motion} {v : ℝ → X → X}

theorem NoSlip.shifted (hs : NoSlip M v) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : X) :
    v (t + n * M.period) (shift (n * (M.speed * M.period)) x) = v t x := by
  have hτ := M.period_pos
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : t + ((n + 1 : ℕ) : ℝ) * M.period = t + n * M.period + M.period := by
        push_cast; ring
      have h2 : shift (((n + 1 : ℕ) : ℝ) * (M.speed * M.period)) x =
          shift (M.speed * M.period) (shift (n * (M.speed * M.period)) x) := by
        rw [shift_shift]; congr 1; push_cast; ring
      rw [h1, h2, hs.periodic _ (add_nonneg ht (by positivity)), ih]

theorem NoSlip.smooth_at (hs : NoSlip M v) (t : ℝ) : ContDiff ℝ ∞ (v t) :=
  hs.smooth.comp (contDiff_const.prodMk contDiff_id)

/-- The surface velocity and its gradient are bounded on the body, uniformly in time. -/
theorem NoSlip.bounded (hs : NoSlip M v) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, 0 ≤ t → ∀ x ∈ M.body t,
    ‖v t x‖ ≤ K ∧ ∀ i j, |Strain.derivEntry (v t) i j x| ≤ K := by
  obtain ⟨R, hR⟩ := M.body_bounded
  have hcomp : IsCompact (Set.Icc 0 M.period ×ˢ Metric.closedBall (0 : X) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  have hd : Continuous fun p : ℝ × X => fderiv ℝ (v p.1) p.2 := by
    have h1 : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × X) (y : X) => v p.1 y) :=
      hs.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (ContDiff.fderiv (n := 0) h1 contDiff_snd (by simp)).continuous
  obtain ⟨K₁, h₁⟩ := hcomp.exists_bound_of_continuousOn hs.smooth.continuous.continuousOn
  obtain ⟨K₂, h₂⟩ := hcomp.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 0 (max K₁ K₂), le_max_left _ _, fun t ht x hx => ?_⟩
  obtain ⟨n, s, hsI, rfl⟩ := exists_phase M ht
  rw [body_shift M hsI.1 n] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hp : (s, y) ∈ Set.Icc 0 M.period ×ˢ Metric.closedBall (0 : X) R := ⟨hsI, hR s hsI hy⟩
  refine ⟨?_, fun i j => ?_⟩
  · rw [hs.shifted hsI.1 n y]
    exact (h₁ _ hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h3 : fderiv ℝ (v (s + n * M.period)) (shift (n * (M.speed * M.period)) y) =
        fderiv ℝ (v s) y := by
      rw [← fderiv_comp_shift]
      congr 1
      exact funext (hs.shifted hsI.1 n)
    rw [Strain.derivEntry, h3, ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ j).trans (((fderiv ℝ (v s) y).le_opNorm _).trans ?_)
    have h4 : ‖unitVec i‖ = 1 := by simp [unitVec]
    rw [h4, mul_one]
    exact (h₂ _ hp).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem bounded_mem {E : Type*} [NormedAddCommGroup E] {B : Set X} (hB : MeasurableSet B)
    (hV : volume B < ⊤) {f : X → E} (hf : AEStronglyMeasurable f (volume.restrict B)) {K : ℝ}
    (hK : ∀ x ∈ B, ‖f x‖ ≤ K) : MemLp f 2 (volume.restrict B) := by
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hV⟩
  exact MemLp.of_bound hf K ((ae_restrict_iff' hB).2 (Eventually.of_forall hK))

theorem NoSlip.velocity_mem (hs : NoSlip M v) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (v t) 2 (volume.restrict (M.body t)) := by
  obtain ⟨K, _, hK⟩ := hs.bounded
  obtain ⟨V, _, hV⟩ := body_volume M
  exact bounded_mem (M.body_measurable t) (hV t ht).1
    (hs.smooth_at t).continuous.aestronglyMeasurable fun x hx => (hK t ht x hx).1

theorem entry_continuous {f : X → X} (hf : ContDiff ℝ ∞ f) (i j : Axis) :
    Continuous (Strain.derivEntry f i j) := by
  let P : X →L[ℝ] ℝ := EuclideanSpace.proj j
  exact P.continuous.comp ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem NoSlip.entry_mem (hs : NoSlip M v) {t : ℝ} (ht : 0 ≤ t) (i j : Axis) :
    MemLp (Strain.derivEntry (v t) i j) 2 (volume.restrict (M.body t)) := by
  obtain ⟨K, _, hK⟩ := hs.bounded
  obtain ⟨V, _, hV⟩ := body_volume M
  exact bounded_mem (M.body_measurable t) (hV t ht).1
    (entry_continuous (hs.smooth_at t) i j).aestronglyMeasurable fun x hx => (hK t ht x hx).2 i j

end

/-! ### One field on all of space -/

/-- The velocity of the fluid outside the body, and the surface velocity continued into it. -/
def joined (M : Motion) (v : ℝ → X → X) (t : ℝ) : Flow := glue (M.body t) (v t) (M.velocity t)

/-- The gradient of the joined field. -/
def joinedGradient (M : Motion) (v : ℝ → X → X) (t : ℝ) : Strain.DerivTensor :=
  fun i j => glue (M.body t) (Strain.derivEntry (v t) i j) (M.gradient t i j)

theorem joined_same (M : Motion) (v : ℝ → X → X) (t : ℝ) :
    SameOutside (M.body t) (joinedGradient M v t) (M.gradient t) :=
  fun _ _ => glue_outside _ _ _

/-- The flow with the gradient of the joined field. -/
abbrev Motion.join (M : Motion) (v : ℝ → X → X) : Motion :=
  M.regrade (joinedGradient M v) (joined_same M v)

/-- A field `total t` that continues the velocity of the fluid into the body and has a square
integrable gradient on all of space at almost every time. The field in the body and its strain are
bounded uniformly in time. -/
structure Lifting (M : Motion) (total : ℝ → Flow) (bound : ℝ) : Prop where
  agrees : ∀ t, 0 ≤ t → ∀ᵐ x ∂volume, x ∉ M.body t → total t x = M.velocity t x
  interior : ∀ t, 0 ≤ t → (∫ x in M.body t, ‖total t x‖ ^ 2) ≤ bound
  gradient : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), HasGradient (total t) (M.gradient t)
  strain : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    (∑ i, ∑ j, ∫ x in M.body t, (Strain.symPart (M.gradient t) i j x) ^ 2) ≤ bound

variable {M : Motion} {v : ℝ → X → X}

/-- The joined field has a square integrable gradient on all of space. -/
theorem NoSlip.hasGradient (hs : NoSlip M v) {t : ℝ} (ht : 0 ≤ t)
    (h : AttainsSurface (M.body t) (v t) (M.velocity t) (M.gradient t)) :
    HasGradient (joined M v t) (joinedGradient M v t) := by
  obtain ⟨f, hf, hc, hfv, hu, hG⟩ := h
  have hB := M.body_measurable t
  refine ⟨f, hf, hc, fun i j => tendsto_of_outside hB (fun n => ?_) ?_,
    tendsto_of_outside hB (fun n => ?_) ?_⟩
  · filter_upwards [glue_inside hB (hs.entry_mem ht i j) (M.gradient t i j),
      (Strain.derivEntry_mem (hf n) (hc n) i j).coeFn_toLp] with x h1 h2 hx
    refine h2.trans (Eq.trans ?_ (h1 hx).symm)
    rw [Strain.derivEntry, Strain.derivEntry, (hfv n x hx).fderiv_eq]
  · refine hG i j |>.congr fun n => setIntegral_congr_ae hB.compl ?_
    filter_upwards [glue_outside (M.body t) (Strain.derivEntry (v t) i j) (M.gradient t i j),
      (Strain.derivEntry_mem (hf n) (hc n) i j).coeFn_toLp] with x h1 h2 hx
    have h3 : joinedGradient M v t i j x = M.gradient t i j x := h1 hx
    have h4 : Strain.gradientL2 (hf n) (hc n) i j x = Strain.derivEntry (f n) i j x := h2
    rw [h3, h4, Real.norm_eq_abs, sq_abs]
  · filter_upwards [glue_inside hB (hs.velocity_mem ht) (M.velocity t),
      ((hf n).continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) (hc n)).coeFn_toLp]
      with x h1 h2 hx
    exact h2.trans (((hfv n x hx).eq_of_nhds).trans (h1 hx).symm)
  · refine hu.congr fun n => setIntegral_congr_ae hB.compl ?_
    filter_upwards [glue_outside (M.body t) (v t) (M.velocity t),
      ((hf n).continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) (hc n)).coeFn_toLp]
      with x h1 h2 hx
    have h3 : joined M v t x = M.velocity t x := h1 hx
    have h4 : Strain.velocityL2 (hf n) (hc n) x = f n x := h2
    rw [h3, h4]

/-- A flow with no slip has a lifting: the surface velocity continues into the body, and the joined
field has uniform bounds there. -/
theorem NoSlip.lifting (hs : NoSlip M v) : ∃ bound : ℝ, Lifting (M.join v) (joined M v) bound ∧
    ∀ t, 0 ≤ t → (∑ i, ∑ j, ∫ x in M.body t,
      (Strain.symPart (joinedGradient M v t) i j x) ^ 2) ≤ bound := by
  obtain ⟨K, hK0, hK⟩ := hs.bounded
  obtain ⟨V, hV0, hV⟩ := body_volume M
  have hstrain (t : ℝ) (ht : 0 ≤ t) : (∑ i, ∑ j, ∫ x in M.body t,
      (Strain.symPart (joinedGradient M v t) i j x) ^ 2) ≤ 9 * (K ^ 2 * V) := by
    rw [← sum_nine]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h1 : ∀ᵐ x ∂(volume : Measure X), x ∈ M.body t →
        ‖(Strain.symPart (joinedGradient M v t) i j x) ^ 2‖ ≤ K ^ 2 := by
      filter_upwards [symPart_apply (joinedGradient M v t) i j,
        glue_inside (M.body_measurable t) (hs.entry_mem ht i j) (M.gradient t i j),
        glue_inside (M.body_measurable t) (hs.entry_mem ht j i) (M.gradient t j i)]
        with x h2 h3 h4 hx
      have h5 : joinedGradient M v t i j x = Strain.derivEntry (v t) i j x := h3 hx
      have h6 : joinedGradient M v t j i x = Strain.derivEntry (v t) j i x := h4 hx
      rw [h2, h5, h6, norm_pow, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ?_) 2
      have h7 := abs_le.1 ((hK t ht x hx).2 i j)
      have h8 := abs_le.1 ((hK t ht x hx).2 j i)
      constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]
    exact (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const_ae' (hV t ht).1 h1).trans
      (mul_le_mul_of_nonneg_left (hV t ht).2 (sq_nonneg K)))
  refine ⟨9 * (K ^ 2 * V), ⟨fun t _ => glue_outside _ _ _, fun t ht => ?_, ?_, ?_⟩, hstrain⟩
  · have h1 : ∀ᵐ x ∂(volume : Measure X), x ∈ M.body t → ‖‖joined M v t x‖ ^ 2‖ ≤ K ^ 2 := by
      filter_upwards [glue_inside (M.body_measurable t) (hs.velocity_mem ht) (M.velocity t)]
        with x h2 hx
      have h3 : joined M v t x = v t x := h2 hx
      rw [h3, norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK t ht x hx).1 2
    have h2 := (le_abs_self _).trans
      ((norm_setIntegral_le_of_norm_le_const_ae' (hV t ht).1 h1).trans
        (mul_le_mul_of_nonneg_left (hV t ht).2 (sq_nonneg K)))
    have h3 : 0 ≤ K ^ 2 * V := by positivity
    exact h2.trans (by linarith)
  · filter_upwards [hs.attained, ae_restrict_mem measurableSet_Ici] with t h1 ht
    exact hs.hasGradient ht h1
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact hstrain t ht

end Wake
end

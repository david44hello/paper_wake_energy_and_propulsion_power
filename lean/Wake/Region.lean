-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.PerField
public import Wake.Tube
public import Vortex.Kirchhoff
public import Vortex.Fields
public import Vortex.VirtualMass

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### The field of a rigid motion for a bounded region -/

theorem virtualMass_eq (D : Region) (ρ : ℝ) : virtualMass D ρ = tensor ρ (field D) := rfl

theorem field_facts (D : Region) (i : Fin 4) : field D i ∈ sol ∧ field D i ∈ D.outerᗮ ∧
    agrees D.set (field D i) (mode i) := by
  have hs := (someCutoff D).test_sol Solenoidal.div_curl 0 (emb i)
  have h := D.lift_mem hs
  exact ⟨h.1, h.2, D.lift_agrees ((someCutoff D).test_agrees 0 (emb i))⟩

/-- The field of the rigid motion with parameters `q`. -/
def motionField (D : Region) (q : Fin 4 → ℝ) : Flow := synth (field D) q

theorem motionField_facts (D : Region) (q : Fin 4 → ℝ) : motionField D q ∈ sol ∧
    motionField D q ∈ D.outerᗮ ∧ agrees D.set (motionField D q) (motion q) :=
  ⟨synth_mem (fun i => (field_facts D i).1) q, synth_mem (fun i => (field_facts D i).2.1) q,
    synth_agrees (fun i => (field_facts D i).2.2) q⟩

theorem motionField_unique {D : Region} {q : Fin 4 → ℝ} {u : Flow} (hs : u ∈ sol)
    (ho : u ∈ D.outerᗮ) (ha : agrees D.set u (motion q)) : u = motionField D q := by
  obtain ⟨h1, h2, h3⟩ := motionField_facts D q
  have hm : u - motionField D q ∈ D.outer := ⟨sol.sub_mem hs h1, agrees_sub ha h3⟩
  have h0 := Submodule.inner_right_of_mem_orthogonal hm (Submodule.sub_mem _ ho h2)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

theorem virtualMass_quadratic (D : Region) (ρ : ℝ) (q : Fin 4 → ℝ) :
    q ⬝ᵥ (virtualMass D ρ *ᵥ q) = ρ * ‖motionField D q‖ ^ 2 := by
  rw [virtualMass_eq, tensor_pairing, real_inner_self_eq_norm_sq]; rfl

/-- Kelvin's principle with the exact gap. -/
theorem kelvin_gap {D : Region} {q : Fin 4 → ℝ} {v : Flow} (hs : v ∈ sol)
    (ha : agrees D.set v (motion q)) :
    ‖v‖ ^ 2 = ‖motionField D q‖ ^ 2 + ‖v - motionField D q‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := motionField_facts D q
  have hm : v - motionField D q ∈ D.outer := ⟨sol.sub_mem hs h1, agrees_sub ha h3⟩
  have h0 : ⟪motionField D q, v - motionField D q⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hm h2
  have he : v = motionField D q + (v - motionField D q) := by abel
  conv_lhs => rw [he]
  rw [norm_add_sq_real, h0]; ring

theorem kelvin {D : Region} {q : Fin 4 → ℝ} {v : Flow} (hs : v ∈ sol)
    (ha : agrees D.set v (motion q)) : ‖motionField D q‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [kelvin_gap hs ha]; nlinarith [sq_nonneg ‖v - motionField D q‖]

theorem virtualMass_posDef (D : Region) {ρ : ℝ} (hρ : 0 < ρ) : (virtualMass D ρ).PosDef := by
  rw [virtualMass_eq]
  refine tensor_pos hρ ?_
  apply Fintype.linearIndependent_iff.mpr
  intro q h i
  have h0 : motionField D q = 0 := h
  have hf := (motionField_facts D q).2.2
  rw [h0] at hf
  have hz : ∀ᵐ x ∂(volume : Measure X), x ∈ D.set → motion q x = 0 := by
    have hf' : ∀ᵐ x ∂(volume : Measure X), x ∈ D.set → (0 : Flow) x = motion q x := hf
    filter_upwards [hf', Lp.coeFn_zero X 2 (volume : Measure X)] with x hx h1 hm
    rw [← hx hm, h1]; rfl
  exact congrFun (motion_zero D.isOpen D.nonempty hz) i

/-! ### Translations -/

/-- Translate a field along the axis. -/
def moveFlow (a : ℝ) : Flow →ₗᵢ[ℝ] Flow := Lp.compMeasurePreservingₗᵢ ℝ (shift (-a)) (shift_mp (-a))

theorem moveFlow_rep (a : ℝ) (u : Flow) : ⇑(moveFlow a u) =ᵐ[volume] fun x => u (shift (-a) x) :=
  Lp.coeFn_compMeasurePreserving u (shift_mp (-a))

theorem ae_shift {p : X → Prop} (a : ℝ) (h : ∀ᵐ x ∂(volume : Measure X), p x) :
    ∀ᵐ x ∂(volume : Measure X), p (shift a x) := (shift_mp a).quasiMeasurePreserving.ae h

theorem moveFlow_sol {a : ℝ} {u : Flow} (hu : u ∈ sol) : moveFlow a u ∈ sol := by
  rw [mem_sol_iff] at hu ⊢
  intro φ hφ hc
  rw [← hu _ (hφ.comp (shift_contDiff a)) (compact_comp_shift hc a)]
  have h1 : ∫ x, ⟪moveFlow a u x, grad φ x⟫_ℝ = ∫ x, ⟪u (shift (-a) x), grad φ x⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [moveFlow_rep a u] with x hx
    rw [hx]
  rw [h1, ← integral_shift a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [shift_neg_shift, Function.comp_def, grad_comp_shift]

theorem moveFlow_inner (a : ℝ) (u v : Flow) : ⟪moveFlow a u, v⟫_ℝ = ⟪u, moveFlow (-a) v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_shift a]
  apply integral_congr_ae
  filter_upwards [ae_shift a (moveFlow_rep a u), moveFlow_rep (-a) v] with x h1 h2
  rw [h1, h2, shift_neg_shift, neg_neg]

theorem motionField_move {D E : Region} {a : ℝ} (h : E.set = shift a '' D.set) (q : Fin 4 → ℝ) :
    motionField E q = moveFlow a (motionField D q) := by
  obtain ⟨h1, h2, h3⟩ := motionField_facts D q
  refine (motionField_unique (moveFlow_sol h1) ?_ ?_).symm
  · rw [Submodule.mem_orthogonal']
    intro w hw
    rw [moveFlow_inner]
    have hw2 : ∀ᵐ x ∂(volume : Measure X), x ∈ E.set → w x = 0 := hw.2
    have hv : ∀ᵐ x ∂(volume : Measure X), x ∈ D.set → moveFlow (-a) w x = 0 := by
      filter_upwards [ae_shift a hw2, moveFlow_rep (-a) w] with x hx hm hd
      rw [hm, neg_neg]
      apply hx
      rw [h]; exact ⟨x, hd, rfl⟩
    have hmem : moveFlow (-a) w ∈ D.outer := Submodule.mem_inf.2 ⟨moveFlow_sol hw.1, hv⟩
    exact Submodule.inner_left_of_mem_orthogonal hmem h2
  · have h3' : ∀ᵐ x ∂(volume : Measure X), x ∈ D.set → motionField D q x = motion q x := h3
    change ∀ᵐ x ∂(volume : Measure X), x ∈ E.set → moveFlow a (motionField D q) x = motion q x
    filter_upwards [ae_shift (-a) h3', moveFlow_rep a (motionField D q)] with x hx hm he
    rw [h, mem_shift_image] at he
    rw [hm, hx he, motion_shift]

/-- Symmetric matrices are determined by their quadratic forms. -/
theorem entry_polar {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsHermitian) (i j : Fin 4) :
    A i j = ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ (A *ᵥ (Pi.single i 1 + Pi.single j 1)) -
      Pi.single i 1 ⬝ᵥ (A *ᵥ Pi.single i 1) - Pi.single j 1 ⬝ᵥ (A *ᵥ Pi.single j 1)) / 2 := by
  have hs : A j i = A i j := by simpa using hA.apply i j
  simp only [mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one, single_one_dotProduct,
    col_apply]
  rw [hs]; ring

theorem virtualMass_move {D E : Region} {a : ℝ} (h : E.set = shift a '' D.set) (ρ : ℝ) :
    virtualMass E ρ = virtualMass D ρ := by
  have hherm (D : Region) : (virtualMass D ρ).IsHermitian := by
    rw [virtualMass_eq]
    ext i j
    simp [tensor, gram_apply, real_inner_comm]
  ext i j
  rw [entry_polar (hherm E), entry_polar (hherm D)]
  simp only [virtualMass_quadratic, motionField_move h, LinearIsometry.norm_map]

/-! ### The field of a finite cylinder -/

/-- A solenoidal field that moves the cylinder of radius `R` and length `L` rigidly. -/
theorem capsule_facts {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (q : Fin 4 → ℝ) :
    ∃ v ∈ sol, (∀ᵐ x ∂(volume : Measure X), x ∈ slab 0 L → v x = cylField R q x) ∧
      ‖v‖ ^ 2 = L * (π * R ^ 2) * (q 0 ^ 2 + 2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2) +
        3 * π * R ^ 3 * q 0 ^ 2 ∧
      ∫ x in (slab 0 L)ᶜ, ‖v x‖ ^ 2 = 3 * π * R ^ 3 * q 0 ^ 2 := by
  obtain ⟨hTi, hTe⟩ := tubeField_energy hR hL
  obtain ⟨hCi, hCe⟩ := crossField_energy hR q hL
  have hT : MemLp (tubeField R L) 2 (volume : Measure X) :=
    (memLp_two_iff_integrable_sq_norm (tubeField_measurable R L).aestronglyMeasurable).2 hTi
  have hC : MemLp ((slab 0 L).indicator (crossField R q)) 2 (volume : Measure X) := by
    rw [memLp_indicator_iff_restrict (slab_measurable 0 L).nullMeasurableSet,
      memLp_two_iff_integrable_sq_norm (crossField_measurable R q).aestronglyMeasurable]
    exact hCi
  have hF : MemLp (fun x => q 0 • tubeField R L x + (slab 0 L).indicator (crossField R q) x) 2
      (volume : Measure X) := (hT.const_smul (q 0)).add hC
  have hin : ∀ x ∈ slab 0 L, tubeField R L x = disk R (x 1, x 2) • (unitVec 0 : X) := by
    intro x hx
    have h1 : tubeRadius R L (x 0) = R := by
      rw [tubeRadius, max_eq_left (max_le (by linarith [hx.1]) (by linarith [hx.2])), add_zero]
    have h2 : tubeSlope L (x 0) = 0 := by
      rw [tubeSlope, ite_eq_right (not_lt.2 hx.1.le), ite_eq_right (not_lt.2 hx.2.le)]
    unfold tubeField disk
    rw [h1, h2]
    by_cases h : rsq x < R ^ 2
    · have h' : x 1 ^ 2 + x 2 ^ 2 < R ^ 2 := h
      rw [ite_eq_left h, ite_eq_left h', div_self hR.ne']
      ext i; fin_cases i <;> simp [unitVec]
    · have h' : ¬ x 1 ^ 2 + x 2 ^ 2 < R ^ 2 := h
      rw [ite_eq_right h, ite_eq_right h', zero_smul]
  have hval : ∀ x ∈ slab 0 L, q 0 • tubeField R L x + (slab 0 L).indicator (crossField R q) x =
      cylField R q x := by
    intro x hx
    rw [Set.indicator_of_mem hx, hin x hx, cylField, axialField, smul_smul]
  have hzero : ∀ x : X, crossField R q x 0 = 0 := by
    intro x; unfold crossField; split_ifs <;> simp
  have hnorm : ∀ x : X, ‖q 0 • tubeField R L x + (slab 0 L).indicator (crossField R q) x‖ ^ 2 =
      q 0 ^ 2 * ‖tubeField R L x‖ ^ 2 +
        (slab 0 L).indicator (fun x => ‖crossField R q x‖ ^ 2) x := by
    intro x
    by_cases hx : x ∈ slab 0 L
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hin x hx]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply, unitVec_zero_zero,
        unitVec_zero_one, unitVec_zero_two, smul_eq_mul, hzero x]
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero, add_zero, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs]
  have hCind : Integrable ((slab 0 L).indicator fun x => ‖crossField R q x‖ ^ 2) volume :=
    (integrable_indicator_iff (slab_measurable 0 L)).2 hCi
  have htotal : ‖hF.toLp _‖ ^ 2 = L * (π * R ^ 2) *
      (q 0 ^ 2 + 2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2) + 3 * π * R ^ 3 * q 0 ^ 2 := by
    rw [sq_integral]
    have h1 : ∫ x, ‖hF.toLp _ x‖ ^ 2 = ∫ x, (q 0 ^ 2 * ‖tubeField R L x‖ ^ 2 +
        (slab 0 L).indicator (fun x => ‖crossField R q x‖ ^ 2) x) := by
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx, hnorm]
    rw [h1, integral_add (hTi.const_mul _) hCind, integral_const_mul, hTe,
      integral_indicator (slab_measurable 0 L), hCe]
    ring
  have hrep : ∀ᵐ x ∂(volume : Measure X), x ∈ slab 0 L → hF.toLp _ x = cylField R q x := by
    filter_upwards [hF.coeFn_toLp] with x hx hm
    rw [hx, hval x hm]
  refine ⟨hF.toLp _, toLp_mem_sol hF fun φ hφ hc => ?_, hrep, htotal, ?_⟩
  · obtain ⟨K, _, hK⟩ := support_box hc
    have hg := grad_memLp hφ hc
    have h1 := integral_add (integrable_inner_of_memLp (hT.const_smul (q 0)) hg)
      (integrable_inner_of_memLp hC hg)
    have h2 : ∫ x, ⟪(q 0 • tubeField R L) x, grad φ x⟫_ℝ = 0 := by
      simp only [Pi.smul_apply, inner_smul_left]
      rw [integral_const_mul, tubeField_test hR hL hφ hc, mul_zero]
    have h3 : ∫ x, ⟪(slab 0 L).indicator (crossField R q) x, grad φ x⟫_ℝ = 0 := by
      have ht := crossField_test (a := 0) (b := L) hR q hφ (K := K ^ 2) fun x hx => by
        by_contra h; exact absurd (hK x h).2.2 (not_lt.2 hx.le)
      refine Eq.trans ?_ ht
      rw [← integral_indicator (slab_measurable 0 L)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ slab 0 L
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, inner_zero_left]
    rw [h2, h3, add_zero] at h1
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_add_left, Pi.smul_apply]
  · have hsq : Integrable (fun x => ‖hF.toLp _ x‖ ^ 2) (volume : Measure X) :=
      (Lp.memLp _).integrable_norm_pow (by norm_num)
    have hs := integral_add_compl (slab_measurable 0 L) hsq
    rw [← sq_integral, htotal] at hs
    have h4 : ∫ x in slab 0 L, ‖hF.toLp _ x‖ ^ 2 = L * (π * R ^ 2) *
        (q 0 ^ 2 + 2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2) := by
      have hdm : Measurable fun y => disk R y := disk_measurable R
      have ha := axial_sq hL (disk_area hR).1 hdm
      have h5 : ∫ x in slab 0 L, ‖hF.toLp _ x‖ ^ 2 =
          ∫ x in slab 0 L, (q 0 ^ 2 * disk R (x 1, x 2) ^ 2 + ‖crossField R q x‖ ^ 2) := by
        refine setIntegral_congr_ae (slab_measurable 0 L) ?_
        filter_upwards [hF.coeFn_toLp] with x hx hm
        rw [hx, hnorm, Set.indicator_of_mem hm, hin x hm, norm_smul, norm_unitVec, mul_one,
          Real.norm_eq_abs, sq_abs]
      rw [h5, integral_add (ha.1.const_mul _) hCi, integral_const_mul, ha.2, (disk_area hR).2, hCe]
      ring
    rw [h4] at hs
    linarith

end Wake
end

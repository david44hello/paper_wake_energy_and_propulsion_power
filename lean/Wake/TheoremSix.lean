-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.TheoremFive
public import Wake.Symmetry

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Wake

open Vortex

/-! ### Theorem 6: pulsed and steady jets -/

/-- Every trial motion gives a lower bound of the wake-energy term. -/
theorem form_lower {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.PosDef) (q p : Fin 4 → ℝ) :
    2 * (q ⬝ᵥ p) - q ⬝ᵥ (A *ᵥ q) ≤ form A p := by
  have hAu : IsUnit A.det := A.isUnit_iff_isUnit_det.1 hA.isUnit
  set x := A⁻¹ *ᵥ p with hx
  have hAx : A *ᵥ x = p := by rw [hx, mulVec_mulVec, A.mul_nonsing_inv hAu, one_mulVec]
  have hpos := hA.posSemidef.dotProduct_mulVec_nonneg (x - q)
  rw [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct] at hpos
  have hs : x ⬝ᵥ (A *ᵥ q) = q ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have : Aᵀ = A := by simpa using hA.1.eq
    rw [this]
  rw [hs, hAx] at hpos
  change _ ≤ p ⬝ᵥ x
  rw [dotProduct_comm p x]
  linarith

theorem quad_axis (A : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) :
    (c • Pi.single 0 1 : Fin 4 → ℝ) ⬝ᵥ (A *ᵥ (c • Pi.single 0 1)) = c ^ 2 * A 0 0 := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, mulVec_single_one, single_one_dotProduct,
    col_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem Cell.axial_pos (C : Cell) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < C.density ρ 0 0 ∧ 0 < C.effective ρ :=
  ⟨(C.density_posDef hρ).diag_pos, inv_pos.2 (C.density_posDef hρ).inv.diag_pos⟩

theorem form_axis (A : Matrix (Fin 4) (Fin 4) ℝ) (T : ℝ) :
    form A ![T, 0, 0, 0] = T ^ 2 * A⁻¹ 0 0 := by
  have h : (![T, 0, 0, 0] : Fin 4 → ℝ) = T • Pi.single 0 1 := by
    ext i; fin_cases i <;> simp
  rw [form, h, quad_axis]

/-- **Theorem 6.** With zero side forces and torque the wake-energy term is governed by the
effective axial density. The density of the fluid and the growth speed are positive. -/
theorem axial_floor (C : Cell) {ρ V T : ℝ} (_hρ : 0 < ρ) (_hV : 0 < V) :
    C.floor ρ V ![T, 0, 0, 0] = T ^ 2 / (2 * V * C.effective ρ) := by
  rw [Cell.floor, form_axis, Cell.effective]
  generalize (C.density ρ)⁻¹ 0 0 = y
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- **Theorem 6.** When the side forces and the torque are free, the least wake-energy term is
governed by the axial density, and it is attained. The density of the fluid and the growth speed
are positive. -/
theorem free_floor (C : Cell) {ρ V T : ℝ} (hρ : 0 < ρ) (hV : 0 < V) :
    IsLeast {e | ∃ F : Fin 4 → ℝ, F 0 = T ∧ e = C.floor ρ V F}
      (T ^ 2 / (2 * V * C.density ρ 0 0)) := by
  have hm := (C.axial_pos hρ).1
  have hpd := C.density_posDef hρ
  set m := C.density ρ 0 0 with hm0
  have hval : T ^ 2 / (2 * V * m) = (2 * V)⁻¹ * (T ^ 2 / m) := by field_simp
  constructor
  · refine ⟨C.density ρ *ᵥ ((T / m) • Pi.single 0 1), ?_, ?_⟩
    · rw [mulVec_smul, mulVec_single_one, Pi.smul_apply, col_apply, smul_eq_mul, ← hm0]
      field_simp
    · have hu : IsUnit (C.density ρ).det :=
        (C.density ρ).isUnit_iff_isUnit_det.1 hpd.isUnit
      rw [Cell.floor, form, mulVec_mulVec, (C.density ρ).nonsing_inv_mul hu, one_mulVec,
        dotProduct_comm, quad_axis, hval, ← hm0]
      field_simp
  · rintro _ ⟨F, hF, rfl⟩
    rw [hval, Cell.floor]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := form_lower hpd ((T / m) • Pi.single 0 1) F
    rw [quad_axis, smul_dotProduct, single_one_dotProduct, hF, smul_eq_mul, ← hm0] at h
    refine le_trans (le_of_eq ?_) h
    field_simp; ring

/-- **Theorem 6.** The order of the axial densities of a cell inside the cylinder of radius `R`,
for a positive density of the fluid. -/
theorem density_order (C : Cell) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hin : ∀ x ∈ C.lift, rsq x ≤ R ^ 2) :
    C.effective ρ ≤ C.density ρ 0 0 ∧ C.density ρ 0 0 ≤ ρ * π * R ^ 2 := by
  obtain ⟨hm, he⟩ := C.axial_pos hρ
  constructor
  · have h := form_lower (C.density_posDef hρ) ((C.density ρ 0 0)⁻¹ • Pi.single 0 1)
      ![1, 0, 0, 0]
    rw [quad_axis, form_axis, smul_dotProduct, single_one_dotProduct, smul_eq_mul] at h
    have h2 : (C.density ρ 0 0)⁻¹ ≤ (C.density ρ)⁻¹ 0 0 := by
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
      simp; field_simp; ring
    exact inv_le_of_inv_le₀ hm h2
  · have h := density_le_cylinder C hρ hR hin ((1 : ℝ) • Pi.single 0 1)
    rw [quad_axis, cylinderDensity_quadratic] at h
    simp at h
    linarith

/-- **Theorem 6.** For a cell that is symmetric about the axis the two axial densities agree. The
density of the fluid is positive. -/
theorem axisymmetric_density (C : Cell) (hC : C.Axisymmetric) {ρ : ℝ} (hρ : 0 < ρ) :
    C.effective ρ = C.density ρ 0 0 := by
  have hpd := C.density_posDef hρ
  obtain ⟨hm, _⟩ := C.axial_pos hρ
  have hsym {i : Fin 3} (hi : i ≠ 0) (x : X) (hx : x ∈ C.lift) : flip i x ∈ C.lift :=
    (hC x (flip i x) ((flip_lateral hi).linear x).symm (flip_rsq hi x).symm).1 hx
  have hodd {i : Fin 3} (hi : i ≠ 0) (j : Fin 4)
      (hj : reflect i (Pi.single 0 1 + Pi.single j 1) = Pi.single 0 1 - Pi.single j 1) :
      C.density ρ 0 j = 0 := by
    have h := C.reflect_density hρ hi (hsym hi) (Pi.single 0 1 + Pi.single j 1)
    rw [hj] at h
    have hs : C.density ρ j 0 = C.density ρ 0 j := by simpa using hpd.1.apply 0 j
    simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
      sub_dotProduct, mulVec_single_one, single_one_dotProduct, col_apply, hs] at h
    linarith
  have h1 : C.density ρ 0 1 = 0 := hodd (i := 1) (by decide) 1 (by
    ext k; fin_cases k <;> simp [reflect])
  have h2 : C.density ρ 0 2 = 0 := hodd (i := 2) (by decide) 2 (by
    ext k; fin_cases k <;> simp [reflect])
  have h3 : C.density ρ 0 3 = 0 := hodd (i := 1) (by decide) 3 (by
    ext k; fin_cases k <;> simp [reflect])
  have hu : IsUnit (C.density ρ).det := (C.density ρ).isUnit_iff_isUnit_det.1 hpd.isUnit
  have hp := congrFun (congrFun ((C.density ρ).mul_nonsing_inv hu) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_four, h1, h2, h3, Matrix.one_apply_eq] at hp
  rw [Cell.effective]
  exact inv_eq_of_mul_eq_one_left (by linarith)

theorem cylinder_axisymmetric (l R : ℝ) (hl : 0 < l) (hR : 0 < R) :
    (cylinder l R hl hR).Axisymmetric := fun x y _ h => by
  change rsq x < R ^ 2 ↔ rsq y < R ^ 2
  rw [h]

/-- The axial density of a cylinder is the mass of its content per unit length. -/
theorem cylinder_axial {l R ρ : ℝ} (hl : 0 < l) (hR : 0 < R) (hρ : 0 < ρ) :
    (cylinder l R hl hR).density ρ 0 0 = ρ * π * R ^ 2 := by
  set C := cylinder l R hl hR with hC
  refine le_antisymm (density_order C hρ hR C.within).2 ?_
  have h := C.density_form (ρ := ρ) ((1 : ℝ) • Pi.single 0 1)
    (C.synth_isField ((1 : ℝ) • Pi.single 0 1))
  rw [quad_axis] at h
  have hmot (x : X) : ‖motion ((1 : ℝ) • Pi.single 0 1) x‖ ^ 2 = 1 := by
    rw [motion_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have hcell : ∫ x in C.cell, ‖motion ((1 : ℝ) • Pi.single 0 1) x‖ ^ 2 = l * (π * R ^ 2) := by
    have h1 := (axial_sq hl.le (disk_area hR).1 (disk_measurable R)).2
    rw [(disk_area hR).2] at h1
    rw [← h1]
    simp only [hmot]
    have h2 : ∀ x : X, disk R (x 1, x 2) ^ 2 = C.lift.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : rsq x < R ^ 2
      · rw [Set.indicator_of_mem (show x ∈ C.lift from hx),
          show disk R (x 1, x 2) = 1 from ite_eq_left hx, one_pow]
      · rw [Set.indicator_of_notMem (show x ∉ C.lift from hx),
          show disk R (x 1, x 2) = 0 from ite_eq_right hx]; norm_num
    simp only [h2]
    rw [integral_indicator C.isOpen.measurableSet, Measure.restrict_restrict C.isOpen.measurableSet]
    rfl
  rw [hcell] at h
  have h3 : 0 ≤ ρ * ∫ x in slab 0 C.length \ C.lift,
      ‖synth C.field ((1 : ℝ) • Pi.single 0 1) x‖ ^ 2 :=
    mul_nonneg hρ.le (integral_nonneg fun x => sq_nonneg _)
  have h4 : l * (ρ * π * R ^ 2) ≤ l * C.density ρ 0 0 := by
    have h5 : l * (1 ^ 2 * C.density ρ 0 0) = ρ * (l * (π * R ^ 2)) + _ := h
    linarith
  exact le_of_mul_le_mul_left h4 hl

/-- **Theorem 6, comparison with a steady jet.** Let the cell lie in the cylinder of radius `R`.
The density of the fluid is positive, and both wakes have the same nonzero thrust and the same
positive growth speed. For zero side forces and torque, the periodic wake has a smaller
wake-energy term than the steady cylindrical wake of a nozzle of diameter `d` if and only if its
effective axial density is larger. For free side forces and torque, its least wake-energy term is
smaller if and only if its axial density is larger. In both cases `d / 2 < R`. -/
theorem pulsed_criterion (C : Cell) {ρ V T R d : ℝ} (hρ : 0 < ρ) (hV : 0 < V) (hT : T ≠ 0)
    (hR : 0 < R) (hd : 0 < d) (hin : ∀ x ∈ C.lift, rsq x ≤ R ^ 2) :
    (cylinder C.length (d / 2) C.length_pos (half_pos hd)).floor ρ V ![T, 0, 0, 0] =
        T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) ∧
    (C.floor ρ V ![T, 0, 0, 0] < T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) ↔
      ρ * π * (d / 2) ^ 2 < C.effective ρ) ∧
    (T ^ 2 / (2 * V * C.density ρ 0 0) < T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) ↔
      ρ * π * (d / 2) ^ 2 < C.density ρ 0 0) ∧
    (ρ * π * (d / 2) ^ 2 < C.density ρ 0 0 → d / 2 < R) ∧
    (ρ * π * (d / 2) ^ 2 < C.effective ρ → d / 2 < R) := by
  have hπ := Real.pi_pos
  obtain ⟨hm, he⟩ := C.axial_pos hρ
  obtain ⟨h1, h2⟩ := density_order C hρ hR hin
  have ha : 0 < ρ * π * (d / 2) ^ 2 := by positivity
  have hiff {m : ℝ} (hm : 0 < m) :
      T ^ 2 / (2 * V * m) < T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) ↔
        ρ * π * (d / 2) ^ 2 < m := by
    rw [div_lt_div_iff_of_pos_left (by positivity) (by positivity) (by positivity)]
    exact mul_lt_mul_iff_right₀ (by positivity)
  have hwide (h : ρ * π * (d / 2) ^ 2 < C.density ρ 0 0) : d / 2 < R := by
    have h3 : ρ * π * (d / 2) ^ 2 < ρ * π * R ^ 2 := h.trans_le h2
    exact lt_of_pow_lt_pow_left₀ 2 hR.le (lt_of_mul_lt_mul_left h3 (by positivity))
  refine ⟨?_, ?_, hiff hm, hwide, fun h => hwide (h.trans_le h1)⟩
  · rw [axial_floor _ hρ hV, axisymmetric_density _ (cylinder_axisymmetric _ _ _ _) hρ,
      cylinder_axial _ _ hρ]
  · rw [axial_floor _ hρ hV]; exact hiff he

/-! ### The reference axis -/

theorem axisChange_apply (a b : ℝ) (q : Fin 4 → ℝ) :
    axisChange a b *ᵥ q = ![q 0, q 1 - b * q 3, q 2 + a * q 3, q 3] := by
  ext i; fin_cases i <;> simp [axisChange, mulVec, dotProduct, Fin.sum_univ_four]; ring

theorem axisChange_inv (a b : ℝ) : axisChange (-a) (-b) * axisChange a b = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [axisChange]

theorem motion_moved (a b : ℝ) (q : Fin 4 → ℝ) (x : X) :
    motion ![q 0, q 1 - b * q 3, q 2 + a * q 3, q 3] (x - !₂[0, a, b]) = motion q x := by
  rw [motion_eq, motion_eq]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

theorem moved_quadratic (C : Cell) {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) (q : Fin 4 → ℝ) :
    q ⬝ᵥ ((C.moved a b).density ρ *ᵥ q) = ![q 0, q 1 - b * q 3, q 2 + a * q 3, q 3] ⬝ᵥ
      (C.density ρ *ᵥ ![q 0, q 1 - b * q 3, q 2 + a * q 3, q 3]) := by
  set c : X := !₂[0, a, b] with hc
  have hc0 : c 0 = 0 := by simp [hc]
  have hto : Lateral (LinearIsometryEquiv.refl ℝ X) (-c) :=
    ⟨fun x => rfl, by rw [PiLp.neg_apply, hc0, neg_zero]⟩
  have hback : Lateral (LinearIsometryEquiv.refl ℝ X) c := ⟨fun x => rfl, hc0⟩
  refine le_antisymm (hto.energy_le (C := C.moved a b) (D := C) rfl (fun x hx => ?_)
    (fun x => ?_) hρ) (hback.energy_le (C := C) (D := C.moved a b) rfl (fun x hx => ?_)
    (fun x => ?_) hρ)
  · have h : x - c ∈ C.lift := hx
    rwa [sub_eq_add_neg] at h
  · have h := motion_moved a b q x
    rw [← hc, sub_eq_add_neg] at h
    exact h.symm
  · change x + c - c ∈ C.lift
    rwa [add_sub_cancel_right]
  · have h := motion_moved a b q (x + c)
    rw [← hc, add_sub_cancel_right] at h
    exact h

/-- Two quadratic forms that correspond under the change of the axis. -/
theorem axis_congruence {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a b : ℝ) (hq : ∀ q : Fin 4 → ℝ, q ⬝ᵥ (A *ᵥ q) =
      ![q 0, q 1 - b * q 3, q 2 + a * q 3, q 3] ⬝ᵥ
        (B *ᵥ ![q 0, q 1 - b * q 3, q 2 + a * q 3, q 3])) :
    A = (axisChange a b)ᵀ * B * axisChange a b ∧
      ∀ F, form A ((axisChange a b)ᵀ *ᵥ F) = form B F := by
  have hS : IsUnit (axisChange a b).det := by
    have h := congrArg det (axisChange_inv a b)
    rw [det_mul, det_one] at h
    exact IsUnit.of_mul_eq_one_right _ h
  have hd : A = (axisChange a b)ᵀ * B * axisChange a b := by
    have hq' (q : Fin 4 → ℝ) : q ⬝ᵥ (A *ᵥ q) =
        q ⬝ᵥ (((axisChange a b)ᵀ * B * axisChange a b) *ᵥ q) := by
      have hr : q ⬝ᵥ (((axisChange a b)ᵀ * B * axisChange a b) *ᵥ q) =
          (axisChange a b *ᵥ q) ⬝ᵥ (B *ᵥ (axisChange a b *ᵥ q)) := by
        rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec q, vecMul_transpose]
      rw [hr, axisChange_apply, hq]
    have hh2 : ((axisChange a b)ᵀ * B * axisChange a b).IsHermitian := by
      have := isHermitian_conjTranspose_mul_mul (axisChange a b) hB
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    ext i j
    rw [entry_polar hA, entry_polar hh2, hq', hq', hq']
  refine ⟨hd, fun F => ?_⟩
  have hST : IsUnit (axisChange a b)ᵀ.det := by rwa [det_transpose]
  rw [hd, form, form, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ _ (axisChange a b)ᵀ,
    nonsing_inv_mul _ hST, one_mulVec, dotProduct_mulVec, mulVec_transpose, vecMul_vecMul,
    mul_nonsing_inv _ hS, vecMul_one]

/-- **Theorem 5, the reference axis.** When the cell is moved sideways by `(0, a, b)`, which is
the same as moving the reference axis by `(0, -a, -b)`, its density changes by congruence with
`axisChange a b`. The wake-energy term stays the same when the load is transformed by the
transpose of `axisChange a b`. The density of the fluid and the growth speed are positive. -/
theorem axis_shift (C : Cell) {ρ V : ℝ} (hρ : 0 < ρ) (_hV : 0 < V) (a b : ℝ) :
    (C.moved a b).density ρ = (axisChange a b)ᵀ * C.density ρ * axisChange a b ∧
    ∀ F, (C.moved a b).floor ρ V ((axisChange a b)ᵀ *ᵥ F) = C.floor ρ V F := by
  obtain ⟨h1, h2⟩ := axis_congruence ((C.moved a b).density_posDef hρ).1 (C.density_posDef hρ).1 a b
    (moved_quadratic C hρ a b)
  exact ⟨h1, fun F => by rw [Cell.floor, Cell.floor, h2]⟩

/-- A solenoidal field stays solenoidal under a translation, with the same energy. -/
theorem translate_sol {u : Flow} (hu : u ∈ sol) (c : X) :
    ∃ v ∈ sol, (⇑v =ᵐ[volume] fun x => u (x - c)) ∧ ‖v‖ = ‖u‖ := by
  have hmp : MeasurePreserving (fun x : X => x - c) volume volume :=
    measurePreserving_sub_right volume c
  set T : Flow →ₗᵢ[ℝ] Flow := Lp.compMeasurePreservingₗᵢ ℝ (fun x : X => x - c) hmp
  have hT : ⇑(T u) =ᵐ[volume] fun x => u (x - c) := Lp.coeFn_compMeasurePreserving u hmp
  refine ⟨T u, ?_, hT, T.norm_map u⟩
  rw [mem_sol_iff] at hu ⊢
  intro φ hφ hc
  rw [← hu (fun x => φ (x + c)) (hφ.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight c))]
  have h1 : ∫ x, ⟪T u x, grad φ x⟫_ℝ = ∫ x, ⟪u (x - c), grad φ x⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hT] with x hx
    rw [hx]
  rw [h1, ← integral_add_right_eq_self _ c]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 : grad (fun x => φ (x + c)) x = grad φ (x + c) := by
    unfold grad; rw [fderiv_comp_add_right]
  simp only [add_sub_cancel_right, h2]

/-- The energy of the field of a region does not grow under a translation. -/
theorem motionField_translate {D E : Region} {c : X} {p q : Fin 4 → ℝ}
    (hset : ∀ x ∈ E.set, x - c ∈ D.set) (hmot : ∀ x, motion p (x - c) = motion q x) :
    ‖motionField E q‖ ^ 2 ≤ ‖motionField D p‖ ^ 2 := by
  obtain ⟨h1, -, h3⟩ := motionField_facts D p
  obtain ⟨v, hv, hrep, hn⟩ := translate_sol h1 c
  rw [← hn]
  refine kelvin hv ?_
  have h3' : ∀ᵐ x ∂(volume : Measure X), x ∈ D.set → motionField D p x = motion p x := h3
  have h4 := (measurePreserving_sub_right (volume : Measure X) c).quasiMeasurePreserving.ae h3'
  change ∀ᵐ x ∂(volume : Measure X), x ∈ E.set → v x = motion q x
  filter_upwards [h4, hrep] with x hx hr he
  rw [hr, hx (hset x he), hmot]

/-- **Theorem 5, the reference axis, for the hull.** When the hull with `N ≥ 1` cells is moved
sideways by `(0, a, b)`, its virtual mass changes by the same congruence, and its quadratic form
stays the same for the impulse transformed by the transpose of `axisChange a b`. The density of
the fluid is positive. -/
theorem axis_shift_hull (H : Hull) {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (hN : 1 ≤ N) (s a b : ℝ) :
    setMass ((fun x => x + !₂[0, a, b]) '' H.set N s) ρ =
        (axisChange a b)ᵀ * H.mass ρ N s * axisChange a b ∧
      ∀ F, form (setMass ((fun x => x + !₂[0, a, b]) '' H.set N s) ρ) ((axisChange a b)ᵀ *ᵥ F) =
        form (H.mass ρ N s) F := by
  set c : X := !₂[0, a, b] with hc
  set D := H.region N hN s with hD
  let E : Region := ⟨(fun x => x + c) '' H.set N s,
    (Homeomorph.addRight c).isOpenMap _ D.isOpen, D.nonempty.image _,
    (LipschitzWith.of_dist_le_mul fun x y => by simp :
      LipschitzWith 1 fun x : X => x + c).isBounded_image D.bounded⟩
  have hE : setMass ((fun x => x + c) '' H.set N s) ρ = virtualMass E ρ :=
    dite_eq_left ⟨E.isOpen, E.nonempty, E.bounded⟩
  rw [hE, H.mass_eq ρ hN]
  refine axis_congruence (virtualMass_posDef E hρ).1 (virtualMass_posDef D hρ).1 a b fun q => ?_
  rw [virtualMass_quadratic, virtualMass_quadratic]
  congr 1
  refine le_antisymm (motionField_translate (c := c) ?_ fun x => ?_)
    (motionField_translate (c := -c) ?_ fun x => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    change x + c - c ∈ H.set N s
    rwa [add_sub_cancel_right]
  · rw [hc]; exact motion_moved a b q x
  · intro x hx
    rw [sub_neg_eq_add]
    exact ⟨x, hx, rfl⟩
  · have h := motion_moved a b q (x + c)
    rw [← hc, add_sub_cancel_right] at h
    rw [sub_neg_eq_add]; exact h.symm

end Wake
end

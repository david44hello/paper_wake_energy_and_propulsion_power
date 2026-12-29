-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.PerField
public import Wake.Lipschitz

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### The union of closed cells behind the hull -/

namespace Hull
variable (H : Hull)

/-- The closed union whose interior is the hull. -/
def hullUnion (N : ℕ) : Set X :=
  (⋃ j ∈ Finset.range N, shift (j * H.length) '' closure H.cell) ∪
    shift (N * H.length) '' closure H.cap

theorem base_eq (N : ℕ) : H.base N = interior (H.hullUnion N) := rfl

theorem closed_union (N : ℕ) : IsClosed (H.hullUnion N) := by
  refine IsClosed.union ?_ ?_
  · refine (Finset.range N).finite_toSet.isClosed_biUnion fun j _ => ?_
    exact (shiftHomeo (j * H.length)).isClosedMap _ isClosed_closure
  · exact (shiftHomeo (N * H.length)).isClosedMap _ isClosed_closure

theorem closure_base_subset (N : ℕ) : closure (H.base N) ⊆ H.hullUnion N :=
  closure_minimal interior_subset (H.closed_union N)

theorem closure_cell_within {x : X} (hx : x ∈ closure H.cell) :
    0 ≤ x 0 ∧ x 0 ≤ H.length ∧ rsq x ≤ H.radius ^ 2 ∧ x ∈ closure H.lift := by
  have hc : IsClosed {x : X | 0 ≤ x 0 ∧ x 0 ≤ H.length ∧ rsq x ≤ H.radius ^ 2} :=
    (isClosed_le continuous_const (coord_continuous 0)).inter
      ((isClosed_le (coord_continuous 0) continuous_const).inter
        (isClosed_le rsq_continuous continuous_const))
  have hsub : H.cell ⊆ {x : X | 0 ≤ x 0 ∧ x 0 ≤ H.length ∧ rsq x ≤ H.radius ^ 2} :=
    fun y hy => ⟨hy.2.1.le, hy.2.2.le, H.within y hy.1⟩
  have h := closure_minimal hsub hc hx
  exact ⟨h.1, h.2.1, h.2.2, closure_mono Set.inter_subset_left hx⟩

theorem closure_cap_within {x : X} (hx : x ∈ closure H.cap) :
    0 ≤ x 0 ∧ x 0 ≤ H.capLength ∧ rsq x ≤ H.capRadius ^ 2 := by
  have hc : IsClosed {x : X | 0 ≤ x 0 ∧ x 0 ≤ H.capLength ∧ rsq x ≤ H.capRadius ^ 2} :=
    (isClosed_le continuous_const (coord_continuous 0)).inter
      ((isClosed_le (coord_continuous 0) continuous_const).inter
        (isClosed_le rsq_continuous continuous_const))
  exact closure_minimal (fun y hy => H.cap_within y hy) hc hx

theorem closure_lift_shift (j : ℤ) (x : X) :
    shift (j * H.length) x ∈ closure H.lift ↔ x ∈ closure H.lift := by
  have h : shiftHomeo (j * H.length) ⁻¹' H.lift = H.lift := by
    ext y; exact H.toCell.lift_shift j y
  have h2 := (shiftHomeo (j * H.length)).preimage_closure H.lift
  rw [h] at h2
  exact Set.ext_iff.1 h2 x

/-- Points of the closed union behind the cap lie in the closed periodic set. -/
theorem union_cells {N : ℕ} {x : X} (hx : x ∈ H.hullUnion N) (h : x 0 < N * H.length) :
    0 ≤ x 0 ∧ x ∈ closure H.lift := by
  rcases hx with hx | hx
  · simp only [Set.mem_iUnion] at hx
    obtain ⟨j, _, hj⟩ := hx
    rw [mem_shift_image] at hj
    obtain ⟨h1, _, _, h4⟩ := H.closure_cell_within hj
    rw [shift_zero_coord] at h1
    constructor
    · have : 0 ≤ (j : ℝ) * H.length := mul_nonneg (Nat.cast_nonneg j) H.length_pos.le
      linarith
    · have h5 := H.closure_lift_shift (-(j : ℤ)) x
      push_cast at h5
      rw [neg_mul] at h5
      exact h5.1 h4
  · rw [mem_shift_image] at hx
    have h1 := (H.closure_cap_within hx).1
    rw [shift_zero_coord] at h1
    linarith

theorem union_within {N : ℕ} {x : X} (hx : x ∈ H.hullUnion N) :
    0 ≤ x 0 ∧ x 0 ≤ N * H.length + H.capLength ∧
      (rsq x ≤ H.radius ^ 2 ∨ rsq x ≤ H.capRadius ^ 2) := by
  have hN : 0 ≤ (N : ℝ) * H.length := mul_nonneg (Nat.cast_nonneg N) H.length_pos.le
  rcases hx with hx | hx
  · simp only [Set.mem_iUnion, Finset.mem_range] at hx
    obtain ⟨j, hjN, hj⟩ := hx
    rw [mem_shift_image] at hj
    obtain ⟨h1, h2, h3, _⟩ := H.closure_cell_within hj
    rw [shift_zero_coord] at h1 h2
    rw [rsq_shift] at h3
    have hj0 : 0 ≤ (j : ℝ) * H.length := mul_nonneg (Nat.cast_nonneg j) H.length_pos.le
    have hj1 : ((j : ℝ) + 1) * H.length ≤ N * H.length :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) H.length_pos.le
    exact ⟨by linarith, by linarith [H.capLength_nonneg], Or.inl h3⟩
  · rw [mem_shift_image] at hx
    obtain ⟨h1, h2, h3⟩ := H.closure_cap_within hx
    rw [shift_zero_coord] at h1 h2
    rw [rsq_shift] at h3
    exact ⟨by linarith, by linarith, Or.inr h3⟩

/-- An open subset of a half-space `0 ≤ x 0` lies in `0 < x 0`, and the same on the right. -/
theorem base_within {N : ℕ} {x : X} (hx : x ∈ H.base N) :
    0 < x 0 ∧ x 0 < N * H.length + H.capLength ∧
      (rsq x ≤ H.radius ^ 2 ∨ rsq x ≤ H.capRadius ^ 2) := by
  have hopen : IsOpen (H.base N) := isOpen_interior
  have hsub := H.union_within (interior_subset hx)
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 hopen x hx
  have hmove (t : ℝ) (ht : |t| < e) : shift t x ∈ H.hullUnion N := by
    apply interior_subset
    apply hb
    rw [mem_ball_iff_norm, shift, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one,
      Real.norm_eq_abs]
    exact ht
  have h1 := (H.union_within (hmove (-(e / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith))).1
  have h2 := (H.union_within (hmove (e / 2) (by rw [abs_of_pos] <;> linarith))).2.1
  rw [shift_zero_coord] at h1 h2
  exact ⟨by linarith, by linarith, hsub.2.2⟩

/-- Inside a cell, away from the faces, the hull contains the periodic set. -/
theorem lift_subset_base {N : ℕ} {j : ℤ} (hj0 : 0 ≤ j) (hjN : j < N) {x : X} (hx : x ∈ H.lift)
    (hs : x ∈ slab (j * H.length) ((j + 1) * H.length)) : x ∈ H.base N := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  rw [base_eq]
  have hopen : IsOpen (H.lift ∩ slab (((n : ℤ) : ℝ) * H.length)
      ((((n : ℤ) : ℝ) + 1) * H.length)) := H.isOpen.inter (slab_open _ _)
  refine interior_maximal ?_ hopen ⟨hx, hs⟩
  rintro y ⟨hy, hys⟩
  left
  simp only [Set.mem_iUnion, Finset.mem_range]
  refine ⟨n, by exact_mod_cast hjN, ?_⟩
  rw [mem_shift_image]
  apply subset_closure
  constructor
  · have h := (H.toCell.lift_shift (-(n : ℤ)) y).2 hy
    push_cast at h; rwa [neg_mul] at h
  · obtain ⟨h1, h2⟩ := hys
    push_cast at h1 h2
    constructor
    · rw [shift_zero_coord]; linarith
    · rw [shift_zero_coord]; linarith

theorem region_facts' (N : ℕ) (hN : 1 ≤ N) (a : ℝ) :
    IsOpen (H.set N a) ∧ (H.set N a).Nonempty ∧ Bornology.IsBounded (H.set N a) := by
  have hopen : IsOpen (H.base N) := isOpen_interior
  refine ⟨(shiftHomeo a).isOpenMap _ hopen, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := H.toCell.cell_nonempty
    refine ⟨_, x, H.lift_subset_base (j := 0) le_rfl (by exact_mod_cast hN) hx.1 ?_, rfl⟩
    simpa using hx.2
  · have hb : Bornology.IsBounded (H.base N) := by
      set A := (N : ℝ) * H.length + H.capLength
      set B := max (H.radius ^ 2) (H.capRadius ^ 2)
      have hA : 0 ≤ A := add_nonneg (mul_nonneg (Nat.cast_nonneg N) H.length_pos.le)
        H.capLength_nonneg
      have hB : 0 ≤ B := (sq_nonneg _).trans (le_max_left _ _)
      refine (Metric.isBounded_closedBall (x := (0 : X)) (r := √(A ^ 2 + B))).subset ?_
      intro x hx
      obtain ⟨h1, h2, h3⟩ := H.base_within hx
      have h3' : rsq x ≤ B := h3.elim (fun h => h.trans (le_max_left _ _))
        fun h => h.trans (le_max_right _ _)
      rw [mem_closedBall_zero_iff]
      apply Real.le_sqrt_of_sq_le
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      unfold rsq at h3'
      nlinarith
    have hL : LipschitzWith 1 (shift a) := LipschitzWith.of_dist_le_mul fun x y => by
      simp [shift]
    exact hL.isBounded_image hb

/-! ### The two end regions -/

/-- The left end of the hull does not depend on the number of cells. -/
theorem base_left {N : ℕ} (hN : 2 ≤ N) :
    H.base N ∩ {x | x 0 < H.length} = H.base 2 ∩ {x | x 0 < H.length} := by
  have hO : IsOpen {x : X | x 0 < H.length} := isOpen_lt (coord_continuous 0) continuous_const
  have hu (M : ℕ) (hM : 2 ≤ M) : H.hullUnion M ∩ {x | x 0 < H.length} =
      closure H.cell ∩ {x | x 0 < H.length} := by
    ext x
    constructor
    · rintro ⟨hx, hl⟩
      have hl' : x 0 < H.length := hl
      refine ⟨?_, hl⟩
      rcases hx with hx | hx
      · simp only [Set.mem_iUnion] at hx
        obtain ⟨j, _, hj⟩ := hx
        rw [mem_shift_image] at hj
        rcases Nat.eq_zero_or_pos j with rfl | hjp
        · simpa using hj
        · have h1 := (H.closure_cell_within hj).1
          rw [shift_zero_coord] at h1
          have : H.length ≤ (j : ℝ) * H.length := by
            have : (1 : ℝ) ≤ j := by exact_mod_cast hjp
            nlinarith [H.length_pos]
          linarith
      · rw [mem_shift_image] at hx
        have h1 := (H.closure_cap_within hx).1
        rw [shift_zero_coord] at h1
        have : H.length ≤ (M : ℝ) * H.length := by
          have : (2 : ℝ) ≤ M := by exact_mod_cast hM
          nlinarith [H.length_pos]
        linarith
    · rintro ⟨hx, hl⟩
      refine ⟨Or.inl ?_, hl⟩
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨0, by omega, x, hx, by simp⟩
  rw [base_eq, base_eq, ← hO.interior_eq, ← interior_inter, ← interior_inter,
    hu N hN, hu 2 le_rfl]

theorem left_disjoint {N : ℕ} (hN : 2 ≤ N) {x : X} (hx : x ∈ H.leftExterior) : x ∉ H.base N := by
  intro h
  have h2 : x ∈ H.base N ∩ {x | x 0 < H.length} := ⟨h, hx.1⟩
  rw [H.base_left hN] at h2
  exact hx.2 (subset_closure h2)

/-- The right end of the hull does not depend on the number of cells. -/
theorem base_right {N : ℕ} (hN : 2 ≤ N) (x : X) (hx : ((N : ℝ) - 1) * H.length < x 0) :
    x ∈ H.base N ↔ shift (-(((N : ℝ) - 2) * H.length)) x ∈ H.base 2 := by
  set a : ℝ := ((N : ℝ) - 2) * H.length with ha
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha0 : 0 ≤ a := mul_nonneg (by linarith) H.length_pos.le
  have hO : IsOpen {x : X | ((N : ℝ) - 1) * H.length < x 0} :=
    isOpen_lt continuous_const (coord_continuous 0)
  have hu (y : X) (hy : ((N : ℝ) - 1) * H.length < y 0) :
      y ∈ H.hullUnion N ↔ shift (-a) y ∈ H.hullUnion 2 := by
    have hcap : (y ∈ shift (N * H.length) '' closure H.cap) ↔
        shift (-a) y ∈ shift ((2 : ℕ) * H.length) '' closure H.cap := by
      rw [mem_shift_image, mem_shift_image, shift_shift]
      have : -(((2 : ℕ) : ℝ) * H.length) + -a = -(N * H.length) := by
        rw [ha]; push_cast; ring
      rw [this]
    constructor
    · rintro (h | h)
      · left
        simp only [Set.mem_iUnion, Finset.mem_range] at h ⊢
        obtain ⟨j, hjN, hj⟩ := h
        rw [mem_shift_image] at hj
        have h1 := (H.closure_cell_within hj).2.1
        rw [shift_zero_coord] at h1
        have hj1 : N - 1 ≤ j := by
          by_contra hlt
          have h2 : j + 2 ≤ N := by omega
          have h3 : ((j : ℝ) + 2) ≤ N := by exact_mod_cast h2
          nlinarith [H.length_pos]
        have hj2 : (j : ℝ) = N - 1 := by
          have : j + 1 = N := by omega
          have : (j : ℝ) + 1 = N := by exact_mod_cast this
          linarith
        refine ⟨1, by norm_num, ?_⟩
        rw [mem_shift_image, shift_shift]
        have : -(((1 : ℕ) : ℝ) * H.length) + -a = -(j * H.length) := by
          rw [ha, hj2]; push_cast; ring
        rwa [this]
      · exact Or.inr (hcap.1 h)
    · rintro (h | h)
      · left
        simp only [Set.mem_iUnion, Finset.mem_range] at h ⊢
        obtain ⟨j, hj2, hj⟩ := h
        refine ⟨N - 2 + j, by omega, ?_⟩
        rw [mem_shift_image, shift_shift] at hj
        rw [mem_shift_image]
        have : -(((N - 2 + j : ℕ) : ℝ) * H.length) = -(j * H.length) + -a := by
          rw [ha]; push_cast [Nat.cast_sub hN]; ring
        rwa [this]
      · exact Or.inr (hcap.2 h)
  have hO2 : IsOpen {y : X | ((N : ℝ) - 1) * H.length < (shift a y) 0} :=
    hO.preimage (shift_continuous a)
  constructor
  · intro h
    have h1 : x ∈ H.base N ∩ {x | ((N : ℝ) - 1) * H.length < x 0} := ⟨h, hx⟩
    have hop : IsOpen (shift a ⁻¹' (H.base N ∩ {x | ((N : ℝ) - 1) * H.length < x 0})) :=
      (isOpen_interior.inter hO).preimage (shift_continuous a)
    refine interior_maximal ?_ hop (by simpa [shift_shift_neg] using h1)
    rintro y ⟨hy1, hy2⟩
    have := (hu _ hy2).1 (interior_subset hy1)
    rwa [shift_neg_shift] at this
  · intro h
    have hop : IsOpen (shift (-a) ⁻¹' H.base 2 ∩ {x | ((N : ℝ) - 1) * H.length < x 0}) :=
      (isOpen_interior.preimage (shift_continuous (-a))).inter hO
    refine interior_maximal ?_ hop ⟨h, hx⟩
    rintro y ⟨hy1, hy2⟩
    exact (hu y hy2).2 (interior_subset hy1)

theorem right_disjoint {N : ℕ} (hN : 2 ≤ N) {x : X}
    (hx : shift (-(N * H.length)) x ∈ H.rightExterior) : x ∉ H.base N := by
  intro h
  have h0 : -H.length < (shift (-(N * H.length)) x) 0 := hx.1
  rw [shift_zero_coord] at h0
  have h1 : ((N : ℝ) - 1) * H.length < x 0 := by linarith
  have h2 := (H.base_right hN x h1).1 h
  apply hx.2
  apply subset_closure
  refine ⟨shift (-(((N : ℝ) - 2) * H.length)) x, ⟨h2, ?_⟩, ?_⟩
  · change H.length < (shift _ x) 0
    rw [shift_zero_coord]; linarith
  · rw [shift_shift]; congr 1; ring

/-- Off the left exterior, the first cell belongs to the closed periodic set. -/
theorem left_support {x : X} (hx : x ∈ box 0 H.length) (h : x ∉ H.leftExterior) :
    x ∈ closure H.lift := by
  have h1 : x ∈ closure (H.base 2 ∩ {x | x 0 < H.length}) := by
    by_contra hn; exact h ⟨hx.2, hn⟩
  have h2 := H.closure_base_subset 2 (closure_mono Set.inter_subset_left h1)
  exact (H.union_cells h2 (by push_cast; nlinarith [hx.2, H.length_pos])).2

theorem right_support {x : X} (hx : x ∈ slab 0 H.length)
    (h : shift (-H.length) x ∉ H.rightExterior) : x ∈ closure H.lift := by
  have h1 : shift (-H.length) x ∈
      closure (shift (-(2 * H.length)) '' (H.base 2 ∩ {x | H.length < x 0})) := by
    by_contra hn
    refine h ⟨?_, hn⟩
    change -H.length < (shift _ x) 0
    rw [shift_zero_coord]; linarith [hx.1]
  have h2 := (shiftHomeo (-(2 * H.length))).image_closure (H.base 2 ∩ {x | H.length < x 0})
  have h3 : shift (-H.length) x ∈ shiftHomeo (-(2 * H.length)) ''
      closure (H.base 2 ∩ {x | H.length < x 0}) := by rw [h2]; exact h1
  obtain ⟨y, hy, hyx⟩ := h3
  have hy2 : y = shift H.length x := by
    have : shift (-(2 * H.length)) y = shift (-H.length) x := hyx
    have h4 := congrArg (shift (2 * H.length)) this
    rw [shift_shift_neg, shift_shift] at h4
    rw [h4]; congr 1; ring
  have h5 := H.closure_base_subset 2 (closure_mono Set.inter_subset_left hy)
  have h6 := (H.union_cells h5 (by
    rw [hy2, shift_zero_coord]; push_cast; linarith [hx.2])).2
  rw [hy2] at h6
  have h7 := H.closure_lift_shift 1 x
  simp only [Int.cast_one, one_mul] at h7
  exact h7.1 h6

theorem base_bounded (N : ℕ) (hN : 1 ≤ N) : ∃ A : ℝ, 0 < A ∧ ∀ x ∈ closure (H.base N), ‖x‖ ≤ A := by
  have hb := (H.region_facts' N hN 0).2.2
  have he : H.set N 0 = H.base N := by simp [Hull.set]
  rw [he] at hb
  obtain ⟨A, hA⟩ := hb.closure.subset_closedBall (0 : X)
  refine ⟨max A 1, by positivity, fun x hx => ?_⟩
  exact (mem_closedBall_zero_iff.1 (hA hx)).trans (le_max_left _ _)

/-- Far away the left exterior is a half-space. -/
theorem left_far : ∃ A : ℝ, 0 < A ∧ ∀ x : X, A < ‖x‖ →
    (x ∈ H.leftExterior ↔ x 0 < H.length) := by
  obtain ⟨A, hA, h⟩ := H.base_bounded 2 (by norm_num)
  refine ⟨A, hA, fun x hx => ⟨fun h => h.1, fun hl => ⟨hl, fun hc => ?_⟩⟩⟩
  exact absurd (h x (closure_mono Set.inter_subset_left hc)) (not_le.2 hx)

theorem right_far : ∃ A : ℝ, 0 < A ∧ ∀ x : X, A < ‖x‖ →
    (x ∈ H.rightExterior ↔ -H.length < x 0) := by
  obtain ⟨A, hA, h⟩ := H.base_bounded 2 (by norm_num)
  refine ⟨A + 2 * H.length, by linarith [H.length_pos], fun x hx =>
    ⟨fun h => h.1, fun hl => ⟨hl, fun hc => ?_⟩⟩⟩
  have hsub : closure (shift (-(2 * H.length)) '' (H.base 2 ∩ {x | H.length < x 0})) ⊆
      Metric.closedBall 0 (A + 2 * H.length) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, shift]
    refine (norm_add_le _ _).trans (add_le_add (h y (subset_closure hy.1)) ?_)
    rw [norm_smul, norm_unitVec, mul_one, norm_neg, Real.norm_of_nonneg]
    linarith [H.length_pos]
  have := mem_closedBall_zero_iff.1 (hsub hc)
  linarith

theorem left_open : IsOpen H.leftExterior :=
  (isOpen_lt (coord_continuous 0) continuous_const).sdiff isClosed_closure

theorem right_open : IsOpen H.rightExterior :=
  (isOpen_lt continuous_const (coord_continuous 0)).sdiff isClosed_closure

end Hull

/-- The boundary of a regular cell is a null set. -/
theorem closure_lift_ae {C : Cell} (hC : C.Regular) :
    ∀ᵐ x ∂(volume : Measure X), x ∈ closure C.lift → x ∈ C.lift := by
  have h := hC.boundary.localCone.frontier_null C.isOpen
  have h2 : ∀ᵐ x ∂(volume : Measure X), x ∉ frontier C.lift := measure_eq_zero_iff_ae_notMem.1 h
  filter_upwards [h2] with x hx hc
  by_contra hn
  exact hx ⟨hc, by rwa [C.isOpen.interior_eq]⟩

end Wake
end

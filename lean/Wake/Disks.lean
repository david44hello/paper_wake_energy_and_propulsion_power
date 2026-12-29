-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Comparison
public import Wake.Rows
public import Wake.TestFields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### Oblate spheroids and their periodic rows -/

theorem spheroid_mono {R e e' : ℝ} (he : 0 < e) (hee : e ≤ e') :
    spheroidSet R e ⊆ spheroidSet R e' := by
  intro x hx
  have h1 : (x 0 / e) ^ 2 + rsq x < R ^ 2 := hx
  have he' : 0 < e' := he.trans_le hee
  have h2 : (x 0 / e') ^ 2 ≤ (x 0 / e) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ he.le hee 2)
  change (x 0 / e') ^ 2 + rsq x < R ^ 2
  linarith

/-- One spheroid as a region. -/
def spheroid (R e : ℝ) (hR : 0 < R) (he : 0 < e) : Region where
  set := spheroidSet R e
  isOpen := spheroid_open R e
  nonempty := ⟨0, by simp [spheroidSet, rsq, hR]⟩
  bounded := by
    refine (Metric.isBounded_closedBall (x := (0 : X)) (r := 2 * ((e + 1) * R))).subset
      fun x hx => ?_
    obtain ⟨h1, h2⟩ := spheroid_bound hR he hx
    refine ball_of_support (R := (e + 1) * R) (by positivity) ?_ ?_ le_rfl
    · exact h1.le.trans (by nlinarith)
    · exact h2.le.trans (pow_le_pow_left₀ hR.le (by nlinarith) 2)

variable {ρ l R e : ℝ}

theorem spheroidDensity_eq (hl : 0 < l) (hR : 0 < R) (he : 0 < e) :
    spheroidDensity ρ l R e = (spheroidCell l R e hl hR he).density ρ 0 0 :=
  dite_eq_left ⟨hl, hR, he⟩

theorem spheroidMass_eq (hR : 0 < R) (he : 0 < e) :
    spheroidMass ρ R e = virtualMass (spheroid R e hR he) ρ 0 0 := by
  have h2 : setMass (spheroidSet R e) ρ = virtualMass (spheroid R e hR he) ρ :=
    dite_eq_left ⟨(spheroid R e hR he).isOpen, (spheroid R e hR he).nonempty,
      (spheroid R e hR he).bounded⟩
  rw [spheroidMass, h2]

theorem spheroidDensity_pos (hρ : 0 < ρ) (hl : 0 < l) (hR : 0 < R) (he : 0 < e) :
    0 < spheroidDensity ρ l R e := by
  rw [spheroidDensity_eq hl hR he]; exact (Cell.axial_pos _ hρ).1

theorem spheroidDensity_le (hρ : 0 < ρ) (hl : 0 < l) (hR : 0 < R) (he : 0 < e) :
    spheroidDensity ρ l R e ≤ ρ * π * R ^ 2 := by
  rw [spheroidDensity_eq hl hR he]
  exact (density_order _ hρ hR (spheroidCell l R e hl hR he).within).2

/-- Thinner spheroids have a smaller density. -/
theorem spheroidDensity_mono (hρ : 0 < ρ) (hl : 0 < l) (hR : 0 < R) :
    MonotoneOn (spheroidDensity ρ l R) (Set.Ioi 0) := by
  intro e he e' he' hee
  rw [spheroidDensity_eq hl hR he, spheroidDensity_eq hl hR he']
  have hid : Lateral (LinearIsometryEquiv.refl ℝ X) 0 := ⟨fun x => rfl, rfl⟩
  have h := hid.energy_le (C := spheroidCell l R e hl hR he) (D := spheroidCell l R e' hl hR he')
    rfl (fun x hx => by
      change x + 0 ∈ spheroidLift l R e'
      rw [add_zero]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨j, spheroid_mono he hee hj⟩)
    (p := (1 : ℝ) • Pi.single 0 1) (q := (1 : ℝ) • Pi.single 0 1)
    (fun x => by change motion _ x = motion _ (x + 0); rw [add_zero]) hρ
  rw [quad_axis, quad_axis] at h
  linarith

/-- The content of the first period is one spheroid around the middle. -/
theorem spheroid_cell (hl : 0 < l) (hR : 0 < R) (he : 0 < e) (he1 : e ≤ 1) (hRl : 2 * R < l) :
    (spheroidCell l R e hl hR he).cell = shift (l / 2) '' spheroidSet R e := by
  ext x
  rw [mem_shift_image]
  have h0 : shift (-((((0 : ℤ) : ℝ) + 1 / 2) * l)) x = shift (-(l / 2)) x := by
    congr 1; push_cast; ring
  have hsmall {y : X} (hy : y ∈ spheroidSet R e) : |y 0| < R :=
    (spheroid_bound hR he hy).1.trans_le (by nlinarith)
  constructor
  · rintro ⟨hx, h1, h2'⟩
    have h2 : x 0 < l := h2'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    have hj' : shift (-(((j : ℝ) + 1 / 2) * l)) x ∈ spheroidSet R e := hj
    obtain ⟨h3, h4⟩ := abs_lt.1 (hsmall hj')
    rw [shift_zero_coord] at h3 h4
    have hjz : j = 0 := by
      have h5 : -1 < j := by
        by_contra h
        have h7 : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
        have h8 := mul_le_mul_of_nonneg_right h7 hl.le
        linarith
      have h6 : j < 1 := by
        by_contra h
        have h7 : (1 : ℝ) ≤ j := by exact_mod_cast not_lt.1 h
        have h8 := mul_le_mul_of_nonneg_right h7 hl.le
        linarith
      omega
    rw [hjz, h0] at hj'
    exact hj'
  · intro hx
    obtain ⟨h3, h4⟩ := abs_lt.1 (hsmall hx)
    rw [shift_zero_coord] at h3 h4
    refine ⟨Set.mem_iUnion.2 ⟨0, ?_⟩, by linarith, show x 0 < l by linarith⟩
    change shift (-((((0 : ℤ) : ℝ) + 1 / 2) * l)) x ∈ spheroidSet R e
    rw [h0]; exact hx

theorem spheroid_ball (hR : 0 < R) (he : 0 < e) (he1 : e ≤ 1) :
    shift (l / 2) '' spheroidSet R e ⊆ Metric.ball (middle l) R := by
  rintro _ ⟨y, hy, rfl⟩
  have h1 : (y 0 / e) ^ 2 + rsq y < R ^ 2 := hy
  have h2 : y 0 ^ 2 ≤ (y 0 / e) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y 0), pow_le_one₀ (n := 2) he.le he1]
  have h3 : shift (l / 2) y - middle l = y := by rw [shift, middle, add_sub_cancel_right]
  rw [mem_ball_iff_norm, h3]
  refine lt_of_pow_lt_pow_left₀ 2 hR.le ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold rsq at h1
  linarith

/-- The mass of one spheroid against the mass that a row of spheroids carries per period. -/
theorem spheroid_comparison : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ρ l R e : ℝ, 0 < ρ → 0 < R → 8 * R ≤ l →
    0 < e → e ≤ 1 →
      spheroidMass ρ R e ≤ (1 + C₀ * (R / l) ^ 3) * (l * spheroidDensity ρ l R e) ∧
      (1 - C₀ * (R / l) ^ 3) * (l * spheroidDensity ρ l R e) ≤ spheroidMass ρ R e := by
  obtain ⟨C₀, hC₀, h⟩ := isolated_comparison
  refine ⟨C₀, hC₀, fun ρ l R e hρ hR hRl he he1 => ?_⟩
  have hl : 0 < l := by linarith
  set D := spheroid R e hR he with hD
  set C := spheroidCell l R e hl hR he with hC
  let E : Region := ⟨shift (l / 2) '' spheroidSet R e, (shiftHomeo (l / 2)).isOpenMap _
    (spheroid_open R e), D.nonempty.image _,
    Metric.isBounded_ball.subset (spheroid_ball (l := l) hR he he1)⟩
  have hcell : E.set = C.cell := (spheroid_cell hl hR he he1 (by linarith)).symm
  set q : Fin 4 → ℝ := (1 : ℝ) • Pi.single 0 1 with hq
  obtain ⟨h1, h2⟩ := h C E R hR hRl hcell (by rw [← hcell]; exact spheroid_ball hR he he1) q
  have hmove : ‖motionField E q‖ = ‖motionField D q‖ := by
    rw [motionField_move (D := D) (E := E) (a := l / 2) rfl, LinearIsometry.norm_map]
  rw [hmove] at h1 h2
  have hmass : spheroidMass ρ R e = ρ * ‖motionField D q‖ ^ 2 := by
    rw [spheroidMass_eq hR he, ← virtualMass_quadratic, hq, quad_axis]; ring
  have hdens : l * spheroidDensity ρ l R e = ρ * ‖synth C.field q‖ ^ 2 := by
    have h3 : 1 ^ 2 * C.density ρ 0 0 = ρ / C.length * ‖synth C.field q‖ ^ 2 := by
      rw [← quad_axis]; exact C.density_quadratic ρ q (C.synth_isField q)
    rw [one_pow, one_mul] at h3
    rw [spheroidDensity_eq hl hR he, ← hC, h3]
    change l * (ρ / l * _) = _
    field_simp
  rw [hmass, hdens]
  have h1' := mul_le_mul_of_nonneg_left h1 hρ.le
  have h2' := mul_le_mul_of_nonneg_left h2 hρ.le
  constructor
  · calc _ ≤ _ := h1'
      _ = _ := by change ρ * ((1 + C₀ * (R / l) ^ 3) * _) = _; ring
  · calc _ = ρ * ((1 - C₀ * (R / l) ^ 3) * ‖synth C.field q‖ ^ 2) := by ring
      _ ≤ _ := h2'

/-! ### Theorem 6: thin disks -/

/-- **Theorem 6, thin disks.** For a period `l > 4 R` and a positive density of the fluid, the
axial density of a row of oblate spheroids of radius `R` is monotone in the thickness. Its limit
for vanishing thickness, the axial density of a row of thin disks, is `(4 / 3π) St (1 + O(St³)) ρ
π R²` with `St = 2 R / l` and one constant for all such `R` and `l`. Cited input: `LambDisk`, the
virtual mass of a single thin disk. -/
theorem thin_disks (hL : LambDisk) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ R l : ℝ, 0 < R → 4 * R < l →
      MonotoneOn (spheroidDensity ρ l R) (Set.Ioi 0) ∧ ∃ m : ℝ,
      Tendsto (spheroidDensity ρ l R) (𝓝[>] 0) (𝓝 m) ∧
      |m - 4 / (3 * π) * (2 * R / l) * (ρ * π * R ^ 2)| ≤
        C * (2 * R / l) ^ 3 * (4 / (3 * π) * (2 * R / l) * (ρ * π * R ^ 2)) := by
  obtain ⟨C₀, hC₀, hcomp⟩ := spheroid_comparison
  have hπ := Real.pi_pos
  set c : ℝ := 512 * (C₀ + 1) with hc
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  set K : ℝ := c ^ 2 * (1 + π) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K, fun R l hR hRl => ?_⟩
  have hl : 0 < l := by linarith
  have hmono := spheroidDensity_mono hρ hl hR
  have hbdd : BddBelow (spheroidDensity ρ l R '' Set.Ioi 0) :=
    ⟨0, by rintro _ ⟨e, he, rfl⟩; exact (spheroidDensity_pos hρ hl hR he).le⟩
  have hlim := hmono.tendsto_nhdsGT hbdd
  set m := sInf (spheroidDensity ρ l R '' Set.Ioi 0) with hm
  refine ⟨hmono, m, hlim, ?_⟩
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := eventually_mem_nhdsWithin
  have hone : ∀ᶠ e : ℝ in 𝓝[>] 0, e ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
    exact he.2
  have hm0 : 0 ≤ m := ge_of_tendsto hlim (by
    filter_upwards [hpos] with e he; exact (spheroidDensity_pos hρ hl hR he).le)
  have hm1 : m ≤ ρ * π * R ^ 2 := le_of_tendsto hlim (by
    filter_upwards [hpos] with e he; exact spheroidDensity_le hρ hl hR he)
  set t := R / l with ht
  have ht0 : 0 < t := div_pos hR hl
  have ht1 : t < 1 / 4 := by rw [ht, div_lt_iff₀ hl]; linarith
  set T := 8 / 3 * ρ * R ^ 3 / l with hT
  have hT0 : 0 < T := by positivity
  have hTe : 4 / (3 * π) * (2 * R / l) * (ρ * π * R ^ 2) = T := by rw [hT]; field_simp; ring
  have hSt : 2 * R / l = 2 * t := by rw [ht]; ring
  rw [hTe, hSt]
  by_cases hsmall : 8 * R ≤ l ∧ C₀ * t ^ 3 ≤ 1 / 2
  · obtain ⟨h8, hδ⟩ := hsmall
    set δ := C₀ * t ^ 3 with hδd
    have hδ0 : 0 ≤ δ := by positivity
    have hM := hL ρ R hρ hR
    have h1 : 8 / 3 * ρ * R ^ 3 ≤ (1 + δ) * (l * m) := by
      refine le_of_tendsto_of_tendsto hM ((hlim.const_mul l).const_mul (1 + δ)) ?_
      filter_upwards [hpos, hone] with e he he1
      exact (hcomp ρ l R e hρ hR h8 he he1).1
    have h2 : (1 - δ) * (l * m) ≤ 8 / 3 * ρ * R ^ 3 := by
      refine le_of_tendsto_of_tendsto ((hlim.const_mul l).const_mul (1 - δ)) hM ?_
      filter_upwards [hpos, hone] with e he he1
      exact (hcomp ρ l R e hρ hR h8 he he1).2
    have hTl : 8 / 3 * ρ * R ^ 3 = l * T := by rw [hT]; field_simp
    rw [hTl] at h1 h2
    have h3 : T ≤ (1 + δ) * m := le_of_mul_le_mul_left (by linarith) hl
    have h4 : (1 - δ) * m ≤ T := le_of_mul_le_mul_left (by linarith) hl
    have h5 : m ≤ 2 * T := by nlinarith
    have h6 : δ * m ≤ 2 * δ * T := by nlinarith
    have h7 : 2 * δ * T ≤ K * (2 * t) ^ 3 * T := by
      refine mul_le_mul_of_nonneg_right ?_ hT0.le
      have h8 : 0 ≤ t ^ 3 := by positivity
      have h9 : 2 * C₀ ≤ 8 * K := by
        have h10 : c ≤ c ^ 2 := by nlinarith
        have h11 : c ^ 2 ≤ K := by rw [hK]; nlinarith [mul_nonneg (sq_nonneg c) hπ.le]
        have h12 : C₀ ≤ c := by rw [hc]; linarith
        linarith
      calc 2 * δ = 2 * C₀ * t ^ 3 := by rw [hδd]; ring
        _ ≤ 8 * K * t ^ 3 := mul_le_mul_of_nonneg_right h9 h8
        _ = _ := by ring
    rw [abs_le]
    constructor <;> linarith
  · -- the ratio is not small, and both sides are of the same size
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have h1 : 1 ≤ c * t ^ 3 := by
      by_cases h8 : 8 * R ≤ l
      · have h2 : 1 / 2 < C₀ * t ^ 3 := not_le.1 fun h => hsmall ⟨h8, h⟩
        rw [hc]; nlinarith
      · have h2 : 1 / 8 < t := by rw [ht, lt_div_iff₀ hl]; linarith [not_le.1 h8]
        have h3 : (1 / 8 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h2.le 3
        rw [hc]; nlinarith [mul_nonneg hC₀ ht3]
    have hKt : K * (2 * t) ^ 3 * T = 8 * (c ^ 2 * t ^ 3 * T) + 8 * (c ^ 2 * t ^ 3 * (π * T)) := by
      rw [hK]; ring
    have hq1 : 0 ≤ c ^ 2 * t ^ 3 * T := by positivity
    have hq2 : 0 ≤ c ^ 2 * t ^ 3 * (π * T) := by positivity
    have h2 : m ≤ c ^ 2 * t ^ 3 * (π * T) := by
      have h3 : ρ * π * R ^ 2 * t = 3 / 8 * (π * T) := by rw [hT, ht]; field_simp
      have h4 : m * t ≤ 3 / 8 * (π * T) :=
        (mul_le_mul_of_nonneg_right hm1 ht0.le).trans (le_of_eq h3)
      have h5 : 1 ≤ (c * t ^ 3) ^ 2 := one_le_pow₀ h1
      have h6 : m * 1 ≤ m * (c * t ^ 3) ^ 2 := mul_le_mul_of_nonneg_left h5 hm0
      have h7 : m * (c * t ^ 3) ^ 2 = c ^ 2 * t ^ 5 * (m * t) := by ring
      have h8 : c ^ 2 * t ^ 5 * (m * t) ≤ c ^ 2 * t ^ 5 * (3 / 8 * (π * T)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h9 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le (by linarith)
      have h10 : c ^ 2 * t ^ 5 * (3 / 8 * (π * T)) =
          3 / 8 * t ^ 2 * (c ^ 2 * t ^ 3 * (π * T)) := by ring
      have h11 : 3 / 8 * t ^ 2 * (c ^ 2 * t ^ 3 * (π * T)) ≤ 1 * (c ^ 2 * t ^ 3 * (π * T)) :=
        mul_le_mul_of_nonneg_right (by linarith) hq2
      linarith
    have h3 : T ≤ c ^ 2 * t ^ 3 * T := by
      have h5 : T * 1 ≤ T * (c * t ^ 3) := mul_le_mul_of_nonneg_left h1 hT0.le
      have h6 : 0 ≤ c * t ^ 3 * T := by positivity
      have h7 : 1 * (c * t ^ 3 * T) ≤ c * (c * t ^ 3 * T) := mul_le_mul_of_nonneg_right hc1 h6
      nlinarith
    rw [hKt, abs_le]
    constructor <;> linarith

/-- **Theorem 6, a wide wake is not enough.** For every radius and every nozzle there is a regular
cell, symmetric about the axis, whose closure reaches the radius and still has a larger
wake-energy term than the steady jet at every nonzero thrust and positive growth speed, with zero
or with free side forces and torque. It fills the axis too thinly. The density of the fluid is
positive. -/
theorem not_sufficient {ρ R d : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hd : 0 < d) :
    ∃ C : Cell, C.Regular ∧ C.Axisymmetric ∧ (∀ x ∈ C.lift, rsq x ≤ R ^ 2) ∧
      (∀ r, 0 ≤ r → r < R → ∃ x ∈ C.lift, r ^ 2 < rsq x) ∧
      ∀ V T : ℝ, 0 < V → T ≠ 0 →
        T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) < C.floor ρ V ![T, 0, 0, 0] ∧
        T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) < T ^ 2 / (2 * V * C.density ρ 0 0) := by
  obtain ⟨C₀, hC₀, hcomp⟩ := spheroid_comparison
  have hπ := Real.pi_pos
  set a := ρ * π * (d / 2) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set M := spheroidMass ρ R 1 with hM
  set l := 8 * R + 2 * C₀ * R + 2 * |M| / a + 1 with hl
  have h0 : 0 ≤ 2 * |M| / a := by positivity
  have h0' : 0 ≤ 2 * C₀ * R := by positivity
  have hl0 : 0 < l := by rw [hl]; positivity
  have h8 : 8 * R ≤ l := by rw [hl]; linarith
  have hdens : spheroidDensity ρ l R 1 < a := by
    have h1 := (hcomp ρ l R 1 hρ hR h8 one_pos le_rfl).2
    have ht0 : 0 < R / l := div_pos hR hl0
    have ht1 : R / l ≤ 1 := by rw [div_le_one hl0]; linarith
    have ht3 : (R / l) ^ 3 ≤ R / l := by
      calc (R / l) ^ 3 = (R / l) ^ 2 * (R / l) := by ring
        _ ≤ 1 * (R / l) := mul_le_mul_of_nonneg_right (pow_le_one₀ ht0.le ht1) ht0.le
        _ = _ := one_mul _
    have h2 : C₀ * (R / l) ^ 3 ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left ht3 hC₀).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hl0]
      linarith
    have h3 : 0 < spheroidDensity ρ l R 1 := spheroidDensity_pos hρ hl0 hR one_pos
    have h4 : 1 / 2 * (l * spheroidDensity ρ l R 1) ≤ |M| := by
      refine le_trans ?_ (h1.trans (le_abs_self _))
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : 2 * |M| < l * a := by
      have h6 : 2 * |M| / a < l := by rw [hl]; linarith
      exact (div_lt_iff₀ ha0).1 h6
    exact lt_of_mul_lt_mul_left (by linarith : l * spheroidDensity ρ l R 1 < l * a) hl0.le
  rw [spheroidDensity_eq hl0 hR one_pos] at hdens
  set C := spheroidCell l R 1 hl0 hR one_pos with hC
  obtain ⟨hm, he⟩ := C.axial_pos hρ
  have hle := (density_order C hρ hR C.within).1
  refine ⟨C, ballRow_regular hl0 hR (by linarith), fun x y h1 h2 => ?_, C.within,
    fun r hr0 hr => ?_, fun V T hV hT => ?_⟩
  · have hmem (j : ℤ) : shift (-(((j : ℝ) + 1 / 2) * l)) x ∈ spheroidSet R 1 ↔
        shift (-(((j : ℝ) + 1 / 2) * l)) y ∈ spheroidSet R 1 := by
      simp only [spheroidSet, Set.mem_ofPred_eq, shift_zero_coord, rsq_shift, h1, h2]
    change x ∈ spheroidLift l R 1 ↔ y ∈ spheroidLift l R 1
    simp only [spheroidLift, Set.mem_iUnion, Set.mem_ofPred_eq, hmem]
  · refine ⟨shift ((((0 : ℤ) : ℝ) + 1 / 2) * l) (((r + R) / 2) • unitVec 1),
      Set.mem_iUnion.2 ⟨0, ?_⟩, ?_⟩
    · rw [Set.mem_ofPred_eq, shift_neg_shift]
      simp only [spheroidSet, Set.mem_ofPred_eq, rsq]
      simp [unitVec]
      nlinarith
    · rw [rsq_shift]
      simp [rsq, unitVec]
      nlinarith
  · have hcmp {b : ℝ} (hb : 0 < b) (hba : b < a) :
        T ^ 2 / (2 * V * a) < T ^ 2 / (2 * V * b) :=
      div_lt_div_of_pos_left (by positivity) (by positivity)
        (mul_lt_mul_of_pos_left hba (by positivity))
    exact ⟨by rw [axial_floor _ hρ hV]; exact hcmp he (hle.trans_lt hdens), hcmp hm hdens⟩

end Wake
end

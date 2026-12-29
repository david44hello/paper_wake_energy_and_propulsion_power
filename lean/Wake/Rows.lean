-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Slices
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Wake

open Vortex

/-! ### The distance to the centers of a row -/

variable {l R : ℝ}

/-- The squared distance of a point to the nearest of the centers `(j + 1/2) l` on the axis. -/
def rowDist (l : ℝ) (x : X) : ℝ := ‖((x 0 - l / 2 : ℝ) : AddCircle l)‖ ^ 2 + rsq x

theorem rowDist_continuous (l : ℝ) : Continuous (rowDist l) := by
  have h : Continuous fun x : X => ((x 0 - l / 2 : ℝ) : AddCircle l) :=
    (AddCircle.continuous_mk' l).comp ((coord_continuous 0).sub continuous_const)
  exact (h.norm.pow 2).add rsq_continuous

theorem rowDist_le (j : ℤ) (x : X) :
    rowDist l x ≤ (x 0 - ((j : ℝ) + 1 / 2) * l) ^ 2 + rsq x := by
  have h1 : ((x 0 - l / 2 : ℝ) : AddCircle l) =
      ((x 0 - ((j : ℝ) + 1 / 2) * l : ℝ) : AddCircle l) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨j, by rw [zsmul_eq_mul]; ring⟩
  have h2 : ‖((x 0 - l / 2 : ℝ) : AddCircle l)‖ ≤ |x 0 - ((j : ℝ) + 1 / 2) * l| := by
    rw [h1]; exact QuotientAddGroup.norm_mk_le_norm
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [sq_abs] at h3
  unfold rowDist; linarith

theorem rowDist_eq (l : ℝ) (x : X) :
    ∃ j : ℤ, rowDist l x = (x 0 - ((j : ℝ) + 1 / 2) * l) ^ 2 + rsq x := by
  refine ⟨round (l⁻¹ * (x 0 - l / 2)), ?_⟩
  rw [rowDist, AddCircle.norm_eq, sq_abs]
  ring

theorem mem_ballRow (x : X) : x ∈ spheroidLift l R 1 ↔ rowDist l x < R ^ 2 := by
  have h : x ∈ spheroidLift l R 1 ↔
      ∃ j : ℤ, (x 0 - ((j : ℝ) + 1 / 2) * l) ^ 2 + rsq x < R ^ 2 := by
    simp only [spheroidLift, spheroidSet, Set.mem_iUnion, Set.mem_ofPred_eq, shift_zero_coord,
      rsq_shift, div_one, sub_eq_add_neg]
  rw [h]
  constructor
  · rintro ⟨j, hj⟩; exact (rowDist_le j x).trans_lt hj
  · intro hx
    obtain ⟨j, hj⟩ := rowDist_eq l x
    exact ⟨j, by rwa [← hj]⟩

theorem ballRow_closure {x : X} (hx : x ∈ closure (spheroidLift l R 1)) :
    rowDist l x ≤ R ^ 2 := by
  have hc : IsClosed {x : X | rowDist l x ≤ R ^ 2} :=
    isClosed_le (rowDist_continuous l) continuous_const
  exact closure_minimal (fun y hy => ((mem_ballRow y).1 hy).le) hc hx

/-! ### The exterior is connected -/

theorem outside_connected (hR : 0 < R) : IsConnected {x : X | R ^ 2 < rsq x} := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]; simp
  have h1 : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have h2 : {x : X | R ^ 2 < rsq x} =
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
        (!₂[p.1, p.2.1 * p.2.2 0, p.2.1 * p.2.2 1] : X)) ''
        (Set.univ ×ˢ Set.Ioi R ×ˢ Metric.sphere 0 1) := by
    ext x
    constructor
    · intro hx
      have hx' : R ^ 2 < rsq x := hx
      have h3 : R < √(rsq x) := Real.lt_sqrt_of_sq_lt hx'
      have h4 : √(rsq x) ≠ 0 := by linarith
      have h5 : √(rsq x) ^ 2 = rsq x := Real.sq_sqrt (by linarith [sq_nonneg R])
      refine ⟨(x 0, √(rsq x), !₂[(√(rsq x))⁻¹ * x 1, (√(rsq x))⁻¹ * x 2]),
        ⟨Set.mem_univ _, h3, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show ((√(rsq x))⁻¹ * x 1) ^ 2 + ((√(rsq x))⁻¹ * x 2) ^ 2 =
          (√(rsq x) ^ 2)⁻¹ * rsq x by unfold rsq; ring, h5, inv_mul_cancel₀, Real.sqrt_one]
        exact fun h => h4 (by rw [h, Real.sqrt_zero])
      · ext i
        fin_cases i
        · simp
        · simp [mul_inv_cancel_left₀ h4]
        · simp [mul_inv_cancel_left₀ h4]
    · rintro ⟨⟨s, r, u⟩, ⟨-, hr, hu⟩, rfl⟩
      have hr' : R < r := hr
      rw [mem_sphere_zero_iff_norm] at hu
      have h3 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h4 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h4
        simpa only [Real.norm_eq_abs, sq_abs] using h4
      have h5 : rsq (!₂[s, r * u 0, r * u 1] : X) = r ^ 2 := by
        have : rsq (!₂[s, r * u 0, r * u 1] : X) = r ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by
          simp [rsq]; ring
        rw [this, h3, mul_one]
      change R ^ 2 < rsq _
      rw [h5]
      exact pow_lt_pow_left₀ hr' hR.le two_ne_zero
  rw [h2]
  refine (isConnected_univ.prod (isConnected_Ioi.prod h1)).image _ (Continuous.continuousOn ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The distance to the centers and to the axis after a step across the axis. -/
theorem rowDist_out (x : X) {e t : ℝ} (he : e ^ 2 = 1) :
    rowDist l (x + (t * e) • unitVec 1) = rowDist l x + 2 * t * (e * x 1) + t ^ 2 ∧
      rsq (x + (t * e) • unitVec 1) = rsq x + 2 * t * (e * x 1) + t ^ 2 := by
  have h0 : (x + (t * e) • unitVec 1 : X) 0 = x 0 := by simp [unitVec]
  have h1 : (x + (t * e) • unitVec 1 : X) 1 = x 1 + t * e := by simp [unitVec]
  have h2 : (x + (t * e) • unitVec 1 : X) 2 = x 2 := by simp [unitVec]
  have h3 : rsq (x + (t * e) • unitVec 1) = rsq x + 2 * t * (e * x 1) + t ^ 2 := by
    unfold rsq; rw [h1, h2]; linear_combination t ^ 2 * he
  exact ⟨by unfold rowDist; rw [h0, h3]; ring, h3⟩

theorem ballRow_exterior (hR : 0 < R) : IsConnected (closure (spheroidLift l R 1))ᶜ := by
  have hout {x : X} (hx : R ^ 2 < rowDist l x) : x ∈ (closure (spheroidLift l R 1))ᶜ :=
    fun h => absurd (ballRow_closure h) (not_le.2 hx)
  have hE : {x : X | R ^ 2 < rsq x} ⊆ (closure (spheroidLift l R 1))ᶜ := fun x hx => hout (by
    have hx' : R ^ 2 < rsq x := hx
    have : 0 ≤ ‖((x 0 - l / 2 : ℝ) : AddCircle l)‖ ^ 2 := by positivity
    unfold rowDist; linarith)
  obtain ⟨z, hz⟩ := (outside_connected hR).1
  refine ⟨⟨z, hE hz⟩, isPreconnected_of_forall z fun y hy => ?_⟩
  have hyD : R ^ 2 ≤ rowDist l y :=
    not_lt.1 fun h => hy (subset_closure ((mem_ballRow y).2 h))
  obtain ⟨e, he, hey⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ 0 ≤ e * y 1 := by
    rcases le_total 0 (y 1) with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  set ray : Set X := (fun t : ℝ => y + (t * e) • unitVec 1) '' Set.Ici 0 with hray
  have hrc : IsPreconnected ray :=
    isPreconnected_Ici.image _ (Continuous.continuousOn (by fun_prop))
  have hy0 : y ∈ ray := ⟨0, Set.self_mem_Ici, by simp⟩
  have hrs : ray ⊆ (closure (spheroidLift l R 1))ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : 0 ≤ t := ht
    rcases ht'.eq_or_lt with h | h
    · rw [← h]; simpa using hy
    · refine hout ?_
      rw [(rowDist_out y he).1]
      have h1 : 0 ≤ 2 * t * (e * y 1) := by positivity
      have h2 : 0 < t ^ 2 := by positivity
      linarith
  have hmeet : (ray ∩ {x : X | R ^ 2 < rsq x}).Nonempty := by
    refine ⟨y + ((R + 1) * e) • unitVec 1, ⟨R + 1, by rw [Set.mem_Ici]; linarith, rfl⟩, ?_⟩
    change R ^ 2 < rsq _
    rw [(rowDist_out (l := l) y he).2]
    have h1 : 0 ≤ 2 * (R + 1) * (e * y 1) := by positivity
    have h2 : 0 ≤ rsq y := by unfold rsq; positivity
    nlinarith
  exact ⟨ray ∪ {x : X | R ^ 2 < rsq x}, Set.union_subset hrs hE, Or.inr hz, Or.inl hy0,
    hrc.union' hmeet (outside_connected hR).2⟩

/-! ### The boundary is Lipschitz -/

/-- A sphere as a graph over its tangent plane, extended to the whole plane. -/
def capGraph (R : ℝ) (v : X) : ℝ := R - √(R ^ 2 - (min ‖v‖ (R / 2)) ^ 2)

theorem capGraph_lipschitz (hR : 0 < R) : LipschitzWith 1 (capGraph R) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  set a := min ‖v‖ (R / 2) with ha
  set b := min ‖w‖ (R / 2) with hb
  have ha0 : 0 ≤ a := le_min (norm_nonneg _) (by positivity)
  have hb0 : 0 ≤ b := le_min (norm_nonneg _) (by positivity)
  have ha1 : a ≤ R / 2 := min_le_right _ _
  have hb1 : b ≤ R / 2 := min_le_right _ _
  have hA2 : √(R ^ 2 - a ^ 2) ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hB2 : √(R ^ 2 - b ^ 2) ^ 2 = R ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hA : R / 2 ≤ √(R ^ 2 - a ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hB : R / 2 ≤ √(R ^ 2 - b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h1 : |a - b| ≤ ‖v - w‖ := by
    have h2 := abs_min_sub_min_le_max ‖v‖ (R / 2) ‖w‖ (R / 2)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h2
    exact h2.trans (abs_norm_sub_norm_le v w)
  refine le_trans ?_ h1
  change |R - √(R ^ 2 - a ^ 2) - (R - √(R ^ 2 - b ^ 2))| ≤ |a - b|
  set A := √(R ^ 2 - a ^ 2)
  set B := √(R ^ 2 - b ^ 2)
  have h3 : (R - A - (R - B)) * (A + B) = (a - b) * (a + b) := by linear_combination hB2 - hA2
  have h4 : |R - A - (R - B)| * (A + B) = |a - b| * (a + b) := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ A + B), ← abs_mul, h3, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a + b)]
  have h5 : |R - A - (R - B)| * (A + B) ≤ |a - b| * (A + B) := by
    rw [h4]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  exact le_of_mul_le_mul_right h5 (by linarith)

theorem perp_sq {n : X} (hn : ‖n‖ = 1) (z : X) : ‖perp n z‖ ^ 2 = ‖z‖ ^ 2 - ⟪n, z⟫_ℝ ^ 2 := by
  rw [perp, norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs,
    sq_abs, real_inner_comm]
  ring

theorem center_dist (c : ℝ) (y : X) : ‖y - c • unitVec 0‖ ^ 2 = (y 0 - c) ^ 2 + rsq y := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [rsq, unitVec]
  ring

theorem ballRow_boundary (hR : 0 < R) (hl : 4 * R ≤ l) :
    LipschitzBoundary (spheroidLift l R 1) := by
  intro p hp
  have hopen : IsOpen (spheroidLift l R 1) :=
    isOpen_iUnion fun j => (spheroid_open R 1).preimage (shift_continuous _)
  rw [hopen.frontier_eq] at hp
  have hpD : rowDist l p = R ^ 2 :=
    le_antisymm (ballRow_closure hp.1) (not_lt.1 fun h => hp.2 ((mem_ballRow p).2 h))
  obtain ⟨j, hj⟩ := rowDist_eq l p
  set c : X := (((j : ℝ) + 1 / 2) * l) • unitVec 0 with hc
  have hpc : ‖c - p‖ = R := by
    have h1 : ‖p - c‖ ^ 2 = R ^ 2 := by rw [hc, center_dist, ← hj, hpD]
    rw [norm_sub_rev]
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 h1
  set n : X := R⁻¹ • (c - p) with hn
  have hn1 : ‖n‖ = 1 := by
    rw [hn, norm_smul, hpc, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_cancel₀ hR.ne']
  have hcp : c = p + R • n := by
    rw [hn, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel
  refine ⟨n, R / 2, R / 2, 1, capGraph R, hn1, by positivity, by positivity,
    capGraph_lipschitz hR, fun y hy1 hy2 => ?_⟩
  set s := ⟪n, y - p⟫_ℝ with hs
  set v := ‖perp n (y - p)‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg _
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hy2
  have hdist : ‖y - c‖ ^ 2 = v ^ 2 + (R - s) ^ 2 := by
    have h1 : y - c = (y - p) - R • n := by rw [hcp]; abel
    rw [hv, perp_sq hn1, h1, norm_sub_sq_real, real_inner_smul_right, norm_smul, hn1, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm]
    ring
  have hmem : y ∈ spheroidLift l R 1 ↔ ‖y - c‖ ^ 2 < R ^ 2 := by
    rw [mem_ballRow, hc, center_dist]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := rowDist_eq l y
      by_cases hij : i = j
      · rw [← hij, ← hi]; exact h
      · exfalso
        have hr0 : 0 ≤ rsq y := by unfold rsq; positivity
        have h1 : (y 0 - ((i : ℝ) + 1 / 2) * l) ^ 2 < R ^ 2 := by linarith
        have h2 : (y 0 - ((j : ℝ) + 1 / 2) * l) ^ 2 < (2 * R) ^ 2 := by
          have h3 := hdist
          rw [hc, center_dist] at h3
          nlinarith
        have h4 := abs_lt.1 (abs_lt_of_sq_lt_sq h1 hR.le)
        have h5 := abs_lt.1 (abs_lt_of_sq_lt_sq h2 (by positivity))
        have hl0 : 0 < l := by linarith
        rcases lt_or_gt_of_ne hij with h6 | h6
        · have h7 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h6
          nlinarith
        · have h7 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h6
          nlinarith
    · exact fun h => (rowDist_le j y).trans_lt h
  rw [hmem, hdist, capGraph, ← hv, min_eq_left hy1.le]
  constructor
  · intro h
    have h1 : R - s < √(R ^ 2 - v ^ 2) := (Real.lt_sqrt (by linarith)).2 (by linarith)
    linarith
  · intro h
    have h1 := (Real.lt_sqrt (by linarith : 0 ≤ R - s)).1 (by linarith : R - s < √(R ^ 2 - v ^ 2))
    linarith

/-- A row of balls whose centers are at least four radii apart is a regular cell. -/
theorem ballRow_regular (hl : 0 < l) (hR : 0 < R) (h : 4 * R ≤ l) :
    (spheroidCell l R 1 hl hR one_pos).Regular where
  boundary := ballRow_boundary hR h
  exterior := (ballRow_exterior hR).image _ (Continuous.continuousOn
    (((AddCircle.continuous_mk' l).comp (coord_continuous 0)).prodMk
      ((coord_continuous 1).prodMk (coord_continuous 2))))

end Wake
end

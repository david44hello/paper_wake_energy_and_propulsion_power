-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.TheoremsOneToThree

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Wake

open Vortex

/-! ### Loewner order and the wake-energy term -/

/-- A smaller virtual mass costs more energy at the same impulse. -/
theorem form_antitone {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : ∀ q, q ⬝ᵥ (A *ᵥ q) ≤ q ⬝ᵥ (B *ᵥ q)) (p : Fin 4 → ℝ) : form B p ≤ form A p := by
  have hAu : IsUnit A.det := A.isUnit_iff_isUnit_det.1 hA.isUnit
  have hBu : IsUnit B.det := B.isUnit_iff_isUnit_det.1 hB.isUnit
  set x := A⁻¹ *ᵥ p with hx
  set y := B⁻¹ *ᵥ p with hy
  have hAx : A *ᵥ x = p := by rw [hx, mulVec_mulVec, A.mul_nonsing_inv hAu, one_mulVec]
  have hBy : B *ᵥ y = p := by rw [hy, mulVec_mulVec, B.mul_nonsing_inv hBu, one_mulVec]
  have hpos := hA.posSemidef.dotProduct_mulVec_nonneg (x - y)
  rw [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct] at hpos
  have hs : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have : Aᵀ = A := by simpa using hA.1.eq
    rw [this]
  rw [hs, hAx] at hpos
  have h1 := h y
  rw [hBy] at h1
  change p ⬝ᵥ y ≤ p ⬝ᵥ x
  rw [dotProduct_comm p y, dotProduct_comm p x]
  linarith

theorem cylinderDensity_quadratic (ρ R : ℝ) (q : Fin 4 → ℝ) :
    q ⬝ᵥ (cylinderDensity ρ R *ᵥ q) =
      ρ * ((π * R ^ 2) * (q 0 ^ 2 + 2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2)) := by
  simp only [cylinderDensity, mulVec_diagonal, dotProduct, Fin.sum_univ_four]
  simp; ring

theorem cylinderDensity_posDef {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    (cylinderDensity ρ R).PosDef := by
  refine PosDef.diagonal fun i => ?_
  fin_cases i <;> simp <;> positivity

theorem cylinder_form {ρ R V : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hV : 0 < V) (F : Fin 4 → ℝ) :
    (2 * V)⁻¹ * form (cylinderDensity ρ R) F = cylinderFloor ρ R V F := by
  have hπ := Real.pi_pos
  have hinv : (cylinderDensity ρ R)⁻¹ = diagonal ![(ρ * (π * R ^ 2))⁻¹, (2 * ρ * (π * R ^ 2))⁻¹,
      (2 * ρ * (π * R ^ 2))⁻¹, (ρ * (π * R ^ 2) * R ^ 2 / 2)⁻¹] := by
    apply Matrix.inv_eq_left_inv
    rw [cylinderDensity, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    fin_cases i <;> simp <;> field_simp; exact ⟨hρ.ne', hR.ne'⟩
  unfold form cylinderFloor
  rw [hinv]
  simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_four]
  simp
  field_simp
  ring

theorem posSemidef_of_quadratic {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsHermitian)
    (h : ∀ q, 0 ≤ q ⬝ᵥ (A *ᵥ q)) : A.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hA fun q => by rw [star_trivial]; exact h q

theorem cylinder_hermitian (ρ R : ℝ) : (cylinderDensity ρ R).IsHermitian :=
  isHermitian_diagonal _

/-! ### Theorem 5 -/

theorem density_le_cylinder (C : Cell) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hin : ∀ x ∈ C.lift, rsq x ≤ R ^ 2) (q : Fin 4 → ℝ) :
    q ⬝ᵥ (C.density ρ *ᵥ q) ≤ q ⬝ᵥ (cylinderDensity ρ R *ᵥ q) := by
  obtain ⟨v, hv, he, hn⟩ := cylField_facts C.length_pos hR q
  have hlt : ∀ x ∈ C.lift, rsq x < R ^ 2 := by
    intro x hx
    refine lt_of_le_of_ne (hin x hx) fun heq => ?_
    obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 C.isOpen x hx
    -- move outwards inside the open set
    set t : ℝ := min 1 (e / (2 * (R + 1))) with ht
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    set y : X := x + t • !₂[0, x 1, x 2] with hy
    have hyn : ‖y - x‖ < e := by
      rw [hy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      have h1 : ‖(!₂[0, x 1, x 2] : X)‖ = R := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        have : ‖(!₂[0, x 1, x 2] : X) 0‖ ^ 2 + ‖(!₂[0, x 1, x 2] : X) 1‖ ^ 2 +
            ‖(!₂[0, x 1, x 2] : X) 2‖ ^ 2 = R ^ 2 := by
          simp only [Real.norm_eq_abs, sq_abs]
          simpa [rsq] using heq
        rw [this, Real.sqrt_sq hR.le]
      rw [h1]
      calc t * R ≤ e / (2 * (R + 1)) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
        _ < e := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    have h2 := hin y (hb (mem_ball_iff_norm.2 hyn))
    have h3 : rsq y = (1 + t) ^ 2 * R ^ 2 := by
      rw [← heq]; simp [hy, rsq]; ring
    rw [h3] at h2
    nlinarith [sq_nonneg t, mul_pos ht0 (pow_pos hR 2)]
  have h := C.kelvin (C.synth_isField q) hv (by
    filter_upwards [he] with x hx hm
    rw [hx, cylField_inside (hlt x hm)])
  rw [C.density_quadratic ρ q (C.synth_isField q), cylinderDensity_quadratic]
  have hl := C.length_pos
  calc ρ / C.length * ‖synth C.field q‖ ^ 2 ≤ ρ / C.length * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [hn]; field_simp

/-- **Theorem 5, first part.** The density of a cell inside the cylinder of radius `R` is at most
the density of the cylinder, in the order of symmetric matrices. The density of the fluid is
positive. -/
theorem cylinder_bound (C : Cell) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hin : ∀ x ∈ C.lift, rsq x ≤ R ^ 2) : (cylinderDensity ρ R - C.density ρ).PosSemidef := by
  refine posSemidef_of_quadratic ((cylinder_hermitian ρ R).sub (C.density_posDef hρ).1) fun q => ?_
  rw [sub_mulVec, dotProduct_sub]
  linarith [density_le_cylinder C hρ hR hin q]

theorem growth_pos (H : Hull) (M : Motion) : 0 < growth H M := div_pos H.length_pos M.period_pos

/-- **Theorem 5, inviscid bound.** Under the hypotheses of Theorem 3, for a cell inside the
cylinder of radius `R`, the mean power is at least the thrust power plus explicit terms for
thrust, side forces and torque. Cited input: `ExteriorTheory`. -/
theorem cylinder_inviscid (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    (hμ : M.viscosity = 0) {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (hc : ∀ N, 2 ≤ N → Confined H M N) {power : ℝ} {F : Fin 4 → ℝ}
    (hpower : Tendsto (M.mean M.power) atTop (𝓝 power))
    (hF : Tendsto M.meanLoad atTop (𝓝 F)) {R : ℝ} (hR : 0 < R)
    (hin : ∀ x ∈ H.lift, rsq x ≤ R ^ 2) :
    F 0 * M.speed + cylinderFloor M.density R (growth H M) F ≤ power := by
  have h1 := inviscid_limit H hH hE M hμ hP hc hpower hF
  have h2 := form_antitone (H.toCell.density_posDef M.density_pos)
    (cylinderDensity_posDef M.density_pos hR)
    (density_le_cylinder H.toCell M.density_pos hR hin) F
  have hV := growth_pos H M
  rw [← cylinder_form M.density_pos hR hV]
  have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * growth H M))
  linarith

theorem mass_le_cylinder (H : Hull) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ} (hN : 2 ≤ N)
    (hin : ∀ x ∈ H.base N, rsq x ≤ R ^ 2) (a : ℝ) (q : Fin 4 → ℝ) :
    q ⬝ᵥ ((((N : ℝ) * H.length)⁻¹ • H.mass ρ N a) *ᵥ q) ≤
      (1 + (H.capLength + 3 * R) / H.length / N) * (q ⬝ᵥ (cylinderDensity ρ R *ᵥ q)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl := H.length_pos
  have hcap := H.capLength_nonneg
  set L : ℝ := N * H.length + H.capLength with hL
  have hL0 : 0 ≤ L := by positivity
  obtain ⟨v, hv, he, hn, _⟩ := capsule_facts hR hL0 q
  -- the boundary of the cylinder is a null set
  have hnull : ∀ᵐ x ∂(volume : Measure X), x ∈ H.base N → rsq x < R ^ 2 := by
    have hopen : IsOpen (H.base N) := isOpen_interior
    refine Eventually.of_forall fun x hx => lt_of_le_of_ne (hin x hx) fun heq => ?_
    obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 hopen x hx
    set t : ℝ := min 1 (e / (2 * (R + 1))) with ht
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    set y : X := x + t • !₂[0, x 1, x 2] with hy
    have hyn : ‖y - x‖ < e := by
      rw [hy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      have h1 : ‖(!₂[0, x 1, x 2] : X)‖ = R := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        have : ‖(!₂[0, x 1, x 2] : X) 0‖ ^ 2 + ‖(!₂[0, x 1, x 2] : X) 1‖ ^ 2 +
            ‖(!₂[0, x 1, x 2] : X) 2‖ ^ 2 = R ^ 2 := by
          simp only [Real.norm_eq_abs, sq_abs]
          simpa [rsq] using heq
        rw [this, Real.sqrt_sq hR.le]
      rw [h1]
      calc t * R ≤ e / (2 * (R + 1)) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
        _ < e := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    have h2 := hin y (hb (mem_ball_iff_norm.2 hyn))
    have h3 : rsq y = (1 + t) ^ 2 * R ^ 2 := by
      rw [← heq]; simp [hy, rsq]; ring
    rw [h3] at h2
    nlinarith [sq_nonneg t, mul_pos ht0 (pow_pos hR 2)]
  have hset : (H.region' N (by omega) 0).set = H.base N := by
    change shift 0 '' H.base N = H.base N
    ext x; simp
  have hk := kelvin (D := H.region' N (by omega) 0) (q := q) hv (by
    change ∀ᵐ x ∂(volume : Measure X), x ∈ (H.region' N (by omega) 0).set → v x = motion q x
    rw [hset]
    filter_upwards [he, hnull] with x h1 h2 hx
    obtain ⟨p1, p2, _⟩ := H.base_within hx
    rw [h1 ⟨p1, p2⟩, cylField_inside (h2 hx)])
  rw [mass_eq_base H ρ (by omega), smul_mulVec, dotProduct_smul, virtualMass_quadratic,
    smul_eq_mul, cylinderDensity_quadratic]
  set s : ℝ := q 0 ^ 2 + 2 * (q 1 ^ 2 + q 2 ^ 2) + q 3 ^ 2 * R ^ 2 / 2 with hs
  have hπ := Real.pi_pos
  have hvb : ‖v‖ ^ 2 ≤ (L + 3 * R) * ((π * R ^ 2) * s) := by
    rw [hn]
    have h9 : 0 ≤ q 3 ^ 2 * R ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h0 : q 0 ^ 2 ≤ s := by
      rw [hs]; linarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    have h1 : 3 * π * R ^ 3 * q 0 ^ 2 ≤ 3 * π * R ^ 3 * s :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    nlinarith
  calc ((N : ℝ) * H.length)⁻¹ * (ρ * ‖motionField (H.region' N (by omega) 0) q‖ ^ 2)
      ≤ ((N : ℝ) * H.length)⁻¹ * (ρ * ((L + 3 * R) * ((π * R ^ 2) * s))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk.trans hvb) hρ.le) ?_
        positivity
    _ = _ := by rw [hL]; field_simp; ring

/-- **Theorem 5, bound after finitely many periods.** Let all hulls with at least two cells, with
their caps, lie in the cylinder of radius `R`, and let the density of the fluid be positive. There
is a constant `C`, independent of the number of cells, for which the virtual mass, divided by the
length of the `N` cells without the cap, is at most `1 + C / N` times the density of the cylinder.
So the bound of Theorem 2 holds with `(1 + C / N)⁻¹` times the terms of the cylinder at the
captured force. For each positive growth speed the terms differ from those of the periodic
cylinder by at most a multiple of `‖F‖² / N`. -/
theorem cylinder_finite (H : Hull) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hin : ∀ N : ℕ, 2 ≤ N → ∀ x ∈ H.base N, rsq x ≤ R ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ N : ℕ, 2 ≤ N → ∀ a : ℝ,
        ((1 + C / N) • cylinderDensity ρ R -
          ((N : ℝ) * H.length)⁻¹ • H.mass ρ N a).PosSemidef) ∧
      (∀ M : Motion, M.density = ρ → ∀ N : ℕ, 2 ≤ N →
        M.speed * M.meanLoad N 0 +
            (1 + C / N)⁻¹ * cylinderFloor ρ R (growth H M) (capturedForce H M N) +
            M.mean M.rate N - (M.startEnergy + M.bodyEnergy) / (N * M.period) ≤
          M.mean M.power N) ∧
      ∀ V : ℝ, 0 < V → ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ F : Fin 4 → ℝ,
        |(1 + C / N)⁻¹ * cylinderFloor ρ R V F - cylinderFloor ρ R V F| ≤
          K * ‖F‖ ^ 2 / N := by
  have hl := H.length_pos
  have hcap := H.capLength_nonneg
  have hπ := Real.pi_pos
  set C := (H.capLength + 3 * R) / H.length with hC
  have hC0 : 0 ≤ C := by positivity
  have hfac (N : ℕ) : 0 < 1 + C / N := by positivity
  refine ⟨C, hC0, fun N hN a => ?_, fun M hM N hN => ?_, fun V hV => ?_⟩
  · have hmh : (((N : ℝ) * H.length)⁻¹ • H.mass ρ N a).IsHermitian := by
      rw [mass_eq_base H ρ (by omega), virtualMass_eq]
      ext i j; simp [tensor, gram_apply, real_inner_comm]
    have hch : ((1 + C / N) • cylinderDensity ρ R).IsHermitian := by
      ext i j
      have := (cylinder_hermitian ρ R).apply i j
      simp only [star_trivial] at this
      simp [this]
    refine posSemidef_of_quadratic (hch.sub hmh) fun q => ?_
    rw [sub_mulVec, dotProduct_sub, smul_mulVec (1 + C / N), dotProduct_smul, smul_eq_mul]
    linarith [mass_le_cylinder H hρ hR hN (hin N hN) a q]
  · subst hM
    have h1 := finite_time H M N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hmpd : (massPerLength H M N).PosDef := by
      rw [massPerLength, mass_eq_base H _ (by omega)]
      exact (virtualMass_posDef _ M.density_pos).smul (inv_pos.2 (mul_pos hN0 hl))
    have hcpd := (cylinderDensity_posDef M.density_pos hR).smul (hfac N)
    have h2 := form_antitone hmpd hcpd (fun q => by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mass_le_cylinder H M.density_pos hR hN (hin N hN) _ q) (capturedForce H M N)
    have h3 := form_smul_smul (cylinderDensity_posDef M.density_pos hR) (hfac N).ne'
      (d := 1) (capturedForce H M N)
    rw [one_smul, one_pow, one_div] at h3
    rw [h3] at h2
    have hV := growth_pos H M
    rw [← cylinder_form M.density_pos hR hV]
    have h4 := mul_le_mul_of_nonneg_left h2
      (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * growth H M))
    have h5 : (1 + C / N)⁻¹ * ((2 * growth H M)⁻¹ *
        form (cylinderDensity M.density R) (capturedForce H M N)) = (2 * growth H M)⁻¹ *
        ((1 + C / N)⁻¹ * form (cylinderDensity M.density R) (capturedForce H M N)) := by ring
    rw [h5]
    linarith
  · set K₀ : ℝ := 1 / (2 * ρ * (π * R ^ 2) * V) + 2 / (4 * ρ * (π * R ^ 2) * V) +
      1 / (ρ * (π * R ^ 2) * R ^ 2 * V) with hK₀
    refine ⟨C * K₀, fun N hN F => ?_⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hFi (i : Fin 4) : F i ^ 2 ≤ ‖F‖ ^ 2 := by
      have := norm_le_pi_norm F i
      rw [Real.norm_eq_abs] at this
      calc F i ^ 2 = |F i| ^ 2 := (sq_abs _).symm
        _ ≤ ‖F‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    have hfl0 : 0 ≤ cylinderFloor ρ R V F := by unfold cylinderFloor; positivity
    have hfl : cylinderFloor ρ R V F ≤ K₀ * ‖F‖ ^ 2 := by
      have a1 : F 0 ^ 2 / (2 * ρ * (π * R ^ 2) * V) ≤ ‖F‖ ^ 2 / (2 * ρ * (π * R ^ 2) * V) :=
        div_le_div_of_nonneg_right (hFi 0) (by positivity)
      have a2 : (F 1 ^ 2 + F 2 ^ 2) / (4 * ρ * (π * R ^ 2) * V) ≤
          (2 * ‖F‖ ^ 2) / (4 * ρ * (π * R ^ 2) * V) :=
        div_le_div_of_nonneg_right (by linarith [hFi 1, hFi 2]) (by positivity)
      have a3 : F 3 ^ 2 / (ρ * (π * R ^ 2) * R ^ 2 * V) ≤
          ‖F‖ ^ 2 / (ρ * (π * R ^ 2) * R ^ 2 * V) :=
        div_le_div_of_nonneg_right (hFi 3) (by positivity)
      calc cylinderFloor ρ R V F ≤ _ := add_le_add (add_le_add a1 a2) a3
        _ = K₀ * ‖F‖ ^ 2 := by rw [hK₀]; ring
    have hdiff : (1 + C / N)⁻¹ * cylinderFloor ρ R V F - cylinderFloor ρ R V F =
        -((C / N) / (1 + C / N) * cylinderFloor ρ R V F) := by
      field_simp [(hfac N).ne']; ring
    have hratio : (C / N) / (1 + C / N) ≤ C / N :=
      div_le_self (by positivity) (by linarith [div_nonneg hC0 hN0.le])
    rw [hdiff, abs_neg, abs_of_nonneg (by have := hfac N; positivity)]
    calc (C / N) / (1 + C / N) * cylinderFloor ρ R V F ≤ C / N * (K₀ * ‖F‖ ^ 2) :=
          mul_le_mul hratio hfl hfl0 (by positivity)
      _ = _ := by ring

end Wake
end

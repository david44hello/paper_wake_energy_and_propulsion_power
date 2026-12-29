-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Growth

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### The place of the body -/

/-- During the cycle that ends after `N` periods the body stays in a fixed cylinder around its
last position. -/
theorem body_tube (M : Motion) : ∃ R : ℝ, 0 ≤ R ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ r ∈ Set.Icc (((N : ℝ) - 1) * M.period) (N * M.period), ∀ x ∈ M.body r,
      M.travel N - R ≤ x 0 ∧ x 0 ≤ M.travel N + R ∧ rsq x ≤ R ^ 2 := by
  obtain ⟨R, hR⟩ := M.body_bounded
  have hτ := M.period_pos
  have hU := M.speed_nonneg
  refine ⟨M.speed * M.period + |R|, by positivity, fun N hN r hr => ?_⟩
  have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
  have ht : r - ((N - 1 : ℕ) : ℝ) * M.period ∈ Set.Icc 0 M.period := by
    rw [hN1]; constructor
    · linarith [hr.1]
    · linarith [hr.2]
  have hb := body_shift M ht.1 (N - 1)
  rw [sub_add_cancel] at hb
  have hUτ : 0 ≤ M.speed * M.period := by positivity
  rw [hb]
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hR _ ht hx
  rw [mem_closedBall_zero_iff] at h1
  have h1' := h1.trans (le_abs_self R)
  have h2 : |x 0| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0
  obtain ⟨h3, h4⟩ := abs_le.1 (h2.trans h1')
  rw [shift_zero_coord, rsq_shift, hN1, Motion.travel]
  refine ⟨by linarith, by linarith, ?_⟩
  have h5 : rsq x ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    unfold rsq; linarith [sq_nonneg (x 0)]
  exact h5.trans (pow_le_pow_left₀ (norm_nonneg _) (h1'.trans (by linarith)) 2)

/-! ### A lower bound of the dissipation at one time -/

/-- The constant in the lower bound of the dissipation, for a tube of radius `r` and a body in a
cylinder of radius `ℓ`. -/
def tubeConst (r ℓ : ℝ) : ℝ := 2 * (π * (r + 3) ^ 2 * ((r + 3) ^ 2 / 4)) +
  3 * ((2 * ℓ + 6) * (π * (ℓ + 2) ^ 2) * (ℓ + 2) ^ 2)

theorem tubeConst_pos {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 < ℓ) : 0 < tubeConst r ℓ := by
  have := Real.pi_pos
  unfold tubeConst; positivity

/-- At a time when the vorticity lies in a tube of length at most `L N` around the axis, the
dissipation is at least a multiple of `P² / N`. -/
theorem rate_lower (M : Motion) (hμ : 0 < M.viscosity) {lift : ℝ → Flow} {bound : ℝ}
    (hs : Lifting M lift bound) {r L s ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 < ℓ) {N : ℕ} {t α β : ℝ}
    (ht : 0 ≤ t)
    (hαβ : α ≤ β) (hL : β - α + 8 ≤ L * N) {S : Set X}
    (hS : ∀ x ∈ S, α ≤ x 0 ∧ x 0 ≤ β ∧ rsq x ≤ r ^ 2)
    (hB : ∀ x ∈ M.body t, α ≤ x 0 ∧ x 0 ≤ β ∧ rsq x ≤ r ^ 2)
    (hBs : ∀ x ∈ M.body t, s - ℓ < x 0 ∧ x 0 < s + ℓ ∧ rsq x < ℓ ^ 2)
    (hu : M.velocity t ∈ admissible S)
    (hG : HasGradient (lift t) (M.gradient t))
    (hst : (∑ i, ∑ j, ∫ x in M.body t, (Strain.symPart (M.gradient t) i j x) ^ 2) ≤ bound)
    {P : Fin 4 → ℝ} (hP : HasImpulse M.density (M.velocity t) P) :
    P 0 ^ 2 ≤ M.density ^ 2 * tubeConst r ℓ * (L * N) *
      (M.rate t / M.viscosity + 2 * bound) := by
  have hR : 0 < r + 1 := by linarith
  have hab : α - 1 < β + 1 := by linarith
  have hsub {Q : Set X} (hQ : ∀ x ∈ Q, α ≤ x 0 ∧ x 0 ≤ β ∧ rsq x ≤ r ^ 2) :
      Q ⊆ (cylinderRegion (α - 1) (β + 1) (r + 1) hab hR).set := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hQ x hx
    exact ⟨by linarith, by linarith, by nlinarith⟩
  have h := impulse_strain hab hR hℓ hP (admissible_mono (hsub hS) hu) hG (hsub hB)
    (fun x hx => hBs x hx) (hs.agrees t ht)
  have h2 := full_strain M hμ hst
  have h3 : 2 * (M.rate t / (2 * M.viscosity) + bound) = M.rate t / M.viscosity + 2 * bound := by
    field_simp
  have h4 : 0 ≤ ∑ i, ∑ j, ‖Strain.symPart (M.gradient t) i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine h.trans ?_
  rw [← h3]
  have hLN : 1 ≤ L * N := by linarith
  have hπ := Real.pi_pos
  have h5 : 2 * ((β + 1 - (α - 1) + 6) * (π * (r + 1 + 2) ^ 2) * ((r + 1 + 2) ^ 2 / 4)) +
      3 * ((2 * ℓ + 6) * (π * (ℓ + 2) ^ 2) * (ℓ + 2) ^ 2) ≤ tubeConst r ℓ * (L * N) := by
    have h6 : 0 ≤ 2 * (π * (r + 3) ^ 2 * ((r + 3) ^ 2 / 4)) := by positivity
    have h7 : 0 ≤ 3 * ((2 * ℓ + 6) * (π * (ℓ + 2) ^ 2) * (ℓ + 2) ^ 2) := by positivity
    have h8 := mul_le_mul_of_nonneg_left hL h6
    have h9 := mul_le_mul_of_nonneg_left hLN h7
    have h10 : 2 * ((β + 1 - (α - 1) + 6) * (π * (r + 1 + 2) ^ 2) * ((r + 1 + 2) ^ 2 / 4)) =
        2 * (π * (r + 3) ^ 2 * ((r + 3) ^ 2 / 4)) * (β - α + 8) := by ring
    rw [h10, tubeConst, add_mul]
    linarith
  have h11 := tubeConst_pos hr hℓ
  have h12 := (mul_le_mul_of_nonneg_left h5 (sq_nonneg M.density)).trans
    (le_of_eq (mul_assoc _ _ _).symm)
  exact mul_le_mul h12 (by linarith) (by linarith)
    (mul_nonneg (mul_nonneg (sq_nonneg _) h11.le) (by linarith))

/-! ### Theorem 4, third part -/

theorem half_square (x y : ℝ) : x ^ 2 / 2 - y ^ 2 ≤ (x - y) ^ 2 := by
  nlinarith [sq_nonneg (x - 2 * y)]

/-- Theorem 4(iii) at the ends of the periods, for a flow with a lifting. -/
theorem endpoint_of_lifting (H : Hull) (M : Motion) (hμ : 0 < M.viscosity)
    {lift : ℝ → Flow} {bound : ℝ} (hs : Lifting M lift bound)
    (hreg : ∀ N : ℕ, 2 ≤ N →
      HasGradient (lift (N * M.period)) (M.gradient (N * M.period)) ∧
      (∑ i, ∑ j, ∫ x in M.body (N * M.period),
        (Strain.symPart (M.gradient (N * M.period)) i j x) ^ 2) ≤ bound)
    {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (hc : ∀ N, 2 ≤ N → Confined H M N) {T : ℝ} (hT : T ≠ 0)
    (hF : Tendsto (fun N => M.meanLoad N 0) atTop (𝓝 T)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 2 ≤ N → c₁ * N - c₂ ≤ M.rate (N * M.period) := by
  have hτ := M.period_pos
  have hρ := M.density_pos
  have hl := H.length_pos
  have hcap := H.capLength_nonneg
  have hrad := H.radius_pos
  have hcr := H.capRadius_nonneg
  have hb := hs.bound_nonneg
  obtain ⟨R, hR, hbody⟩ := body_tube M
  set r := H.radius + H.capRadius + R with hr
  set L := H.length + H.capLength + 2 * R + 8 with hL
  have hK0 := tubeConst_pos (r := r) (ℓ := R + 1) (by positivity) (by linarith)
  set A := M.density ^ 2 * tubeConst r (R + 1) * L with hA
  have hr0 : 0 ≤ r := by positivity
  have hA0 : 0 < A := by positivity
  have hmain (N : ℕ) (hN : 2 ≤ N) : P N 0 ^ 2 ≤ A * N * (M.rate (N * M.period) / M.viscosity +
      2 * bound) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN0 : (0 : ℝ) ≤ N * M.period := by positivity
    have h := rate_lower M hμ hs hr0 (ℓ := R + 1) (s := M.travel N) (by linarith) (N := N)
      (t := N * M.period)
      (α := M.travel N - N * H.length - R) (β := M.travel N + H.capLength + R) hN0
      (by have : 0 ≤ (N : ℝ) * H.length := by positivity
          linarith)
      (L := L) (by
        rw [hL]
        have : (H.capLength + 2 * R + 8) * 1 ≤ (H.capLength + 2 * R + 8) * N :=
          mul_le_mul_of_nonneg_left hN1 (by positivity)
        linarith)
      (S := H.set N (offset H M N)) (by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨h1, h2, h3⟩ := H.base_within hy
        rw [shift_zero_coord, rsq_shift, offset]
        refine ⟨by linarith, by linarith, ?_⟩
        rcases h3 with h3 | h3
        · exact h3.trans (pow_le_pow_left₀ hrad.le (by linarith) 2)
        · exact h3.trans (pow_le_pow_left₀ hcr (by linarith) 2))
      (by
        intro x hx
        obtain ⟨h1, h2, h3⟩ := hbody N (by omega) (N * M.period)
          ⟨by linarith [show ((N : ℝ) - 1) * M.period = N * M.period - M.period by ring], le_rfl⟩
          x hx
        have : 0 ≤ (N : ℝ) * H.length := by positivity
        exact ⟨by linarith, by linarith, h3.trans (pow_le_pow_left₀ hR (by linarith) 2)⟩)
      (by
        intro x hx
        obtain ⟨h1, h2, h3⟩ := hbody N (by omega) (N * M.period)
          ⟨by linarith [show ((N : ℝ) - 1) * M.period = N * M.period - M.period by ring], le_rfl⟩
          x hx
        exact ⟨by linarith, by linarith, by nlinarith⟩)
      (hc N hN) (hreg N hN).1 (hreg N hN).2 (hP.1 N)
    refine h.trans (le_of_eq ?_)
    rw [hA]; ring
  -- the impulse grows linearly
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hF.abs.eventually
    (lt_mem_nhds (show |T| / 2 < |T| by linarith [abs_pos.2 hT]))))
  have hTp := abs_pos.2 hT
  set c := M.viscosity * (M.period * (|T| / 2)) ^ 2 / (2 * A) with hcd
  have hc0 : 0 < c := by positivity
  refine ⟨c, c * N₀ + M.viscosity * (P 0 0 ^ 2 / A + 2 * bound), hc0, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  by_cases hNN : N < N₀
  · have h1 : (N : ℝ) ≤ N₀ := by exact_mod_cast hNN.le
    have h2 : c * N ≤ c * N₀ := mul_le_mul_of_nonneg_left h1 hc0.le
    have h3 : 0 ≤ M.viscosity * (P 0 0 ^ 2 / A + 2 * bound) := by positivity
    linarith [rate_nonneg M (N * M.period)]
  · have h1 := hN₀ N (not_lt.1 hNN)
    have h2 := congrFun (hP.2 N (by omega)) 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
    set F := M.meanLoad N 0 with hF
    have h3 : (N * M.period * (|T| / 2)) ^ 2 ≤ (N * M.period * F) ^ 2 := by
      rw [mul_pow _ (|T| / 2), mul_pow _ F, ← sq_abs F]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1.le 2) (sq_nonneg _)
    have h4 := half_square (N * M.period * F) (P 0 0)
    have h5 : (N * M.period * F - P 0 0) ^ 2 = P N 0 ^ 2 := by
      have : P N 0 = -(N * M.period * F - P 0 0) := by linarith
      rw [this, neg_sq]
    have h6 := hmain N hN
    rw [← h5] at h6
    have h7 : (N * M.period * (|T| / 2)) ^ 2 / 2 - P 0 0 ^ 2 ≤
        A * N * (M.rate (N * M.period) / M.viscosity + 2 * bound) := by linarith
    have h8 : c * N - M.viscosity * (P 0 0 ^ 2 / A) - 2 * M.viscosity * bound ≤
        M.rate (N * M.period) := by
      have h9 : M.viscosity / (A * N) * ((N * M.period * (|T| / 2)) ^ 2 / 2 - P 0 0 ^ 2) ≤
          M.viscosity / (A * N) * (A * N * (M.rate (N * M.period) / M.viscosity + 2 * bound)) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
      have h10 : M.viscosity / (A * N) * (A * N * (M.rate (N * M.period) / M.viscosity +
          2 * bound)) = M.rate (N * M.period) + 2 * M.viscosity * bound := by field_simp
      have h11 : M.viscosity / (A * N) * ((N * M.period * (|T| / 2)) ^ 2 / 2 - P 0 0 ^ 2) =
          c * N - M.viscosity * (P 0 0 ^ 2 / A) / N := by rw [hcd]; field_simp
      have h12 : M.viscosity * (P 0 0 ^ 2 / A) / N ≤ M.viscosity * (P 0 0 ^ 2 / A) :=
        div_le_self (by positivity) hN1
      linarith
    have h13 : 0 ≤ c * N₀ := by positivity
    linarith

theorem loss_succ (M : Motion) (n : ℕ) : ∫ t in (0 : ℝ)..((n + 1 : ℕ) * M.period), M.rate t =
    (∫ t in (0 : ℝ)..(n * M.period), M.rate t) + cycleLoss M (n + 1) := by
  rw [cycleLoss]
  have h5 : (((n + 1 : ℕ) : ℝ) - 1) * M.period = (n : ℝ) * M.period := by push_cast; ring
  rw [h5]
  exact (intervalIntegral.integral_add_adjacent_intervals (a := 0)
    (by simpa using rate_interval M 0 n) (rate_interval M n (n + 1))).symm

/-- Theorem 4(iii) for almost every time, for a flow with a lifting. -/
theorem cycle_of_lifting (H : Hull) (M : Motion) (hμ : 0 < M.viscosity)
    {lift : ℝ → Flow} {bound : ℝ} (hs : Lifting M lift bound) {c : ℝ} (hc : 0 < c)
    (region : ℝ → Region)
    (hregion : ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ t ∂volume.restrict (Set.Icc (((N : ℝ) - 1) * M.period) (N * M.period)),
        (region t).set ⊆ tube H M c N)
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      M.velocity t ∈ admissible (region t).set)
    (P : ℝ → Fin 4 → ℝ)
    (hP : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), HasImpulse M.density (M.velocity t) (P t))
    (hgrow : 0 < liminf (fun t : ℝ => ENNReal.ofReal (|P t 0| / t)) atTop) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 1 ≤ N →
      c₁ * N - c₂ ≤ ∫ t in (((N : ℝ) - 1) * M.period)..(N * M.period), M.rate t) ∧
    Tendsto (M.mean M.rate) atTop atTop := by
  have hτ := M.period_pos
  have hρ := M.density_pos
  have hl := H.length_pos
  have hcap := H.capLength_nonneg
  have hrad := H.radius_pos
  have hb := hs.bound_nonneg
  obtain ⟨R, hR, hbody⟩ := body_tube M
  set r := H.radius + R with hr
  set L := c * H.length + H.capLength + 2 * R + 8 with hL
  have hK0 := tubeConst_pos (r := r) (ℓ := R + 1) (by positivity) (by linarith)
  set A := M.density ^ 2 * tubeConst r (R + 1) * L with hA
  have hr0 : 0 ≤ r := by positivity
  have hA0 : 0 < A := by positivity
  -- the growth of the impulse
  obtain ⟨κ, hκ0, t₀, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∃ t₀ : ℝ, ∀ t, t₀ ≤ t → 0 < t → κ * t ≤ |P t 0| := by
    obtain ⟨b, hb0, hbl⟩ := exists_between hgrow
    have h1 := eventually_lt_of_lt_liminf hbl
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 h1
    have hbt : b ≠ ⊤ := ne_top_of_lt (ht₀ t₀ le_rfl)
    refine ⟨b.toReal, ENNReal.toReal_pos hb0.ne' hbt, t₀, fun t ht h0 => ?_⟩
    have h2 := (ENNReal.lt_ofReal_iff_toReal_lt hbt).1 (ht₀ t ht)
    exact ((lt_div_iff₀ h0).1 h2).le
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|t₀| / M.period + 2)
  have htp : 0 ≤ |t₀| / M.period := by positivity
  set c₁ := M.viscosity * κ ^ 2 * M.period ^ 2 / (4 * A) * M.period with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set c₂ := c₁ * N₀ + 2 * M.viscosity * bound * M.period with hc₂
  -- the bound for one cycle
  have hcyc (N : ℕ) (hN : 1 ≤ N) : c₁ * N - c₂ ≤ cycleLoss M N := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hstep : ((N : ℝ) - 1) * M.period ≤ N * M.period := by linarith
    have hnn : 0 ≤ cycleLoss M N :=
      intervalIntegral.integral_nonneg hstep fun t _ => rate_nonneg M t
    by_cases hNN : N < N₀
    · have h1 : (N : ℝ) ≤ N₀ := by exact_mod_cast hNN.le
      have h2 : c₁ * N ≤ c₁ * N₀ := mul_le_mul_of_nonneg_left h1 hc₁0.le
      have h3 : 0 ≤ 2 * M.viscosity * bound * M.period := by positivity
      rw [hc₂]; linarith
    · have hNN' : (N₀ : ℝ) ≤ N := by exact_mod_cast not_lt.1 hNN
      have ht₀' : |t₀| / M.period + 2 ≤ N := hN₀.trans hNN'
      have hN2 : (0 : ℝ) < N := by linarith
      set k := M.viscosity * κ ^ 2 * M.period ^ 2 / (4 * A) * N - 2 * M.viscosity * bound with hk
      have hae : ∀ᵐ t ∂(volume : Measure ℝ),
          t ∈ Set.Icc (((N : ℝ) - 1) * M.period) (N * M.period) → k ≤ M.rate t := by
        have h1 := (ae_restrict_iff' measurableSet_Ici).1 hs.gradient
        have h2 := (ae_restrict_iff' measurableSet_Ici).1 hs.strain
        have h3 := (ae_restrict_iff' measurableSet_Ici).1 hsupp
        have h4 := (ae_restrict_iff' measurableSet_Ici).1 hP
        have h5 := (ae_restrict_iff' measurableSet_Icc).1 (hregion N hN)
        filter_upwards [h1, h2, h3, h4, h5] with t g1 g2 g3 gP gR htc
        have ht0 : 0 ≤ t := (mul_nonneg (by linarith) hτ.le).trans htc.1
        have hcN : 0 ≤ c * N * H.length := by positivity
        have h := rate_lower M hμ hs hr0 (ℓ := R + 1) (s := M.travel N) (by linarith) (N := N)
          (t := t) (α := M.travel N - c * N * H.length - R)
          (β := M.travel N + H.capLength + R) ht0 (by linarith) (L := L) (by
            rw [hL]
            have : (H.capLength + 2 * R + 8) * 1 ≤ (H.capLength + 2 * R + 8) * N :=
              mul_le_mul_of_nonneg_left hN1 (by positivity)
            linarith)
          (S := (region t).set) (by
            intro x hx
            obtain ⟨g4, g5, g6⟩ := gR htc hx
            exact ⟨by linarith, by linarith,
              g6.trans (pow_le_pow_left₀ hrad.le (by linarith) 2)⟩)
          (by
            intro x hx
            obtain ⟨g4, g5, g6⟩ := hbody N hN t htc x hx
            exact ⟨by linarith, by linarith, g6.trans (pow_le_pow_left₀ hR (by linarith) 2)⟩)
          (by
            intro x hx
            obtain ⟨g4, g5, g6⟩ := hbody N hN t htc x hx
            exact ⟨by linarith, by linarith, by nlinarith⟩)
          (g3 ht0) (g1 ht0) (g2 ht0) (gP ht0)
        -- the time is late
        have hN2' : (2 : ℝ) ≤ N := by linarith
        have h4 : t₀ ≤ (N - 2) * M.period :=
          (le_abs_self t₀).trans ((div_le_iff₀ hτ).1 (by linarith))
        have h5 : N * M.period / 2 ≤ t := by nlinarith [htc.1]
        have h6 : t₀ ≤ t := by linarith [htc.1]
        have h7 := hκ t h6 (lt_of_lt_of_le (by positivity) h5)
        have h8 : (κ * (N * M.period / 2)) ^ 2 ≤ P t 0 ^ 2 := by
          rw [← sq_abs (P t 0)]
          exact pow_le_pow_left₀ (by positivity)
            ((mul_le_mul_of_nonneg_left h5 hκ0.le).trans h7) 2
        have h9 := h8.trans h
        have h10 : M.viscosity / (A * N) * (κ * (N * M.period / 2)) ^ 2 ≤
            M.viscosity / (A * N) * (A * N * (M.rate t / M.viscosity + 2 * bound)) := by
          refine mul_le_mul_of_nonneg_left (h9.trans (le_of_eq ?_)) (by positivity)
          rw [hA]; ring
        have h11 : M.viscosity / (A * N) * (A * N * (M.rate t / M.viscosity + 2 * bound)) =
            M.rate t + 2 * M.viscosity * bound := by field_simp
        have h12 : M.viscosity / (A * N) * (κ * (N * M.period / 2)) ^ 2 =
            M.viscosity * κ ^ 2 * M.period ^ 2 / (4 * A) * N := by field_simp; ring
        rw [h11, h12] at h10
        rw [hk]; linarith
      have hri : IntervalIntegrable M.rate volume (((N : ℝ) - 1) * M.period) (N * M.period) := by
        have h1 := rate_interval M (N - 1) N
        rwa [Nat.cast_sub hN, Nat.cast_one] at h1
      have h1 := intervalIntegral.integral_mono_ae_restrict hstep
        (intervalIntegrable_const (c := k)) hri
        ((ae_restrict_iff' measurableSet_Icc).2 hae)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have h2 : (N * M.period - ((N : ℝ) - 1) * M.period) * k = c₁ * N -
          2 * M.viscosity * bound * M.period := by rw [hk, hc₁]; ring
      rw [h2] at h1
      have h3 : 0 ≤ c₁ * N₀ := by positivity
      rw [hc₂, cycleLoss]; linarith
  refine ⟨⟨c₁, c₂, hc₁0, hcyc⟩, ?_⟩
  have hsum (n : ℕ) : c₁ * (n : ℝ) ^ 2 / 2 - c₂ * n ≤
      ∫ t in (0 : ℝ)..(n * M.period), M.rate t := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [loss_succ]
        have h1 := hcyc (n + 1) (by omega)
        push_cast at h1 ⊢
        nlinarith
  have hlim : Tendsto (fun N : ℕ => c₁ / (2 * M.period) * (N : ℝ) - c₂ / M.period) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Motion.mean, le_inv_mul_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (hsum N)
  field_simp

/-- **Theorem 4(iii), at the ends of the periods.** Let the viscosity be positive, and let the
flow satisfy the no-slip condition and obey the impulse balance. At the ends of all periods from
the second on, let the vorticity lie in the closed hull, and let the velocity have there a square
integrable gradient and the surface velocity on the body. If the mean thrust has a nonzero limit,
the dissipation at the ends of the periods grows at least linearly. -/
theorem endpoint_growth (H : Hull) (M : Motion) (hμ : 0 < M.viscosity)
    {v : ℝ → X → X} (hs : NoSlip M v)
    (hreg : ∀ N : ℕ, 2 ≤ N → AttainsSurface (M.body (N * M.period)) (v (N * M.period))
      (M.velocity (N * M.period)) (M.gradient (N * M.period)))
    {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (hc : ∀ N, 2 ≤ N → Confined H M N) {T : ℝ} (hT : T ≠ 0)
    (hF : Tendsto (fun N => M.meanLoad N 0) atTop (𝓝 T)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 2 ≤ N → c₁ * N - c₂ ≤ M.rate (N * M.period) := by
  obtain ⟨bound, hl, hb⟩ := hs.lifting
  have hτ := M.period_pos
  have h0 (N : ℕ) : 0 ≤ (N : ℝ) * M.period := by positivity
  have h := endpoint_of_lifting H (M.join v) hμ hl
    (fun N hN => ⟨hs.hasGradient (h0 N) (hreg N hN), hb _ (h0 N)⟩) hP hc hT hF
  rwa [regrade_rate] at h

/-- **Theorem 4(iii), for almost every time.** Let the viscosity be positive, and let the flow
satisfy the no-slip condition. At almost every time of the `N`-th period let the vorticity lie in
the closure of a region inside a tube of fixed radius around the axis, which reaches from a fixed
distance ahead of the body to a distance proportional to `N` behind it (`tube`). If the axial
impulse grows at least linearly (`0 < liminf |P t 0| / t`), the dissipation per cycle grows at
least linearly, and the mean dissipation is infinite. Here `P t` is the impulse at almost every
time `t`, and the lower limit is taken over all times. -/
theorem cycle_growth (H : Hull) (M : Motion) (hμ : 0 < M.viscosity)
    {v : ℝ → X → X} (hs : NoSlip M v) {c : ℝ} (hc : 0 < c)
    (region : ℝ → Region)
    (hregion : ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ t ∂volume.restrict (Set.Icc (((N : ℝ) - 1) * M.period) (N * M.period)),
        (region t).set ⊆ tube H M c N)
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      M.velocity t ∈ admissible (region t).set)
    (P : ℝ → Fin 4 → ℝ)
    (hP : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), HasImpulse M.density (M.velocity t) (P t))
    (hgrow : 0 < liminf (fun t : ℝ => ENNReal.ofReal (|P t 0| / t)) atTop) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 1 ≤ N →
      c₁ * N - c₂ ≤ ∫ t in (((N : ℝ) - 1) * M.period)..(N * M.period), M.rate t) ∧
    Tendsto (M.mean M.rate) atTop atTop := by
  obtain ⟨bound, hl, _⟩ := hs.lifting
  have h := cycle_of_lifting H (M.join v) hμ hl hc region hregion hsupp P hP hgrow
  rwa [regrade_rate] at h

end Wake
end

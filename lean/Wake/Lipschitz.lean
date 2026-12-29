-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Cone

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

private theorem perp_add (n u v : X) : perp n (u + v) = perp n u + perp n v := by
  simp only [perp, inner_add_right, add_smul]
  abel

private theorem perp_sub (n u v : X) : perp n (u - v) = perp n u - perp n v := by
  simp only [perp, inner_sub_right, sub_smul]
  abel

private theorem perp_smul (n : X) (c : ℝ) (u : X) : perp n (c • u) = c • perp n u := by
  simp only [perp, inner_smul_right, smul_sub, mul_smul]

private theorem perp_self {n : X} (hn : ‖n‖ = 1) : perp n n = 0 := by
  simp [perp, hn]

private theorem norm_perp_le {n : X} (hn : ‖n‖ = 1) (v : X) : ‖perp n v‖ ≤ ‖v‖ := by
  have hsq : ‖perp n v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    calc ‖perp n v‖ ^ 2 = ⟪v - ⟪n, v⟫_ℝ • n, v - ⟪n, v⟫_ℝ • n⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, perp]
      _ = ‖v‖ ^ 2 - ⟪n, v⟫_ℝ ^ 2 := by
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            real_inner_comm v n, real_inner_self_eq_norm_sq, hn, RCLike.conj_to_real]
          ring
      _ ≤ ‖v‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2

private theorem abs_inner_le_norm {n : X} (hn : ‖n‖ = 1) (v : X) : |⟪n, v⟫_ℝ| ≤ ‖v‖ := by
  calc |⟪n, v⟫_ℝ| ≤ ‖n‖ * ‖v‖ := abs_real_inner_le_norm n v
    _ = ‖v‖ := by rw [hn, one_mul]

private theorem continuous_perp (n : X) : Continuous (perp n) := by
  unfold perp
  fun_prop

private theorem continuous_coord_zero : Continuous (fun x : X => x 0) :=
  (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous

private theorem inner_unitVec_zero (v : X) : ⟪v, unitVec 0⟫_ℝ = v 0 := by
  rw [unitVec, EuclideanSpace.inner_single_right]
  simp

private theorem abs_coord_zero_le_norm (v : X) : |v 0| ≤ ‖v‖ := by
  have hu : ‖unitVec 0‖ ≤ 1 := by
    have hsq : ‖unitVec 0‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_unitVec_zero]
      simp [unitVec]
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  calc |v 0| = |⟪v, unitVec 0⟫_ℝ| := by rw [inner_unitVec_zero]
    _ ≤ ‖v‖ * ‖unitVec 0‖ := abs_real_inner_le_norm v (unitVec 0)
    _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg v)
    _ = ‖v‖ := mul_one _

theorem LipschitzBoundary.localCone {Ω : Set X} (h : LipschitzBoundary Ω) : LocalCone Ω := by
  intro p hp
  rcases h p hp with ⟨n, r₀, h₀, K, γ, hn, hr₀, hh₀, hγ, hΩ⟩
  let m : ℝ := min r₀ h₀
  have hm : 0 < m := lt_min hr₀ hh₀
  have hmr : m ≤ r₀ := min_le_left _ _
  have hmh : m ≤ h₀ := min_le_right _ _
  let δ : ℝ := 1 / (4 * ((K : ℝ) + 1))
  have hK1 : 0 < (K : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := by
    have : 1 < 4 * ((K : ℝ) + 1) := by linarith [K.coe_nonneg]
    exact (div_lt_one (by positivity)).2 this
  have hKδ : (K : ℝ) * δ < 1 - δ := by
    have h1 : ((K : ℝ) + 1) * δ = 1 / 4 := by
      dsimp [δ]
      field_simp [hK1.ne']
    linarith
  refine ⟨n, m / 3, δ, m / 6, by linarith, hδ_pos, by linarith, ?_⟩
  intro y hy t ht z hz
  rcases hy with ⟨hy_cl, hy_ball⟩
  rcases ht with ⟨ht0, htε⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball hz
  have hy_le : γ (perp n (y - p)) ≤ ⟪n, y - p⟫_ℝ := by
    by_contra! hlt
    let V : Set X := {w | ⟪n, w - p⟫_ℝ < γ (perp n (w - p))} ∩ Metric.ball p m
    have hV_open : IsOpen V := by
      refine (isOpen_lt ?_ ?_).inter Metric.isOpen_ball
      · exact continuous_const.inner (continuous_id.sub continuous_const)
      · exact hγ.continuous.comp ((continuous_perp n).comp (continuous_id.sub continuous_const))
    have hyV : y ∈ V := by
      refine ⟨hlt, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    rcases mem_closure_iff.1 hy_cl V hV_open hyV with ⟨w, ⟨hw1, hw2⟩, hwΩ⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw2
    have hwr : ‖perp n (w - p)‖ < r₀ := (norm_perp_le hn _).trans_lt (hw2.trans_le hmr)
    have hwh : |⟪n, w - p⟫_ℝ| < h₀ := (abs_inner_le_norm hn _).trans_lt (hw2.trans_le hmh)
    exact lt_irrefl _ (hw1.trans ((hΩ w hwr hwh).1 hwΩ))
  have hz_norm : ‖z‖ < 2 := by
    calc ‖z‖ = ‖(z - n) + n‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - n‖ + ‖n‖ := norm_add_le _ _
      _ < δ + 1 := by rw [hn]; linarith
      _ < 2 := by linarith
  have hy'_norm : ‖(y + t • z) - p‖ < m := by
    calc ‖(y + t • z) - p‖ = ‖(y - p) + t • z‖ := by congr 1; abel
      _ ≤ ‖y - p‖ + ‖t • z‖ := norm_add_le _ _
      _ = ‖y - p‖ + t * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
      _ < m / 3 + (m / 6) * 2 := by nlinarith
      _ < m := by linarith
  have hy'r : ‖perp n ((y + t • z) - p)‖ < r₀ :=
    (norm_perp_le hn _).trans_lt (hy'_norm.trans_le hmr)
  have hy'h : |⟪n, (y + t • z) - p⟫_ℝ| < h₀ :=
    (abs_inner_le_norm hn _).trans_lt (hy'_norm.trans_le hmh)
  rw [hΩ (y + t • z) hy'r hy'h]
  have hnz : 1 - δ ≤ ⟪n, z⟫_ℝ := by
    have h1 : ⟪n, z⟫_ℝ = 1 + ⟪n, z - n⟫_ℝ := by
      calc ⟪n, z⟫_ℝ = ⟪n, n + (z - n)⟫_ℝ := by rw [add_sub_cancel]
        _ = ⟪n, n⟫_ℝ + ⟪n, z - n⟫_ℝ := inner_add_right _ _ _
        _ = 1 + ⟪n, z - n⟫_ℝ := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    have h2 : |⟪n, z - n⟫_ℝ| < δ := (abs_inner_le_norm hn _).trans_lt hz
    linarith [(abs_lt.1 h2).1]
  have hinner_ge : ⟪n, y - p⟫_ℝ + t * (1 - δ) ≤ ⟪n, (y + t • z) - p⟫_ℝ := by
    have heq : (y + t • z) - p = (y - p) + t • z := by abel
    rw [heq, inner_add_right, inner_smul_right]
    nlinarith
  have hγ_diff : γ (perp n ((y + t • z) - p)) - γ (perp n (y - p)) ≤ (K : ℝ) * (t * δ) := by
    have hlip := hγ.dist_le_mul (perp n ((y + t • z) - p)) (perp n (y - p))
    rw [Real.dist_eq, dist_eq_norm] at hlip
    have hsub : perp n ((y + t • z) - p) - perp n (y - p) = t • perp n (z - n) := by
      calc perp n ((y + t • z) - p) - perp n (y - p)
          = perp n (((y + t • z) - p) - (y - p)) := (perp_sub n _ _).symm
        _ = perp n (t • z) := by congr 1; abel
        _ = t • perp n z := perp_smul n t z
        _ = t • perp n ((z - n) + n) := by rw [sub_add_cancel]
        _ = t • (perp n (z - n) + perp n n) := by rw [perp_add]
        _ = t • perp n (z - n) := by rw [perp_self hn, add_zero]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le] at hlip
    have hple : ‖perp n (z - n)‖ ≤ δ := (norm_perp_le hn _).trans hz.le
    have hK_mul : (K : ℝ) * (t * ‖perp n (z - n)‖) ≤ (K : ℝ) * (t * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hple ht0.le) K.coe_nonneg
    exact (le_abs_self _).trans (hlip.trans hK_mul)
  nlinarith

theorem LocalCone.frontier_null {Ω : Set X} (ho : IsOpen Ω) (h : LocalCone Ω) :
    volume (frontier Ω) = 0 := by
  let S : Set X := frontier Ω
  have hS_meas : MeasurableSet S := isClosed_frontier.measurableSet
  have hS_disj : Disjoint S Ω := disjoint_frontier_iff_isOpen.2 ho
  have hae : ∀ᵐ p ∂(volume : Measure X).restrict S, False := by
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure X) S,
      ae_restrict_mem hS_meas] with p hlim hp
    rcases h p hp with ⟨d, r, δ, ε, hr, hδ, hε, hcone⟩
    let M : ℝ := ‖d‖ + δ
    have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg d) hδ
    have hδM_pos : 0 < δ / M := div_pos hδ hM
    have hδM_le : δ / M ≤ 1 := (div_le_one hM).2 (le_add_of_nonneg_left (norm_nonneg d))
    let c : ℝ := (δ / M) ^ Module.finrank ℝ X
    have hc_pos : 0 < c := pow_pos hδM_pos _
    have hc_le : c ≤ 1 := pow_le_one₀ hδM_pos.le hδM_le
    have h_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        volume (S ∩ Metric.closedBall p ρ) / volume (Metric.closedBall p ρ) ≤
          ENNReal.ofReal (1 - c) := by
      filter_upwards [Ioo_mem_nhdsGT (mul_pos hε hM)] with ρ hρ
      rcases hρ with ⟨hρ0, hρ_lt⟩
      let t : ℝ := ρ / M
      have ht0 : 0 < t := div_pos hρ0 hM
      have htε : t < ε := (div_lt_iff₀ hM).2 hρ_lt
      let B : Set X := Metric.ball (p + t • d) (t * δ)
      have hB_sub_Ω : B ⊆ Ω := by
        intro w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw
        let z : X := t⁻¹ • (w - p)
        have hw_eq : w = p + t • z := by
          dsimp [z]
          rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, add_sub_cancel]
        have hz : z ∈ Metric.ball d δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hzd : z - d = t⁻¹ • (w - (p + t • d)) := by
            simp only [z, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
            abel
          rw [hzd, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
          exact (inv_mul_lt_iff₀ ht0).2 hw
        rw [hw_eq]
        exact hcone p ⟨hp.1, Metric.mem_ball_self hr⟩ t ⟨ht0, htε⟩ z hz
      have hB_sub_CB : B ⊆ Metric.closedBall p ρ := by
        intro w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖w - p‖ = ‖(w - (p + t • d)) + t • d‖ := by congr 1; abel
          _ ≤ ‖w - (p + t • d)‖ + ‖t • d‖ := norm_add_le _ _
          _ ≤ t * δ + t * ‖d‖ := by
              rw [norm_smul, Real.norm_of_nonneg ht0.le]
              linarith
          _ = t * M := by dsimp [M]; ring
          _ = ρ := div_mul_cancel₀ ρ hM.ne'
      have h_disj_B : Disjoint (S ∩ Metric.closedBall p ρ) B :=
        (hS_disj.mono_left Set.inter_subset_left).mono_right hB_sub_Ω
      have h_meas_add :
          volume (S ∩ Metric.closedBall p ρ) + volume B ≤ volume (Metric.closedBall p ρ) := by
        rw [← measure_union h_disj_B measurableSet_ball]
        exact measure_mono (Set.union_subset Set.inter_subset_right hB_sub_CB)
      let u : ℝ≥0∞ := volume (Metric.closedBall p ρ)
      have hu_pos : u ≠ 0 := (Metric.measure_closedBall_pos volume p hρ0).ne'
      have hu_top : u ≠ ⊤ := measure_closedBall_lt_top.ne
      have hvolB : volume B = ENNReal.ofReal c * u := by
        dsimp [B, u, c]
        rw [Measure.addHaar_ball volume (p + t • d) (mul_pos ht0 hδ).le,
          Measure.addHaar_closedBall volume p hρ0.le]
        have htd : (t * δ) ^ Module.finrank ℝ X =
            (δ / M) ^ Module.finrank ℝ X * ρ ^ Module.finrank ℝ X := by
          have : t * δ = (δ / M) * ρ := by dsimp [t]; ring
          rw [this, mul_pow]
        rw [htd, ENNReal.ofReal_mul (pow_nonneg hδM_pos.le _), mul_assoc]
      rw [hvolB] at h_meas_add
      have hu_split : u = ENNReal.ofReal (1 - c) * u + ENNReal.ofReal c * u := by
        rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 hc_le) hc_pos.le, sub_add_cancel,
          ENNReal.ofReal_one, one_mul]
      have h_meas_add2 :
          volume (S ∩ Metric.closedBall p ρ) + ENNReal.ofReal c * u ≤
            ENNReal.ofReal (1 - c) * u + ENNReal.ofReal c * u :=
        h_meas_add.trans_eq hu_split
      have hcu_top : ENNReal.ofReal c * u ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_top
      have h_le_mul : volume (S ∩ Metric.closedBall p ρ) ≤ ENNReal.ofReal (1 - c) * u :=
        (ENNReal.add_le_add_iff_right hcu_top).1 h_meas_add2
      calc volume (S ∩ Metric.closedBall p ρ) / u
          = volume (S ∩ Metric.closedBall p ρ) * u⁻¹ := div_eq_mul_inv _ _
        _ ≤ (ENNReal.ofReal (1 - c) * u) * u⁻¹ := by gcongr
        _ = ENNReal.ofReal (1 - c) * (u * u⁻¹) := mul_assoc _ _ _
        _ = ENNReal.ofReal (1 - c) := by rw [ENNReal.mul_inv_cancel hu_pos hu_top, mul_one]
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - c) :=
      le_of_tendsto hlim h_ev
    have h_lt1 : ENNReal.ofReal (1 - c) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
    exact (not_le_of_gt h_lt1) h1_le
  rw [ae_iff] at hae
  simpa [S, Measure.restrict_apply_univ] using hae

/-- Cut an unbounded set that is a half-space far away by a large ball. -/
theorem LocalCone.inter_ball {D : Set X} (ho : IsOpen D) (h : LocalCone D) {l A : ℝ}
    (hl : 0 < l) (hA : 0 < A) (hfar : ∀ x : X, A / 2 < ‖x‖ → (x ∈ D ↔ x 0 < l)) :
    LocalCone (D ∩ Metric.ball 0 A) := by
  let G : Set X := D ∩ Metric.ball 0 A
  have hG_open : IsOpen G := ho.inter Metric.isOpen_ball
  intro p hp
  have hp_cl : p ∈ closure G := hp.1
  have hp_not : p ∉ G := fun hG => hp.2 (hG_open.interior_eq.symm ▸ hG)
  have hp_clD : p ∈ closure D := closure_mono Set.inter_subset_left hp_cl
  have hp_norm_le : ‖p‖ ≤ A := by
    have h1 : p ∈ closure (Metric.ball (0 : X) A) := closure_mono Set.inter_subset_right hp_cl
    have h2 : p ∈ Metric.closedBall (0 : X) A := Metric.closure_ball_subset_closedBall h1
    simpa [Metric.mem_closedBall, dist_zero_right] using h2
  rcases lt_or_eq_of_le hp_norm_le with hp_lt | hp_eq
  · have hp_ball : p ∈ Metric.ball (0 : X) A := by
      simpa [Metric.mem_ball, dist_zero_right] using hp_lt
    have hp_notD : p ∉ D := fun hpD => hp_not ⟨hpD, hp_ball⟩
    have hp_frD : p ∈ frontier D := by
      refine ⟨hp_clD, ?_⟩
      rwa [ho.interior_eq]
    rcases h p hp_frD with ⟨d, r₀, δ, ε₀, hr₀, hδ, hε₀, hcone⟩
    let η : ℝ := A - ‖p‖
    have hη : 0 < η := sub_pos.2 hp_lt
    let M : ℝ := ‖d‖ + δ
    have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg d) hδ
    let r : ℝ := min r₀ (η / 2)
    let ε : ℝ := min ε₀ ((η / 2) / M)
    refine ⟨d, r, δ, ε, lt_min hr₀ (half_pos hη), hδ,
      lt_min hε₀ (div_pos (half_pos hη) hM), ?_⟩
    intro y hy t ht z hz
    rcases hy with ⟨hy_clG, hy_ball⟩
    rcases ht with ⟨ht0, htε⟩
    have hy_clD : y ∈ closure D := closure_mono Set.inter_subset_left hy_clG
    have hy_ball₀ : y ∈ Metric.ball p r₀ :=
      Metric.ball_subset_ball (min_le_left _ _) hy_ball
    have ht₀ : t ∈ Set.Ioo 0 ε₀ := ⟨ht0, htε.trans_le (min_le_left _ _)⟩
    have h_inD : y + t • z ∈ D := hcone y ⟨hy_clD, hy_ball₀⟩ t ht₀ z hz
    have h_inB : y + t • z ∈ Metric.ball (0 : X) A := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hy_ball hz
      have hy_r : ‖y - p‖ < η / 2 := hy_ball.trans_le (min_le_right _ _)
      have ht_M : t * M < η / 2 := by
        have ht_div : t < (η / 2) / M := htε.trans_le (min_le_right _ _)
        exact (lt_div_iff₀ hM).1 ht_div
      have hz_M : ‖z‖ < M := by
        calc ‖z‖ = ‖(z - d) + d‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - d‖ + ‖d‖ := norm_add_le _ _
          _ < δ + ‖d‖ := by linarith
          _ = M := by dsimp [M]; ring
      have hy_norm : ‖y‖ < ‖p‖ + η / 2 := by
        calc ‖y‖ = ‖(y - p) + p‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - p‖ + ‖p‖ := norm_add_le _ _
          _ < ‖p‖ + η / 2 := by linarith
      calc ‖y + t • z‖ ≤ ‖y‖ + ‖t • z‖ := norm_add_le _ _
        _ = ‖y‖ + t * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
        _ < (‖p‖ + η / 2) + t * M := by nlinarith
        _ < ‖p‖ + η / 2 + η / 2 := by linarith
        _ = A := by dsimp [η]; ring
    exact ⟨h_inD, h_inB⟩
  · let r : ℝ := min (A / 8) (l / 3)
    let δ : ℝ := if 0 < p 0 then min (A / 8) (p 0 / 2) else A / 8
    let ε : ℝ := min (1 / 16) (l / (6 * A))
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with hp0
      · exact lt_min (by positivity) (half_pos hp0)
      · positivity
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hr_le : r ≤ A / 8 := min_le_left _ _
    have hδ_le : δ ≤ A / 8 := by
      dsimp [δ]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hε_le : ε ≤ 1 / 16 := min_le_left _ _
    refine ⟨-p, r, δ, ε, hr_pos, hδ_pos, hε_pos, ?_⟩
    intro y hy t ht z hz
    rcases hy with ⟨hy_clG, hy_ball⟩
    rcases ht with ⟨ht0, htε⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball hz
    rw [sub_neg_eq_add] at hz
    have hy_norm_le : ‖y‖ ≤ A := by
      have h1 : y ∈ closure (Metric.ball (0 : X) A) := closure_mono Set.inter_subset_right hy_clG
      have h2 : y ∈ Metric.closedBall (0 : X) A := Metric.closure_ball_subset_closedBall h1
      simpa [Metric.mem_closedBall, dist_zero_right] using h2
    have hy_clD : y ∈ closure D := closure_mono Set.inter_subset_left hy_clG
    have hy_p : ‖y - p‖ < A / 8 := hy_ball.trans_le hr_le
    have hz_p : ‖z + p‖ < A / 8 := hz.trans_le hδ_le
    have hz_norm : ‖z‖ < 2 * A := by
      calc ‖z‖ = ‖(z + p) - p‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖z + p‖ + ‖p‖ := norm_sub_le _ _
        _ < A / 8 + A := by linarith
        _ < 2 * A := by linarith
    have hy0_le : y 0 ≤ l := by
      by_contra! hlt
      let V : Set X := {w | l < w 0} ∩ Metric.ball p (A / 4)
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const continuous_coord_zero).inter Metric.isOpen_ball
      have hyV : y ∈ V := by
        refine ⟨hlt, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        linarith
      rcases mem_closure_iff.1 hy_clD V hV_open hyV with ⟨w, ⟨hw1, hw2⟩, hwD⟩
      rw [Metric.mem_ball, dist_eq_norm] at hw2
      have hw_far : A / 2 < ‖w‖ := by
        have h1 : ‖p‖ ≤ ‖w‖ + ‖p - w‖ := by
          calc ‖p‖ = ‖w + (p - w)‖ := by rw [add_sub_cancel]
            _ ≤ ‖w‖ + ‖p - w‖ := norm_add_le _ _
        rw [norm_sub_rev] at h1
        linarith
      exact lt_irrefl _ (hw1.trans ((hfar w hw_far).1 hwD))
    have ht_le : t < 1 / 16 := htε.trans_le hε_le
    have hy'_far : A / 2 < ‖y + t • z‖ := by
      have hy'_p : ‖(y + t • z) - p‖ < A / 4 := by
        calc ‖(y + t • z) - p‖ = ‖(y - p) + t • z‖ := by congr 1; abel
          _ ≤ ‖y - p‖ + ‖t • z‖ := norm_add_le _ _
          _ = ‖y - p‖ + t * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
          _ < A / 8 + (1 / 16) * (2 * A) := by nlinarith
          _ = A / 4 := by ring
      have h1 : ‖p‖ ≤ ‖y + t • z‖ + ‖p - (y + t • z)‖ := by
        calc ‖p‖ = ‖(y + t • z) + (p - (y + t • z))‖ := by rw [add_sub_cancel]
          _ ≤ ‖y + t • z‖ + ‖p - (y + t • z)‖ := norm_add_le _ _
      rw [norm_sub_rev] at h1
      linarith
    have hy'_lt_A : ‖y + t • z‖ < A := by
      have h_inner : ⟪y, z⟫_ℝ < -(A ^ 2) / 2 := by
        have heq : ⟪y, z⟫_ℝ = -‖p‖ ^ 2 + ⟪p, z + p⟫_ℝ - ⟪y - p, p⟫_ℝ + ⟪y - p, z + p⟫_ℝ := by
          have hy_eq : y = p + (y - p) := by abel
          have hz_eq : z = -p + (z + p) := by abel
          conv_lhs => rw [hy_eq, hz_eq]
          simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
          ring
        have h1 : ⟪p, z + p⟫_ℝ ≤ ‖p‖ * ‖z + p‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        have h2 : -⟪y - p, p⟫_ℝ ≤ ‖y - p‖ * ‖p‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have h3 : ⟪y - p, z + p⟫_ℝ ≤ ‖y - p‖ * ‖z + p‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        nlinarith [norm_nonneg (y - p), norm_nonneg (z + p)]
      have hsq : ‖y + t • z‖ ^ 2 < A ^ 2 := by
        have hexp : ‖y + t • z‖ ^ 2 = ‖y‖ ^ 2 + 2 * t * ⟪y, z⟫_ℝ + t ^ 2 * ‖z‖ ^ 2 := by
          rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]
          ring
        have hy_sq : ‖y‖ ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy_norm_le
        have hz_sq : ‖z‖ ^ 2 < 4 * A ^ 2 := by nlinarith [norm_nonneg z]
        have hterm1 : 2 * t * ⟪y, z⟫_ℝ < -(t * A ^ 2) := by
          have := mul_lt_mul_of_pos_left h_inner (mul_pos zero_lt_two ht0)
          linarith
        have hterm2 : t ^ 2 * ‖z‖ ^ 2 < 4 * t ^ 2 * A ^ 2 := by
          have := mul_lt_mul_of_pos_left hz_sq (sq_pos_of_pos ht0)
          linarith
        have hterm3 : 4 * t ^ 2 * A ^ 2 < t * A ^ 2 := by
          have htA : 0 < t * A ^ 2 := mul_pos ht0 (sq_pos_of_pos hA)
          nlinarith
        linarith
      nlinarith [norm_nonneg (y + t • z)]
    have hy'0_lt : (y + t • z) 0 < l := by
      have hcoord : (y + t • z) 0 = y 0 + t * z 0 := by simp
      rw [hcoord]
      by_cases hp0 : 0 < p 0
      · have hz_δ : ‖z + p‖ < p 0 / 2 := by
          have hδ_p0 : δ ≤ p 0 / 2 := by simp [δ, hp0]
          exact hz.trans_le hδ_p0
        have hzp0 : |z 0 + p 0| < p 0 / 2 := by
          have : |(z + p) 0| ≤ ‖z + p‖ := abs_coord_zero_le_norm (z + p)
          simpa using this.trans_lt hz_δ
        have hz0_neg : z 0 < 0 := by linarith [(abs_lt.1 hzp0).2]
        nlinarith
      · have hp0_le : p 0 ≤ 0 := le_of_not_gt hp0
        have hy_l : ‖y - p‖ < l / 3 := hy_ball.trans_le (min_le_right _ _)
        have hyp0 : |y 0 - p 0| < l / 3 := by
          have : |(y - p) 0| ≤ ‖y - p‖ := abs_coord_zero_le_norm (y - p)
          simpa using this.trans_lt hy_l
        have hy0_bound : y 0 < l / 3 := by linarith [(abs_lt.1 hyp0).2]
        have ht_l : t < l / (6 * A) := htε.trans_le (min_le_right _ _)
        have hz0_abs : |z 0| < 2 * A := (abs_coord_zero_le_norm z).trans_lt hz_norm
        have htz0 : t * z 0 < l / 3 := by
          have h1 : z 0 ≤ |z 0| := le_abs_self _
          have h2 : t * z 0 ≤ t * |z 0| := mul_le_mul_of_nonneg_left h1 ht0.le
          have h3 : t * |z 0| < (l / (6 * A)) * (2 * A) := by
            nlinarith [abs_nonneg (z 0)]
          have h4 : (l / (6 * A)) * (2 * A) = l / 3 := by
            field_simp [hA.ne']
            ring
          linarith
        linarith
    exact ⟨(hfar (y + t • z) hy'_far).2 hy'0_lt,
      by simpa [Metric.mem_ball, dist_zero_right] using hy'_lt_A⟩

theorem connected_inter_ball {D : Set X} (h : IsConnected D) {l A : ℝ}
    (hl : 0 < l) (hA : 0 < A) (hfar : ∀ x : X, A / 2 < ‖x‖ → (x ∈ D ↔ x 0 < l)) :
    IsConnected (D ∩ Metric.ball 0 A) := by
  let G : Set X := D ∩ Metric.ball 0 A
  let R : ℝ := 3 * A / 4
  have hR : 0 < R := by dsimp [R]; positivity
  have hR_gt : A / 2 < R := by dsimp [R]; linarith
  have hR_lt : R < A := by dsimp [R]; linarith
  let φ : X → X := fun x => (R / max R ‖x‖) • x
  have hmax_pos : ∀ x : X, 0 < max R ‖x‖ := fun x => lt_of_lt_of_le hR (le_max_left _ _)
  have hφ_cont : Continuous φ :=
    (continuous_const.div (continuous_const.max continuous_norm)
      (fun x => (hmax_pos x).ne')).smul continuous_id
  have hφ_eq_of_le : ∀ {x : X}, ‖x‖ ≤ R → φ x = x := by
    intro x hx
    dsimp [φ]
    rw [max_eq_left hx, div_self hR.ne', one_smul]
  have hφ_eq_of_gt : ∀ {x : X}, R < ‖x‖ → φ x = (R / ‖x‖) • x := by
    intro x hx
    dsimp [φ]
    rw [max_eq_right hx.le]
  let E : Set X := φ '' D
  have hE_conn : IsConnected E := h.image φ hφ_cont.continuousOn
  have hE_sub : E ⊆ G := by
    rintro _ ⟨x, hxD, rfl⟩
    by_cases hx : ‖x‖ ≤ R
    · rw [hφ_eq_of_le hx]
      refine ⟨hxD, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact hx.trans_lt hR_lt
    · have hx_gt : R < ‖x‖ := lt_of_not_ge hx
      have hx_pos : 0 < ‖x‖ := hR.trans hx_gt
      rw [hφ_eq_of_gt hx_gt]
      let k : ℝ := R / ‖x‖
      have hk0 : 0 < k := div_pos hR hx_pos
      have hk1 : k < 1 := (div_lt_one hx_pos).2 hx_gt
      have hnorm : ‖k • x‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hk0.le]
        exact div_mul_cancel₀ R hx_pos.ne'
      have hx0_lt : x 0 < l := (hfar x (hR_gt.trans hx_gt)).1 hxD
      have hkx0_lt : (k • x) 0 < l := by
        have hc : (k • x) 0 = k * x 0 := by simp
        rw [hc]
        calc k * x 0 < k * l := mul_lt_mul_of_pos_left hx0_lt hk0
          _ < 1 * l := mul_lt_mul_of_pos_right hk1 hl
          _ = l := one_mul l
      refine ⟨(hfar (k • x) (by linarith)).2 hkx0_lt, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, hnorm]
      exact hR_lt
  rcases hE_conn.nonempty with ⟨x₀, hx₀⟩
  refine ⟨⟨x₀, hE_sub hx₀⟩, isPreconnected_of_forall x₀ ?_⟩
  intro y hyG
  rcases hyG with ⟨hyD, hyB⟩
  rw [Metric.mem_ball, dist_zero_right] at hyB
  by_cases hy : ‖y‖ ≤ R
  · have hyE : y ∈ E := ⟨y, hyD, hφ_eq_of_le hy⟩
    exact ⟨E, hE_sub, hx₀, hyE, hE_conn.isPreconnected⟩
  · have hy_gt : R < ‖y‖ := lt_of_not_ge hy
    have hy_pos : 0 < ‖y‖ := hR.trans hy_gt
    let k : ℝ := R / ‖y‖
    have hk0 : 0 < k := div_pos hR hy_pos
    have hk1 : k < 1 := (div_lt_one hy_pos).2 hy_gt
    let γ : ℝ → X := fun s => s • y
    have hγ_cont : Continuous γ := continuous_id.smul continuous_const
    let S : Set X := γ '' Set.Icc k 1
    have hS_pre : IsPreconnected S := isPreconnected_Icc.image γ hγ_cont.continuousOn
    have hφy_E : φ y ∈ E := ⟨y, hyD, rfl⟩
    have hφy_S : φ y ∈ S := by
      refine ⟨k, ⟨le_rfl, hk1.le⟩, ?_⟩
      exact (hφ_eq_of_gt hy_gt).symm
    have hy_S : y ∈ S := ⟨1, ⟨hk1.le, le_rfl⟩, one_smul ℝ y⟩
    have hS_sub : S ⊆ G := by
      rintro _ ⟨s, ⟨hsk, hs1⟩, rfl⟩
      have hs0 : 0 < s := hk0.trans_le hsk
      have hsy_norm : ‖s • y‖ = s * ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs0.le]
      have hsy_ge : R ≤ ‖s • y‖ := by
        rw [hsy_norm]
        calc R = k * ‖y‖ := (div_mul_cancel₀ R hy_pos.ne').symm
          _ ≤ s * ‖y‖ := mul_le_mul_of_nonneg_right hsk hy_pos.le
      have hsy_lt : ‖s • y‖ < A := by
        rw [hsy_norm]
        calc s * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hs1 hy_pos.le
          _ = ‖y‖ := one_mul _
          _ < A := hyB
      have hy0_lt : y 0 < l := (hfar y (hR_gt.trans hy_gt)).1 hyD
      have hsy0_lt : (s • y) 0 < l := by
        have hc : (s • y) 0 = s * y 0 := by simp
        rw [hc]
        calc s * y 0 < s * l := mul_lt_mul_of_pos_left hy0_lt hs0
          _ ≤ 1 * l := mul_le_mul_of_nonneg_right hs1 hl.le
          _ = l := one_mul l
      refine ⟨(hfar (s • y) (hR_gt.trans_le hsy_ge)).2 hsy0_lt, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact hsy_lt
    refine ⟨E ∪ S, Set.union_subset hE_sub hS_sub, Or.inl hx₀, Or.inr hy_S, ?_⟩
    exact IsPreconnected.union' ⟨φ y, hφy_E, hφy_S⟩ hE_conn.isPreconnected hS_pre

end Wake
end

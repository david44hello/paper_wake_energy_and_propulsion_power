-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Definitions
public import Vortex.Solenoidal
public import Vortex.CurlIBP

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex
open Vortex.CurlTests Metric

private def impulseBump (n : ℕ) : ContDiffBump (0 : X) :=
  ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩

private theorem impulseBump_near (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ closedBall (0 : X) R,
      ⇑(impulseBump n) =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  have hR : R < (impulseBump n).rIn := by
    change R < (n : ℝ) + 1
    have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hx' : x ∈ ball (0 : X) (impulseBump n).rIn :=
    mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hx) hR)
  filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
  apply (impulseBump n).one_of_mem_closedBall
  exact ball_subset_closedBall hy

private def impulseSample (ρ : ℝ) (u : Flow) (i : Six) (n : ℕ) : ℝ :=
  ρ * ∫ x, ⟪u x, curl (vectorPotential (impulseBump n) 0 i) x⟫_ℝ

private theorem impulseSample_cutoff {D : Region} (η : Cutoff D)
    {u : Flow} (hu : u ∈ admissible D.set) (ρ : ℝ) (i : Six) :
    Tendsto (impulseSample ρ u i) atTop (𝓝 (η.impulse 0 ρ u i)) := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : X)).mp D.bounded
  have hcl : closure D.set ⊆ closedBall (0 : X) R :=
    closure_minimal hR isClosed_closedBall
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [impulseBump_near R] with n hn
  let ζ : Cutoff D :=
    ⟨impulseBump n, (impulseBump n).contDiff, (impulseBump n).hasCompactSupport,
      fun x hx => hn x (hcl hx)⟩
  exact congrFun (η.cutoff_independent ζ 0 ρ hu) i

private theorem integral_impulseBump_tendsto {g : X → ℝ}
    (hg : Integrable g volume) :
    Tendsto (fun n => ∫ x, impulseBump n x * g x) atTop
      (𝓝 (∫ x, g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    ?_ hg.norm ?_ ?_
  · intro n
    exact (impulseBump n).continuous.aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · intro n
    filter_upwards with x
    have h₀ : 0 ≤ impulseBump n x := by
      apply (impulseBump n).nonneg
    have h₁ : impulseBump n x ≤ 1 := by
      apply (impulseBump n).le_one
    rw [norm_mul, Real.norm_of_nonneg h₀]
    exact mul_le_of_le_one_left (norm_nonneg _) h₁
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [impulseBump_near (dist x (0 : X))] with n hn
    have hx : impulseBump n x = 1 :=
      (hn x (mem_closedBall.mpr le_rfl)).eq_of_nhds
    rw [hx, one_mul]

private theorem impulse_cross_bound (a b : X) :
    ‖cross a b‖ ≤ ‖crossB‖ * ‖a‖ * ‖b‖ := by
  rw [← crossB_apply]
  exact ((crossB a).le_opNorm b).trans
    (mul_le_mul_of_nonneg_right (crossB.le_opNorm a) (norm_nonneg _))

private theorem impulse_cross_cycle (w a x : X) :
    ⟪w, cross a x⟫_ℝ = ⟪a, cross x w⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross0, cross1, cross2]
  ring

private theorem impulse_cross_twice (w a x : X) :
    ⟪w, cross (cross a x) x⟫_ℝ = ⟪a, cross x (cross x w)⟫_ℝ := by
  calc
    ⟪w, cross (cross a x) x⟫_ℝ =
        ⟪cross a x, cross x w⟫_ℝ := impulse_cross_cycle w (cross a x) x
    _ = ⟪cross x w, cross a x⟫_ℝ := real_inner_comm _ _
    _ = ⟪a, cross x (cross x w)⟫_ℝ := impulse_cross_cycle (cross x w) a x

private theorem impulseSample_pairing {ρ : ℝ} {u : Flow} {w : X → X}
    (hm : AEStronglyMeasurable w volume)
    (hw : Integrable (fun x => (1 + ‖x‖ ^ 2) * ‖w x‖) volume)
    (hc : ∀ f : X → X, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, ⟪u x, curl f x⟫_ℝ) = ∫ x, ⟪w x, f x⟫_ℝ)
    (k : Six) (d C : ℝ) (p : X → X) {g : X → ℝ}
    (hp : Continuous p)
    (hb : ∀ x, ‖p x‖ ≤ C * (1 + ‖x‖ ^ 2))
    (hpot : ∀ (n : ℕ) (x : X),
      vectorPotential (impulseBump n) 0 k x = (impulseBump n x / d) • p x)
    (hpair : ∀ x, ⟪w x, p x⟫_ℝ = g x) :
    Tendsto (impulseSample ρ u k) atTop (𝓝 (ρ / d * ∫ x, g x)) := by
  have hg : Integrable g volume := by
    have he : g = fun x => ⟪w x, p x⟫_ℝ := funext fun x => (hpair x).symm
    rw [he]
    refine (hw.const_mul C).mono' (hm.inner hp.aestronglyMeasurable) ?_
    filter_upwards with x
    calc
      ‖⟪w x, p x⟫_ℝ‖ ≤ ‖w x‖ * ‖p x‖ := norm_inner_le_norm _ _
      _ ≤ ‖w x‖ * (C * (1 + ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
      _ = C * ((1 + ‖x‖ ^ 2) * ‖w x‖) := by ring
  have ht : Tendsto (fun n => ρ / d * ∫ x, impulseBump n x * g x)
      atTop (𝓝 (ρ / d * ∫ x, g x)) :=
    tendsto_const_nhds.mul (integral_impulseBump_tendsto hg)
  refine ht.congr' ?_
  filter_upwards with n
  unfold impulseSample
  rw [hc (vectorPotential (impulseBump n) 0 k)
    (potential_smooth (impulseBump n).contDiff 0 k)
    (potential_compact (impulseBump n).hasCompactSupport 0 k)]
  rw [div_eq_mul_inv ρ d, mul_assoc]
  apply congrArg (fun r : ℝ => ρ * r)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [hpot n x, inner_smul_right, hpair x]
  ring

private theorem impulseSample_limit {ρ : ℝ} {u : Flow} {P : Fin 4 → ℝ}
    (hP : HasImpulse ρ u P) (i : Fin 4) :
    Tendsto (impulseSample ρ u (emb i)) atTop (𝓝 (P i)) := by
  rcases hP with ⟨D, η, hu, hη⟩ | ⟨w, hm, hw, hc, hlin, hang⟩
  · rw [hη i]
    exact impulseSample_cutoff η hu ρ (emb i)
  · have hL (j : Fin 3) :
        Tendsto (impulseSample ρ u (.inl j)) atTop (𝓝 (P j.castSucc)) := by
      rw [hlin j]
      refine impulseSample_pairing hm hw hc (.inl j) 2
        (‖crossB‖ * ‖unitVec j‖) (fun x => cross (unitVec j) x)
        ?_ ?_ ?_ ?_
      · exact (crossB (unitVec j)).continuous
      · intro x
        refine (impulse_cross_bound (unitVec j) x).trans ?_
        apply mul_le_mul_of_nonneg_left
        · nlinarith only [sq_nonneg (‖x‖ - 1 / 2)]
        · positivity
      · intro n x
        simp [vectorPotential]
      · intro x
        exact impulse_cross_cycle (w x) (unitVec j) x
    have hA : Tendsto (impulseSample ρ u (.inr 0)) atTop (𝓝 (P 3)) := by
      rw [hang]
      refine impulseSample_pairing hm hw hc (.inr 0) 3
        (‖crossB‖ * (‖crossB‖ * ‖unitVec 0‖))
        (fun x => cross (cross (unitVec 0) x) x) ?_ ?_ ?_ ?_
      · simp only [← crossB_apply]
        fun_prop
      · intro x
        have hB : 0 ≤ ‖crossB‖ := by positivity
        calc
          ‖cross (cross (unitVec 0) x) x‖ ≤
              ‖crossB‖ * ‖cross (unitVec 0) x‖ * ‖x‖ :=
            impulse_cross_bound _ _
          _ ≤ ‖crossB‖ * (‖crossB‖ * ‖unitVec 0‖ * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (impulse_cross_bound (unitVec 0) x) hB)
              (norm_nonneg x)
          _ = ‖crossB‖ * (‖crossB‖ * ‖unitVec 0‖) * ‖x‖ ^ 2 := by ring
          _ ≤ ‖crossB‖ * (‖crossB‖ * ‖unitVec 0‖) * (1 + ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
              (by positivity)
      · intro n x
        simp [vectorPotential]
      · intro x
        exact impulse_cross_twice (w x) (unitVec 0) x
    fin_cases i
    · exact hL 0
    · exact hL 1
    · exact hL 2
    · exact hA

/-- For a field with vorticity in a region the impulse is the one tested in that region. -/
theorem HasImpulse.eq_impulse {ρ : ℝ} {u : Flow} {P : Fin 4 → ℝ} (hP : HasImpulse ρ u P)
    {D : Region} (η : Cutoff D) (hu : u ∈ admissible D.set) (i : Fin 4) :
    P i = η.impulse 0 ρ u (emb i) := by
  exact tendsto_nhds_unique (impulseSample_limit hP i)
    (impulseSample_cutoff η hu ρ (emb i))

/-- The impulse of a field is well defined. -/
theorem HasImpulse.unique {ρ : ℝ} {u : Flow} {P Q : Fin 4 → ℝ} (hP : HasImpulse ρ u P)
    (hQ : HasImpulse ρ u Q) : P = Q := by
  funext i
  exact tendsto_nhds_unique (impulseSample_limit hP i) (impulseSample_limit hQ i)

end Wake
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.BallGram

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Metric

namespace Cutoff
variable {D : Region} (η : Cutoff D) {R ρ μ : ℝ} {o : X}

theorem scalar_solve (a : ℝ) (ha : 0 < a) (I : Axis → ℝ) :
    (a • (1 : Matrix Axis Axis ℝ))⁻¹ *ᵥ I = a⁻¹ • I := by
  have hi : (a • (1 : Matrix Axis Axis ℝ))⁻¹ = a⁻¹ • (1 : Matrix Axis Axis ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [hi, Matrix.smul_mulVec, one_mulVec]

theorem ball_optimum (hd : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (I : Axis → ℝ) :
    D.optimum (η.rotations o) I =
      (8*π*R^5/15)⁻¹ • synth (η.rotations o) I := by
  have hi := η.ball_inertia hd hr hg
  unfold inertia at hi
  have he : project D.inside (η.rotations o) = η.rotations o :=
    funext fun i => η.ball_rot hd hg i
  rw [Region.optimum, hi, scalar_solve _ (by positivity), he]
  simp [synth, Finset.smul_sum, smul_smul]

theorem hill_rep (hd : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hρ : 0 < ρ) (I : Axis → ℝ) :
    ⇑((2/ρ) • D.optimum (η.rotations o) I) =ᵐ[volume]
      (ball o R).indicator (hillVorticity R ρ o I) := by
  rw [η.ball_optimum hd hr hg, smul_smul,
    show 2/ρ * (8*π*R^5/15)⁻¹ = 15/(4*π*ρ*R^5) by field_simp; norm_num]
  let a := 15/(4*π*ρ*R^5)
  let v := synth (η.rotations o) I
  have hin := synth_agrees (v := η.rotations o) (η.linear_agrees o) I
  have hout : agrees D.setᶜ v 0 :=
    synth_mem (S := vanish D.setᶜ) (v := η.rotations o)
      (fun i => η.mode_supported o (.inl i)) I
  rw [← hd]
  filter_upwards [hin, hout, Lp.coeFn_smul a v] with x hx ho he
  change (a • v : Flow) x = _
  rw [he, Pi.smul_apply]
  by_cases h : x ∈ D.set
  · rw [Set.indicator_of_mem h]
    change a • synth (η.rotations o) I x = _
    rw [hx h, synth_rot]
    rfl
  · rw [Set.indicator_of_notMem h, ho h, Pi.zero_apply, smul_zero]

theorem hill (hd : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (he : D.LocalExact) (hb : D.Inversion) (hρ : 0 < ρ) (hμ : 0 < μ) (I : Axis → ℝ) :
    let P := Region.linearImpulse ρ (η.rotations o)
    let B := 15*μ*(I ⬝ᵥ I)/(2*π*ρ^2*R^5)
    let w₀ := (2/ρ) • D.optimum (η.rotations o) I
    w₀ ∈ D.inside ∧ P w₀ = I ∧
    ⇑w₀ =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I) ∧
    (∃! u : Flow, HasVorticity u w₀) ∧ dissipation μ w₀ = B ∧
    ∀ w ∈ D.inside, P w = I → B ≤ dissipation μ w ∧
      (dissipation μ w = B ↔ ⇑w =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I)) := by
  have H := η.stokes_zhukovskii o he hb hρ hμ I
  have hB : 4*μ/ρ^2 * form (η.inertia o) I = 15*μ*(I ⬝ᵥ I)/(2*π*ρ^2*R^5) := by
    rw [η.ball_inertia hd hr hg, form, scalar_solve _ (by positivity), dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  dsimp only at H
  rw [hB] at H
  obtain ⟨_,hw,hp,hu,hc,hmin⟩ := H
  have hrep := η.hill_rep hd hr hg hρ I
  refine ⟨hw,hp,hrep,hu,hc,?_⟩
  intro w hm hi
  obtain ⟨hle,heq⟩ := hmin w hm hi
  exact ⟨hle,heq.trans ⟨fun h => h.symm ▸ hrep, fun h => Lp.ext (h.trans hrep.symm)⟩⟩

theorem swirl_floor (hd : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (he : D.LocalExact) (hb : D.Inversion) (hρ : 0 < ρ) (hμ : 0 < μ) (I L : Axis → ℝ) :
    let B := 15*μ*(I ⬝ᵥ I)/(2*π*ρ^2*R^5) + 525*μ*(L ⬝ᵥ L)/(8*π*ρ^2*R^7)
    let w₀ := synth (project D.inside (η.modeTests o))
      (Sum.elim ((15/(4*π*ρ*R^5)) • I) ((175/(8*π*ρ*R^7)) • L))
    w₀ ∈ D.inside ∧ (∃! u : Flow, HasVorticity u w₀) ∧
    (∀ u, HasVorticity u w₀ → η.impulse o ρ u = Sum.elim I L) ∧
    dissipation μ w₀ = B ∧
    ∀ u w, HasVorticity u w → w ∈ D.inside → η.impulse o ρ u = Sum.elim I L →
      B ≤ dissipation μ w ∧ (dissipation μ w = B ↔ w = w₀) := by
  have h := (η.coupled_law o he hb hρ hμ I L).2
  have hG := η.ball_gram hd hr hg
  unfold coupled at hG
  simp only [Region.optimum, coupled, hG,
    BlockValues.coupled_viscous_form ρ μ R hρ hμ hr,
    BlockValues.coupled_coefficients ρ R hρ hr] at h
  exact h

end Cutoff

end Vortex
end

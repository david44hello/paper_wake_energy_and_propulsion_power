-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Neumann
public import Vortex.Shift

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Cutoff
variable {D : Region} (η : Cutoff D)

theorem mode_agrees (o : X) (i : Six) :
    agrees D.set (η.modeTests o i) (modes o i) := by
  let f := vectorPotential η.value o i
  let p := ((potential_smooth η.smooth o i).continuous.memLp_of_hasCompactSupport
      (p := 2) (μ := (volume : Measure X)) (potential_compact η.compact o i)).toLp f
  have hp : ⇑p =ᵐ[volume] f := MemLp.coeFn_toLp _
  change agrees D.set (scale i • D.core p) _
  filter_upwards [hp, D.core_agrees p, Lp.coeFn_smul (scale i) (D.core p)] with x h k hs hx
  rw [hs, Pi.smul_apply, k hx, h]
  have he : η.value x = 1 := (η.near x (subset_closure hx)).eq_of_nhds
  rcases i with i | i <;> simp [f, vectorPotential, modes, scale, rot, he, smul_smul]

theorem linear_agrees (o : X) (i : Axis) :
    agrees D.set (η.modeTests o (.inl i)) (rot o i) :=
  η.mode_agrees o (.inl i)

theorem impulse_vorticity {u w : Flow} (hu : HasVorticity u w)
    (hw : w ∈ D.inside) (o : X) (ρ : ℝ) (i : Six) :
    η.impulse o ρ u i = ρ / scale i * moments 1 (η.modeTests o) w i := by
  let p := ((potential_smooth η.smooth o i).continuous.memLp_of_hasCompactSupport
    (p := 2) (μ := (volume : Measure X)) (potential_compact η.compact o i)).toLp _
  have hp : ⇑p =ᵐ[volume] vectorPotential η.value o i := MemLp.coeFn_toLp _
  have hc := disjoint_inner (D.shell_vanish p) hw.2
  rw [inner_sub_left, sub_eq_zero] at hc
  have hpair : (∫ x, ⟪w x, vectorPotential η.value o i x⟫_ℝ) = ⟪p,w⟫_ℝ := by
    rw [real_inner_comm, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [hx]
  rw [impulse, hu.2 _ (potential_smooth η.smooth o i) (potential_compact η.compact o i),
    hpair, hc]
  change ρ * _ = ρ / scale i * (1 * ⟪scale i • D.core p, w⟫_ℝ)
  rw [real_inner_smul_left]
  have hi : scale i ≠ 0 := by cases i <;> norm_num [scale]
  field_simp

theorem stokes_zhukovskii (o : X) (hd : D.LocalExact) (hb : D.Inversion)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (I : Axis → ℝ) :
    let J := η.inertia o
    let w₀ := (2/ρ) • D.optimum (η.rotations o) I
    let bound := 4*μ/ρ^2 * form J I
    J.PosDef ∧ w₀ ∈ D.inside ∧ Region.linearImpulse ρ (η.rotations o) w₀ = I ∧
    (∃! u : Flow, HasVorticity u w₀) ∧ dissipation μ w₀ = bound ∧
    ∀ w ∈ D.inside, Region.linearImpulse ρ (η.rotations o) w = I →
      bound ≤ dissipation μ w ∧ (dissipation μ w = bound ↔ w = w₀) :=
  Region.linear_viscous (Region.rot_independent hd (η.linear_agrees o)) hb hρ hμ I

theorem coupled_law (o : X) (hd : D.LocalExact) (hb : D.Inversion)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (I L : Axis → ℝ) :
    let q := Sum.elim ((2/ρ) • I) ((3/ρ) • L)
    let G := η.coupled o
    let w₀ := D.optimum (η.modeTests o) q
    G.PosDef ∧ w₀ ∈ D.inside ∧
    (∃! u : Flow, HasVorticity u w₀) ∧
    (∀ u, HasVorticity u w₀ → η.impulse o ρ u = Sum.elim I L) ∧
    dissipation μ w₀ = μ * form G q ∧
    ∀ u w, HasVorticity u w → w ∈ D.inside → η.impulse o ρ u = Sum.elim I L →
      μ * form G q ≤ dissipation μ w ∧
      (dissipation μ w = μ * form G q ↔ w = w₀) := by
  let q := Sum.elim ((2/ρ) • I) ((3/ρ) • L)
  obtain ⟨hG,hw,hp,hu,hc,hmin⟩ := Region.viscous
    (Region.modes_independent hd (η.mode_agrees o)) hb hμ q
  refine ⟨hG,hw,hu,?_,hc,?_⟩
  · intro u hv
    funext i
    rw [impulse_vorticity η hv hw, hp]
    rcases i with i | i <;> simp [scale,q] <;> field_simp
  · intro u w hur hwr hi
    apply hmin w hwr
    funext i
    have he := congrFun hi i
    rw [impulse_vorticity η hur hwr] at he
    rcases i with i | i <;> simp [scale,q] at he ⊢ <;> field_simp at he ⊢ <;> linarith

theorem coupled_shift (o a : X) (p : Six → ℝ) :
    let S := Covariance.shear a.ofLp (3/2)
    η.coupled (o+a) = S * η.coupled o * Sᵀ ∧
    form (η.coupled (o+a)) (S *ᵥ p) = form (η.coupled o) p := by
  have hh := Region.modes_shift (Region.gradients_inside D) (η.mode_agrees o)
    (η.mode_agrees (o+a))
  have hc := (Covariance.change 1 _ (Covariance.shear_isUnit _ _) _ _ hh 0 p).2
  simpa only [tensor, one_smul, coupled, Region.inertia] using hc

theorem inertia_shift (o a : X) : η.inertia (o+a) = η.inertia o :=
  (Region.rotations_shift (Region.gradients_inside D) (η.linear_agrees o)
    (η.linear_agrees (o+a))).2

end Cutoff

end Vortex
end

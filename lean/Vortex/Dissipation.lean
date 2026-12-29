-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Kirchhoff

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Region

variable {D : Region}

/-- Local consequence of the Helmholtz decomposition. -/
def LocalExact (D : Region) : Prop :=
  ∀ (g : Flow) (f : X → X), agrees D.set g f → ContDiff ℝ 1 f →
    g ∈ D.insideᗮ → ∀ x ∈ D.set, curl f x = 0

open scoped ContDiff in
/-- Smooth global gradients restricted to the region annihilate the
confined subspace. -/
def InteriorGradients (D : Region) : Prop :=
  ∀ (g : Flow) (f : X → ℝ), agrees D.set g (grad f) → ContDiff ℝ ∞ f → g ∈ D.insideᗮ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact minimum over confined vorticities, without a velocity inversion input. -/
theorem kinematic {v : ι → Flow} (hi : LinearIndependent ℝ (project D.inside v))
    {μ : ℝ} (hμ : 0 < μ) (p : ι → ℝ) :
    let G := D.inertia v
    let w₀ := D.optimum v p
    G.PosDef ∧ w₀ ∈ D.inside ∧ moments 1 v w₀ = p ∧
    dissipation μ w₀ = μ * form G p ∧
    ∀ w ∈ D.inside, moments 1 v w = p →
      μ * form G p ≤ dissipation μ w ∧
      (dissipation μ w = μ * form G p ↔ w = w₀) := by
  have hm : (tensor 1 (project D.inside v)).PosDef := tensor_pos one_pos hi
  let w₀ := leastField 1 (project D.inside v) p
  have hm₀ : w₀ ∈ D.inside := synth_mem (proj_mem D.inside v) _
  have hp := (proj_moments hm₀ 1 v).symm.trans (moments_least hm p)
  have hc := least_cost hm p
  have hf (w : Flow) (hw : w ∈ D.inside) (he : moments 1 v w = p) :=
    minimum one_pos hm ((proj_moments hw 1 v).trans he)
  simp only [w₀, leastField, tensor, one_smul, one_mul] at hm₀ hp hc hf
  refine ⟨posDef_gram_of_linearIndependent hi, hm₀, hp, congrArg (μ * ·) hc, ?_⟩
  intro w hw he
  obtain ⟨hle,heq⟩ := hf w hw he
  exact ⟨mul_le_mul_of_nonneg_left hle hμ.le, (mul_right_inj' hμ.ne').trans heq⟩

theorem viscous {v : ι → Flow} (hi : LinearIndependent ℝ (project D.inside v))
    (hb : D.Inversion) {μ : ℝ} (hμ : 0 < μ) (p : ι → ℝ) :
    let G := D.inertia v
    let w₀ := D.optimum v p
    G.PosDef ∧ w₀ ∈ D.inside ∧ moments 1 v w₀ = p ∧
    (∃! u : Flow, HasVorticity u w₀) ∧ dissipation μ w₀ = μ * form G p ∧
    ∀ w ∈ D.inside, moments 1 v w = p →
      μ * form G p ≤ dissipation μ w ∧
      (dissipation μ w = μ * form G p ↔ w = w₀) := by
  obtain ⟨hm,hw,hp,hc,he⟩ := kinematic hi hμ p
  exact ⟨hm,hw,hp,hb _ hw,hc,he⟩

theorem impulse_iff {ρ : ℝ} (hρ : 0 < ρ) (v : Axis → Flow) (w : Flow) (I : Axis → ℝ) :
    linearImpulse ρ v w = I ↔ moments 1 v w = (2/ρ) • I := by
  unfold linearImpulse
  constructor
  · rintro rfl
    rw [smul_smul, show 2/ρ * (ρ/2) = 1 by field_simp, one_smul]
  · intro h
    rw [h, smul_smul, show ρ/2 * (2/ρ) = 1 by field_simp, one_smul]

theorem linear_kinematic {v : Axis → Flow} (hi : LinearIndependent ℝ (project D.inside v))
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (I : Axis → ℝ) :
    let J := D.inertia v
    let w₀ := (2/ρ) • D.optimum v I
    let bound := 4*μ/ρ^2 * form J I
    J.PosDef ∧ w₀ ∈ D.inside ∧ linearImpulse ρ v w₀ = I ∧
    dissipation μ w₀ = bound ∧
    ∀ w ∈ D.inside, linearImpulse ρ v w = I →
      bound ≤ dissipation μ w ∧ (dissipation μ w = bound ↔ w = w₀) := by
  have hs : D.optimum v ((2/ρ) • I) = (2/ρ) • D.optimum v I := by
    simp [optimum, synth, mulVec_smul, Finset.smul_sum, smul_smul]
  have he : μ * form (D.inertia v) ((2/ρ) • I) = 4*μ/ρ^2 * form (D.inertia v) I := by
    rw [form_smul]
    ring
  have hall := kinematic hi hμ ((2/ρ) • I)
  dsimp only at hall
  rw [hs, he] at hall
  obtain ⟨hJ, hw, hp, hc, hall⟩ := hall
  exact ⟨hJ, hw, (impulse_iff hρ _ _ _).mpr hp, hc,
    fun w hw' hi' => hall w hw' ((impulse_iff hρ _ _ _).mp hi')⟩

theorem linear_viscous {v : Axis → Flow} (hi : LinearIndependent ℝ (project D.inside v))
    (hb : D.Inversion) {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (I : Axis → ℝ) :
    let J := D.inertia v
    let w₀ := (2/ρ) • D.optimum v I
    let bound := 4*μ/ρ^2 * form J I
    J.PosDef ∧ w₀ ∈ D.inside ∧ linearImpulse ρ v w₀ = I ∧
    (∃! u : Flow, HasVorticity u w₀) ∧ dissipation μ w₀ = bound ∧
    ∀ w ∈ D.inside, linearImpulse ρ v w = I →
      bound ≤ dissipation μ w ∧ (dissipation μ w = bound ↔ w = w₀) := by
  obtain ⟨hm,hw,hp,hc,he⟩ := linear_kinematic hi hρ hμ I
  exact ⟨hm,hw,hp,hb _ hw,hc,he⟩

omit [DecidableEq ι] in
theorem inertia_mono {D E : Region} (h : D.set ⊆ E.set)
    {v w : ι → Flow} {f : ι → X → X}
    (hv : ∀ i, agrees D.set (v i) (f i)) (hw : ∀ i, agrees E.set (w i) (f i)) :
    (E.inertia w - D.inertia v).PosSemidef := by
  have hed (i : ι) : agrees D.set (w i) (f i) := by
    filter_upwards [hw i] with x hx he
    exact hx (h he)
  have hm := proj_mono (S := D.inside) (T := E.inside) (v := v) (w := w)
    (c := 1) one_pos (confined_mono h) fun _ hu =>
    agree_moments hu (fun i => agrees_sub (hv i) (hed i)) 1
  simpa only [tensor, one_smul, inertia] using hm

end Region

end Vortex
end

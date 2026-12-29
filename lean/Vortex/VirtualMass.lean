-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Hodge
public import Vortex.Rigid

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Rigid Covariance

/-- The standard distributional divergence-of-curl identity for compact smooth tests. -/
def DivCurl : Prop :=
  ∀ f : X → X, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∀ g : Flow, (g : X → X) =ᵐ[volume] curl f → g ∈ sol

namespace Region

variable (D : Region)

theorem test_in_outer (hc : DivCurl) : exteriorTests D.set ≤ D.outer := by
  apply Submodule.span_le.mpr
  rintro g ⟨f, hf, hcomp, hs, he⟩
  refine ⟨hc f hf hcomp g he, ?_⟩
  change agrees D.set g 0
  filter_upwards [he] with x hx h
  have hx' : x ∉ tsupport f := fun hm => hs hm (subset_closure h)
  rw [hx]
  simp [curl, fderiv_of_notMem_tsupport ℝ hx', cross]

theorem potential_admissible (hc : DivCurl) : D.potential ≤ admissible D.set :=
  fun _ hu => ⟨hu.1, Submodule.orthogonal_le (D.test_in_outer hc) hu.2⟩

theorem lift_independent {v : Six → Flow} {o : X}
    (hv : ∀ i, agrees D.set (v i) (rigid o i)) :
    LinearIndependent ℝ (D.kirchhoff v) :=
  independent D.isOpen D.nonempty o _ (fun i => D.lift_agrees (hv i))

/-- Variational virtual mass law for any six solenoidal test extensions of
the translations and rotations. -/
theorem least_energy (hc : DivCurl) (hex : D.NoPeriods)
    {v : Six → Flow} {o : X} (hv : ∀ i, v i ∈ sol)
    (ht : ∀ i, agrees D.set (v i) (rigid o i))
    {ρ : ℝ} (hρ : 0 < ρ) (p : Six → ℝ) :
    let M := tensor ρ (D.kirchhoff v)
    let u₀ := leastField ρ (D.kirchhoff v) p
    M.PosDef ∧ u₀ ∈ admissible D.set ∧ moments ρ v u₀ = p ∧
    kinetic ρ u₀ = form M p / 2 ∧
    (∀ u ∈ admissible D.set, moments ρ v u = p →
      form M p / 2 ≤ kinetic ρ u ∧ (kinetic ρ u = form M p / 2 ↔ u = u₀)) ∧
    agrees D.set u₀ (fun x => WithLp.toLp 2 ((M⁻¹ *ᵥ p) ∘ Sum.inl) +
      cross (WithLp.toLp 2 ((M⁻¹ *ᵥ p) ∘ Sum.inr)) (x-o)) := by
  obtain ⟨hm, hu, hp, he, hmin⟩ := D.energy_law hρ hv (D.lift_independent ht) p
  refine ⟨hm, D.potential_admissible hc hu, hp, he,
    fun u ha => hmin u ⟨ha.1, hex ha⟩, ?_⟩
  simpa only [rigid_synth, leastField] using
    synth_agrees (v := D.kirchhoff v) (f := rigid o) (fun i => D.lift_agrees (ht i))
      ((tensor ρ (D.kirchhoff v))⁻¹ *ᵥ p)

theorem rigid_shear (o a x : X) (i : Six) :
    synth (fun j => rigid o j x) (shear a.ofLp 1 i) = rigid (o+a) i x := by
  rw [rigid_synth]
  rcases i with i | i <;> apply PiLp.ext <;> intro j <;>
    fin_cases i <;> fin_cases j <;>
    simp [shear, crossMatrix, rigid, cross, cross_apply, unitVec,
      EuclideanSpace.single, LinearMap.toMatrix'_apply, Pi.single_apply] <;> ring

theorem lift_shift {v w : Six → Flow} {o a : X}
    (hv : ∀ i, v i ∈ sol) (hw : ∀ i, w i ∈ sol)
    (av : ∀ i, agrees D.set (v i) (rigid o i))
    (aw : ∀ i, agrees D.set (w i) (rigid (o+a) i)) (i : Six) :
    D.kirchhoff w i = synth (D.kirchhoff v) (shear a.ofLp 1 i) := by
  refine D.potential_unique (D.lift_mem (hw i))
    (synth_mem (v := D.kirchhoff v) (fun j => D.lift_mem (hv j)) _) (D.lift_agrees (aw i)) ?_
  simpa only [rigid_shear] using
    synth_agrees (v := D.kirchhoff v) (f := rigid o) (fun j => D.lift_agrees (av j))
      (shear a.ofLp 1 i)

theorem origin_shift {v w : Six → Flow} {o a : X} {u : Flow}
    (hu : u ∈ D.potential) (ρ : ℝ)
    (hv : ∀ i, v i ∈ sol) (hw : ∀ i, w i ∈ sol)
    (av : ∀ i, agrees D.set (v i) (rigid o i))
    (aw : ∀ i, agrees D.set (w i) (rigid (o+a) i))
    (I L : Axis → ℝ) (hp : moments ρ v u = Sum.elim I L) :
    let M := tensor ρ (D.kirchhoff v)
    let M' := tensor ρ (D.kirchhoff w)
    let S := shear a.ofLp 1
    moments ρ w u = Sum.elim I (L - a.ofLp ⨯₃ I) ∧
    M' = S * M * Sᵀ ∧ form M' (moments ρ w u) = form M (moments ρ v u) := by
  obtain ⟨h₁,h₂,h₃⟩ := change_shear ρ a.ofLp 1 _ _ (D.lift_shift hv hw av aw) u I L
  rw [D.impulse hu, D.impulse hu, hp, shear_mulVec_one] at h₁
  rw [one_smul] at h₃
  exact ⟨h₁,h₂,by rw [h₁,hp]; exact h₃⟩

end Region

end Vortex
end

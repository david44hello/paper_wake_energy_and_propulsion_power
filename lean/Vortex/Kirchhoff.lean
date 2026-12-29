-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Fields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Region
variable (D : Region)

theorem lift_mem {v : Flow} (hv : v ∈ sol) : D.lift v ∈ D.potential :=
  ⟨sol.sub_mem hv (D.outer.starProjection_apply_mem v).1,
    D.outer.sub_starProjection_mem_orthogonal v⟩

theorem lift_agrees {v : Flow} {f : X → X} (hv : agrees D.set v f) :
    agrees D.set (D.lift v) f := by
  have hz : agrees D.set (D.outer.starProjection v) 0 := (D.outer.starProjection_apply_mem v).2
  unfold lift
  filter_upwards [hz, hv, Lp.coeFn_sub v (D.outer.starProjection v)] with x hx he hs h
  rw [hs]
  simp [he h, hx h]

theorem potential_unique {u v : Flow} {f : X → X}
    (hu : u ∈ D.potential) (hv : v ∈ D.potential)
    (hfu : agrees D.set u f) (hfv : agrees D.set v f) : u = v := by
  have ha : u - v ∈ D.outer := ⟨sol.sub_mem hu.1 hv.1, agrees_sub hfu hfv⟩
  have hb : u - v ∈ D.outerᗮ := D.outerᗮ.sub_mem hu.2 hv.2
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal ha hb))

theorem lift_inner {u : Flow} (hu : u ∈ D.potential) (v : Flow) :
    ⟪D.lift v, u⟫_ℝ = ⟪v,u⟫_ℝ := by
  rw [lift, inner_sub_left, Submodule.inner_right_of_mem_orthogonal
    (D.outer.starProjection_apply_mem v) hu.2, sub_zero]

theorem potential_mono {D E : Region} (hle : D.set ⊆ E.set) :
    D.potential ≤ E.potential := by
  have h : E.outer ≤ D.outer := by
    intro u hu
    have hz : agrees E.set u 0 := hu.2
    refine ⟨hu.1, ?_⟩
    change agrees D.set u 0
    filter_upwards [hz] with x he hx
    exact he (hle hx)
  exact fun _ hu => ⟨hu.1, Submodule.orthogonal_le h hu.2⟩

variable {ι : Type*}

theorem impulse {u : Flow} (hu : u ∈ D.potential) (v : ι → Flow) (ρ : ℝ) :
    moments ρ (D.kirchhoff v) u = moments ρ v u := by
  ext i
  exact congrArg (ρ * ·) (D.lift_inner hu (v i))

/-- Any two solenoidal extensions of the same interior modes have the same
Neumann lift. In particular this permits one common cutoff on nested sets. -/
theorem independent_extension {v w : ι → Flow} {f : ι → X → X}
    (hv : ∀ i, v i ∈ sol) (hw : ∀ i, w i ∈ sol)
    (av : ∀ i, agrees D.set (v i) (f i)) (aw : ∀ i, agrees D.set (w i) (f i)) :
    D.kirchhoff v = D.kirchhoff w :=
  funext fun i => D.potential_unique (D.lift_mem (hv i)) (D.lift_mem (hw i))
    (D.lift_agrees (av i)) (D.lift_agrees (aw i))

theorem virtual_mono [Fintype ι] {D E : Region} (hle : D.set ⊆ E.set)
    {ρ : ℝ} (hρ : 0 < ρ) {v : ι → Flow} (hv : ∀ i, v i ∈ sol) :
    (tensor ρ (E.kirchhoff v) - tensor ρ (D.kirchhoff v)).PosSemidef := by
  refine tensor_mono hρ fun i => ?_
  have h := D.lift_mem (hv i)
  exact (E.impulse (potential_mono hle h) v ρ).trans (D.impulse h v ρ).symm

variable [Fintype ι] [DecidableEq ι]

/-- The minimizing field realizes every prescribed moment. In the potential
class the impulse is computed with the unprojected compact tests. -/
theorem energy_law {v : ι → Flow} {ρ : ℝ} (hρ : 0 < ρ)
    (hv : ∀ i, v i ∈ sol) (hi : LinearIndependent ℝ (D.kirchhoff v)) (p : ι → ℝ) :
    let M := tensor ρ (D.kirchhoff v)
    let u₀ := leastField ρ (D.kirchhoff v) p
    M.PosDef ∧ u₀ ∈ D.potential ∧ moments ρ v u₀ = p ∧ kinetic ρ u₀ = form M p / 2 ∧
      ∀ u ∈ D.potential, moments ρ v u = p →
        form M p / 2 ≤ kinetic ρ u ∧ (kinetic ρ u = form M p / 2 ↔ u = u₀) := by
  have hM := tensor_pos hρ hi
  have hs : leastField ρ (D.kirchhoff v) p ∈ D.potential :=
    synth_mem (v := D.kirchhoff v) (fun i => D.lift_mem (hv i)) _
  refine ⟨hM, hs, (D.impulse hs v ρ).symm.trans (moments_least hM p), ?_, ?_⟩
  · dsimp only [kinetic]
    linarith only [least_cost hM p]
  · intro u hu hp
    obtain ⟨hl,he⟩ := minimum hρ hM ((D.impulse hu v ρ).trans hp)
    dsimp only [kinetic]
    exact ⟨by linarith only [hl], by rw [← he]; constructor <;> intro hh <;> linarith only [hh]⟩

end Region

end Vortex
end

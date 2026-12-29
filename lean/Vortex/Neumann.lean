-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.ImpulseLaw

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open scoped ContDiff
namespace Region

variable {D : Region}

theorem no_periods (hex : D.ExteriorExact) (hd : D.ExteriorDensity) : D.NoPeriods := by
  intro u hu
  obtain ⟨φ, hφ⟩ := hex u hu
  have h1 : gradients ⊔ vanish D.setᶜ ≤ D.outerᗮ := by
    refine sup_le ?_ ?_
    · exact (Submodule.le_orthogonal_orthogonal gradients).trans
        (Submodule.orthogonal_le (show D.outer ≤ gradientsᗮ from inf_le_left))
    · exact fun _ h => (Submodule.mem_orthogonal _ _).mpr
        (fun _ hw => disjoint_inner hw.2 h)
  exact (Submodule.topologicalClosure_minimal _ h1 D.outer.isClosed_orthogonal) (hd u φ hφ)

theorem grad_mem {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (grad f) 2 volume := by
  have hcont : Continuous (grad f) := by
    have hd := hf.continuous_fderiv (by simp)
    unfold grad
    fun_prop
  apply hcont.memLp_of_hasCompactSupport
  refine hc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  by_contra h
  apply hx
  apply PiLp.ext
  intro i
  simp [grad, fderiv_of_notMem_tsupport ℝ h]

/-- In a bounded domain, global smooth gradients annihilate the confined
solenoidal subspace even if the scalar has no decay. -/
theorem gradients_inside (D : Region) : D.InteriorGradients := by
  intro v f hv hf
  obtain ⟨η⟩ := D.has_cutoff
  have hd := η.smooth.mul hf
  have hs : HasCompactSupport (η.value * f) := η.compact.mul_right
  let g := (grad_mem hd hs).toLp _
  have hrep : ⇑g =ᵐ[volume] grad (η.value * f) := MemLp.coeFn_toLp _
  have hg : g ∈ gradients := Submodule.subset_span ⟨_, hd, hs, hrep⟩
  have ha : agrees D.set g (grad f) := by
    filter_upwards [hrep] with x hx h
    have he : η.value * f =ᶠ[𝓝 x] f := by
      filter_upwards [η.near x (subset_closure h)] with y hy
      simp [hy]
    rw [hx, grad, grad, he.fderiv_eq]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro w hw
  have hz := disjoint_inner (agrees_sub hv ha) hw.2
  rwa [inner_sub_left, Submodule.inner_right_of_mem_orthogonal hg hw.1, sub_zero] at hz

theorem neumann {u : Flow} {f : X → X} {φ : X → ℝ}
    (hn : volume (frontier D.set) = 0)
    (hu : u ∈ sol) (ha : agrees D.set u f) (he : D.PotentialOn u φ) :
    D.Matched f φ := by
  intro ψ hd hc
  let g := (grad_mem hd hc).toLp _
  have hg : ⇑g =ᵐ[volume] grad ψ := MemLp.coeFn_toLp _
  have hgm : g ∈ gradients := Submodule.subset_span ⟨_,hd,hc,hg⟩
  have hzero := Submodule.inner_left_of_mem_orthogonal hgm hu
  rw [L2.inner_def, ← integral_add_compl D.isOpen.measurableSet
    (L2.integrable_inner (𝕜 := ℝ) u g)] at hzero
  have hi : (∫ x in D.set, ⟪u x, g x⟫_ℝ) = ∫ x in D.set, ⟪f x, grad ψ x⟫_ℝ := by
    apply integral_congr_ae
    apply (ae_restrict_iff' D.isOpen.measurableSet).mpr
    filter_upwards [ha, hg] with x hm hx h
    rw [hm h, hx]
  have ho : (∫ x in D.setᶜ, ⟪u x, g x⟫_ℝ) = ∫ x in D.setᶜ, ⟪grad φ x, grad ψ x⟫_ℝ := by
    apply integral_congr_ae
    apply (ae_restrict_iff' D.isOpen.measurableSet.compl).mpr
    have hn' : ∀ᵐ x ∂volume, x ∉ frontier D.set := by simpa [ae_iff] using hn
    filter_upwards [he.2.2, hg, hn'] with x hm hx hb h
    have hcl : x ∉ closure D.set := fun h' => hb ⟨h',fun hh => h (interior_subset hh)⟩
    rw [hm hcl, hx]
  rw [hi,ho] at hzero
  linarith

theorem neumann_lift (hc : DivCurl) (hex : D.ExteriorExact)
    (hn : volume (frontier D.set) = 0) (η : Cutoff D) (o : X) (i : Six) :
    ∃ φ : X → ℝ, D.PotentialOn (D.kirchhoff (η.tests o) i) φ ∧
      D.Matched (Rigid.rigid o i) φ := by
  have h := D.lift_mem (η.test_sol hc o i)
  obtain ⟨φ,hφ⟩ := hex _ (D.potential_admissible hc h)
  exact ⟨φ,hφ,neumann hn h.1 (D.lift_agrees (η.test_agrees o i)) hφ⟩

end Region

def unitBall : Region := ⟨Metric.ball 0 1, Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self one_pos⟩, Metric.isBounded_ball⟩

/-- On the unit ball, all nonzero targets are realized with strictly
positive energy under the indicated classical inputs. -/
theorem ball_realization (hc : DivCurl) (hex : unitBall.ExteriorExact)
    (hd : unitBall.ExteriorDensity) :
    ∃ η : Cutoff unitBall, ∀ p : Six → ℝ, p ≠ 0 →
      ∃ u ∈ admissible unitBall.set, η.impulse 0 1 u = p ∧
        0 < kinetic 1 u ∧ kinetic 1 u = form (η.virtual 0 1) p / 2 := by
  obtain ⟨η⟩ := unitBall.has_cutoff
  refine ⟨η, fun p hp => ?_⟩
  obtain ⟨_,_,hm,hi,he,_⟩ := η.theorem_one hc (Region.no_periods hex hd) 0 one_pos p
  refine ⟨_,hm,hi,?_,he⟩
  rw [he]
  have h := (η.positive 0 one_pos).inv.dotProduct_mulVec_pos hp
  rw [star_trivial] at h
  exact half_pos h

end Vortex
end

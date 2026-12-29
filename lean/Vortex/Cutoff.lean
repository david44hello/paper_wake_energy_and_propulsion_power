-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Modes

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open CurlTests Rigid
open scoped ContDiff

namespace Region

theorem has_cutoff (D : Region) : Nonempty (Cutoff D) := by
  obtain ⟨r,hr,hs⟩ := D.bounded.closure.subset_ball_lt 0 (0:X)
  let η : ContDiffBump (0:X) := ⟨r, r+1, hr, by linarith⟩
  exact ⟨⟨η, η.contDiff, η.hasCompactSupport,
    fun x hx => η.eventuallyEq_one_of_mem_ball (hs hx)⟩⟩

end Region

namespace Cutoff
variable {D : Region} (η : Cutoff D)

theorem test_rep (o : X) (i : Six) :
    ⇑(η.tests o i) =ᵐ[volume] curl (vectorPotential η.value o i) :=
  MemLp.coeFn_toLp _

theorem test_sol (hc : DivCurl) (o : X) (i : Six) : η.tests o i ∈ sol :=
  hc _ (potential_smooth η.smooth o i) (potential_compact η.compact o i) _ (η.test_rep o i)

theorem test_agrees (o : X) (i : Six) : agrees D.set (η.tests o i) (rigid o i) := by
  filter_upwards [η.test_rep o i] with x he hx
  rw [he]
  rcases i with i | i
  · exact cut_linear η.value o (unitVec i) x (η.near x (subset_closure hx))
  · exact cut_angular η.value o (unitVec i) x (η.near x (subset_closure hx))

theorem impulse_eq (o : X) (ρ : ℝ) (u : Flow) :
    η.impulse o ρ u = moments ρ (η.tests o) u := by
  ext i
  unfold impulse moments
  rw [real_inner_comm, L2.inner_def]
  apply congrArg (ρ * ·)
  apply integral_congr_ae
  filter_upwards [η.test_rep o i] with x hx
  rw [hx]

theorem cutoff_independent (ζ : Cutoff D) (o : X) (ρ : ℝ) {u : Flow}
    (hu : u ∈ admissible D.set) : η.impulse o ρ u = ζ.impulse o ρ u := by
  rw [impulse_eq, impulse_eq]
  ext i
  have hex : η.tests o i - ζ.tests o i ∈ exteriorTests D.set := by
    apply Submodule.subset_span
    let f := vectorPotential η.value o i
    let g := vectorPotential ζ.value o i
    have hf : ContDiff ℝ ∞ f := potential_smooth η.smooth o i
    have hg : ContDiff ℝ ∞ g := potential_smooth ζ.smooth o i
    refine ⟨f-g, hf.sub hg, (potential_compact η.compact o i).sub
      (potential_compact ζ.compact o i), ?_, ?_⟩
    · intro x ht hx
      have hz : ∀ᶠ y in 𝓝 x, (f-g) y = 0 := by
        filter_upwards [η.near x hx, ζ.near x hx] with y he hζ
        rcases i with i | i <;> simp [f, g, vectorPotential, he, hζ]
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp ht
        {y | (f-g) y = 0} hz
      exact hy' hy
    · filter_upwards [η.test_rep o i, ζ.test_rep o i, Lp.coeFn_sub (η.tests o i) (ζ.tests o i)]
        with x hx hy hs
      rw [hs, Pi.sub_apply, hx, hy]
      change curl f x - curl g x = _
      rw [curl, curl, curl, fderiv_sub (hf.differentiable (by simp) x)
        (hg.differentiable (by simp) x), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (map_sub (crossB (unitVec j)) _ _).symm
  have he := Submodule.inner_right_of_mem_orthogonal hex hu.2
  rw [inner_sub_left, sub_eq_zero] at he
  exact congrArg (ρ * ·) he

end Cutoff

end Vortex
end

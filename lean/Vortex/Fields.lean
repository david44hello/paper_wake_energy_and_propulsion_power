-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Projection

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

theorem confined_mono {Ω Λ : Set X} (h : Ω ⊆ Λ) : confined Ω ≤ confined Λ := by
  intro u hu
  refine ⟨hu.1, ?_⟩
  have hz : agrees Ωᶜ u 0 := hu.2
  change agrees Λᶜ u 0
  filter_upwards [hz] with x hx he
  exact hx (Set.compl_subset_compl.mpr h he)

theorem sq_integral (v : Flow) : ‖v‖^2 = ∫ x, ‖v x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem agree_moments {ι : Type*} {Ω : Set X} {u : Flow} {v w : ι → Flow}
    (hu : u ∈ confined Ω) (he : ∀ i, v i - w i ∈ vanish Ω) (c : ℝ) :
    moments c v u = moments c w u := by
  ext i
  have h := disjoint_inner (he i) hu.2
  rw [inner_sub_left, sub_eq_zero] at h
  exact congrArg (c * ·) h

theorem agrees_sub {Ω : Set X} {u v : Flow} {f : X → X}
    (hu : agrees Ω u f) (hv : agrees Ω v f) : u - v ∈ vanish Ω := by
  change agrees Ω (u-v) 0
  filter_upwards [hu, hv, Lp.coeFn_sub u v] with x h k hx he
  rw [hx]
  simp [h he, k he]

theorem synth_agrees {ι : Type*} [Fintype ι] {Ω : Set X} {v : ι → Flow}
    {f : ι → X → X} (hv : ∀ i, agrees Ω (v i) (f i)) (q : ι → ℝ) :
    agrees Ω (synth v q) (fun x => synth (fun i => f i x) q) := by
  have hall : ∀ᵐ x ∂volume, ∀ i, x ∈ Ω → v i x = f i x :=
    ae_all_iff.mpr hv
  have hs : ∀ᵐ x ∂volume, ∀ i, (q i • v i : Flow) x = q i • v i x :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul (q i) (v i)
  unfold synth
  filter_upwards [hall, hs, Lp.coeFn_finsetSum Finset.univ (fun i => q i • v i)]
    with x he hq hu hx
  rw [hu, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (hq i).trans (congrArg (q i • ·) (he i hx))

end Vortex
end

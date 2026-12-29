-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Pairing

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Metric
namespace SphereTest
open MeasureCurl
variable {R : ℝ}

theorem outer_half (hR : 0 < R) (x : X) (hx : R ≤ ‖x‖) :
    weight R x / 2 = R^3 / (2*‖x‖^3) := by
  rcases hx.eq_or_lt with h|h
  · rw [weight, ite_eq_left h.ge, ← h]
    field_simp
  · rw [weight, ite_eq_right (not_le.mpr h)]
    ring

theorem smooth_half (R : ℝ) (o : X) :
    ContDiffOn ℝ 1 (fun x => R^3 / (2*‖x-o‖^3)) {o}ᶜ := by
  have he : ContDiffOn ℝ 1 (fun x : X => x-o) ({o} : Set X)ᶜ :=
    (contDiff_id.sub contDiff_const).contDiffOn
  have hp : ∀ x ∈ ({o} : Set X)ᶜ, x-o ≠ 0 := fun _ hx => sub_ne_zero.mpr hx
  exact contDiffOn_const.div (contDiffOn_const.mul ((he.norm ℝ hp).pow 3))
    fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr (hp x hx)))

theorem split_A (hR : 0 < R) (b o : X) :
    SplitSmooth o R (fun x => A R b (x-o)) := by
  have hs : ContDiff ℝ 1 (fun x : X => cross b (x-o)) :=
    (CurlTests.crossB b).contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨(continuous_A hR b).comp (continuous_id.sub continuous_const),
    ⟨fun x => (1/2:ℝ) • cross b (x-o), (contDiff_const (c := (1/2:ℝ))).smul hs, ?_⟩,
    ⟨_, (smooth_half R o).smul hs.contDiffOn, ?_⟩⟩
  · intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    simp [A,weight,hx]
  · intro x hx
    have h : R ≤ ‖x-o‖ := by simpa [mem_ball,dist_eq_norm] using hx
    change A R b (x-o) = (R^3/(2*‖x-o‖^3)) • cross b (x-o)
    rw [A, outer_half hR _ h]

theorem split_patched (hR : 0 < R) (b o : X) :
    SplitSmooth o R (fun x => patched R b (x-o)) := by
  have hs : ContDiff ℝ 1 (fun x : X => ⟪b,x-o⟫_ℝ) :=
    contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  refine ⟨(continuous_patched hR b).comp (continuous_id.sub continuous_const),
    ⟨fun x => -(1/2:ℝ) * ⟪b,x-o⟫_ℝ, contDiff_const.mul hs, ?_⟩,
    ⟨_, (smooth_half R o).neg.mul hs.contDiffOn, ?_⟩⟩
  · intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    simp [patched,weight,hx]
  · intro x hx
    have h : R ≤ ‖x-o‖ := by simpa [mem_ball,dist_eq_norm] using hx
    simp only [patched, outer_half hR _ h]

theorem curl_rep (hR : 0 < R) (b o : X) :
    (fun x => sheet R b (x-o)) =ᵐ[volume] curl (fun x => A R b (x-o)) := by
  filter_upwards [off_sphere o hR] with x h
  rw [← curl_A hR b h, curl, curl, fderiv_comp_sub]

theorem grad_rep (hR : 0 < R) (b o : X) :
    (fun x => sheet R b (x-o) - (ball o R).indicator (fun _ => (3/2:ℝ) • b) x)
      =ᵐ[volume] grad (fun x => patched R b (x-o)) := by
  filter_upwards [off_sphere o hR] with x h
  have hi : (ball o R).indicator (fun _ => (3/2:ℝ) • b) x =
      (ball (0:X) R).indicator (fun _ => (3/2:ℝ) • b) (x-o) := by
    classical
    simp [Set.indicator_apply, mem_ball, dist_eq_norm]
  rw [hi,sheet_sub_indicator hR b h,grad,grad,fderiv_comp_sub]

theorem translated_mem {E : Type} [NormedAddCommGroup E] {f : X → E}
    (hf : MemLp f 2 volume) (o : X) :
    MemLp (fun x => f (x-o)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_sub_right volume o)

/-- The sheet pairs with every solenoidal field via a ball integral. -/
theorem volume_pair (hd : ScalarDensity) (hR : 0 < R) (b o : X)
    (hp : MemLp (patched R b) 2 volume) {u v : Flow}
    (hu : u ∈ sol) (hv : ⇑v =ᵐ[volume] fun x => sheet R b (x-o)) :
    ⟪u,v⟫_ℝ = 3/2 * ⟪b,∫ x in ball o R, u x⟫_ℝ := by
  let w : Flow := indicatorConstLp 2 measurableSet_ball measure_ball_lt_top.ne ((3/2:ℝ) • b)
    (s := ball o R)
  have hw : ⇑w =ᵐ[volume] (ball o R).indicator (fun _ => (3/2:ℝ) • b) :=
    indicatorConstLp_coeFn
  have hg : v - w ∈ gradients.topologicalClosure := by
    apply hd o R hR _ (split_patched hR b o) (translated_mem hp o)
    filter_upwards [grad_rep hR b o,hv,hw,Lp.coeFn_sub v w] with x he hx hy hs
    rw [hs,Pi.sub_apply,hx,hy,he]
  have hu' : u ∈ gradients.topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure]
    exact hu
  have he := Submodule.inner_left_of_mem_orthogonal hg hu'
  rw [inner_sub_right,sub_eq_zero] at he
  rw [he, real_inner_comm]
  unfold w
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral, real_inner_smul_left]

end SphereTest

end Vortex
end

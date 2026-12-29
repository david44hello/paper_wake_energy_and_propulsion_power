-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.SwirlProfile
public import Vortex.CurlIBP
public import Vortex.ACmeasure

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open HillTotals Metric MeasureCurl
namespace SwirlProfile

variable {D : Region} (η : Cutoff D) {R ρ μ : ℝ} {o : X}

def speed (R ρ : ℝ) (L x : X) := (105/(16*π*ρ*R^7)) • Swirl.t R L x

theorem smooth_speed (R ρ : ℝ) (L : X) : ContDiff ℝ 1 (speed R ρ L) := by
  unfold speed Swirl.t
  have h : ContDiff ℝ 1 (Swirl.V L) := (CurlTests.crossB L).contDiff
  exact (contDiff_const (c := 105/(16*π*ρ*R^7))).smul
    (((contDiff_const (c := R^2)).sub (contDiff_norm_sq ℝ)).smul h)

theorem speed_div (R ρ : ℝ) (L x : X) : Swirl.div (speed R ρ L) x = 0 := by
  change Swirl.div ((105/(16*π*ρ*R^7)) • Swirl.t R L) x = 0
  unfold Swirl.div
  rw [fderiv_const_smul_field]
  change (∑ i : Axis, (105/(16*π*ρ*R^7)) * (fderiv ℝ (Swirl.t R L) x (unitVec i)) i) = 0
  rw [← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (Swirl.div_t R L x)

theorem speed_zero (R ρ : ℝ) (L x : X) (hx : ‖x‖ = R) : speed R ρ L x = 0 := by
  rw [speed, Swirl.t_eq_zero_of_norm_eq _ _ hx, smul_zero]

theorem speed_curl (R ρ : ℝ) (L x : X) :
    curl (speed R ρ L) x = (175/(8*π*ρ*R^7)) • Swirl.q R L x := by
  let c := 105/(16*π*ρ*R^7)
  have h : curl (speed R ρ L) x = c • Swirl.curl (Swirl.t R L) x := by
    change curl (c • Swirl.t R L) x = c • curl (Swirl.t R L) x
    rw [curl, fderiv_const_smul_field, curl, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (CurlTests.crossB (unitVec i)) c _
  rw [h, Swirl.curl_t, smul_smul, mul_comm c, Poly.swirl_curl_coeff]

theorem split_speed (hr : 0 < R) (ρ : ℝ) (o L : X) :
    SplitSmooth o R (extension R ρ o L) := by
  obtain ⟨_,h⟩ := lipschitz hr o L ρ
  refine ⟨h.continuous,
    ⟨fun x => speed R ρ L (x-o), (smooth_speed R ρ L).comp
      (contDiff_id.sub contDiff_const), ?_⟩, ⟨fun _ => 0,contDiffOn_const,?_⟩⟩
  · intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rcases hx.eq_or_lt with h|h
    · change extension R ρ o L x = speed R ρ L (x-o)
      rw [speed_zero _ _ _ _ h,extension, Set.indicator_of_notMem]
      simp [mem_ball,dist_eq_norm,h]
    · exact Set.indicator_of_mem (show x ∈ ball o R from
        mem_ball.mpr (by rwa [dist_eq_norm])) _
  · intro x hx
    exact Set.indicator_of_notMem hx _

theorem curl_extension (hr : 0 < R) (ρ : ℝ) (o L : X) :
    curl (extension R ρ o L) =ᵐ[volume] (ball o R).indicator (swirlVorticity R ρ o L) := by
  filter_upwards [off_sphere o hr] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · have hx' : x ∈ ball o R := mem_ball.mpr (by rwa [dist_eq_norm])
    have he : extension R ρ o L =ᶠ[𝓝 x] fun y => speed R ρ L (y-o) :=
      eventually_of_mem (isOpen_ball.mem_nhds hx') fun y hy => Set.indicator_of_mem hy _
    rw [Set.indicator_of_mem hx',curl,he.fderiv_eq,fderiv_comp_sub]
    exact speed_curl R ρ L (x-o)
  · have hx' : x ∈ (closedBall o R)ᶜ := by simpa [mem_closedBall,dist_eq_norm] using h
    have he : extension R ρ o L =ᶠ[𝓝 x] fun _ => 0 :=
      eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx')
        fun _ hy => Set.indicator_of_notMem (Set.compl_subset_compl.mpr ball_subset_closedBall hy) _
    rw [Set.indicator_of_notMem (Set.compl_subset_compl.mpr ball_subset_closedBall hx'),
      curl,he.fderiv_eq]
    simp [cross]

theorem swirl_realized (he : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hd : CompactDensity) (ρ : ℝ) (L : X) :
    ∃ u : Flow, ⇑u =ᵐ[volume] extension R ρ o L ∧
      HasVorticity u (vorticity η R ρ o L.ofLp) ∧
      Approximable (extension R ρ o L) (vorticity η R ρ o L.ofLp) := by
  have hf := split_speed hr ρ o L
  have hc : HasCompactSupport (extension R ρ o L) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o R)
    intro x hx
    by_contra h
    exact hx (Set.indicator_of_notMem (fun he => h (ball_subset_closedBall he)) _)
  let u : Flow := (hf.continuous.memLp_of_hasCompactSupport hc).toLp _
  have hu : ⇑u =ᵐ[volume] extension R ρ o L := MemLp.coeFn_toLp _
  have hv : ⇑(vorticity η R ρ o L.ofLp) =ᵐ[volume] curl (extension R ρ o L) :=
    (rep η he hg L.ofLp ρ).trans (curl_extension hr ρ o L).symm
  have ha := hd _ _ hr _ hf hc _ hv
  have hs := hg (speed R ρ L) (smooth_speed R ρ L) (speed_div R ρ L)
    (fun x hx => by rw [speed_zero _ _ _ _ hx,inner_zero_left]) u hu
  exact ⟨u,hu,CurlIBP.weak hu ha hs,ha⟩

end SwirlProfile

end Vortex
end

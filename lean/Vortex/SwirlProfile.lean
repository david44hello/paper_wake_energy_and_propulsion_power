-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.HillTotals

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Metric HillTotals
namespace SwirlProfile

def spin (ρ : ℝ) (R : ℝ) (L : Axis → ℝ) (v : Axis → Flow) :=
  (175/(8*π*ρ*R^7)) • synth v L

theorem sum_q (L : Axis → ℝ) (R : ℝ) (x : X) :
    synth (fun i => Swirl.q R (unitVec i) x) L =
      Swirl.q R (WithLp.toLp 2 L) x := by
  let F : X →ₗ[ℝ] X := {
    toFun := fun b => Swirl.q R b x
    map_add' := by
      intro b c
      simp only [Swirl.q, inner_add_left, add_smul, smul_add]
      abel
    map_smul' := by
      intro r b
      simp only [Swirl.q, RingHom.id_apply, real_inner_smul_left, smul_add, smul_smul]
      simp only [mul_comm, mul_left_comm] }
  change (∑ i, L i • F (unitVec i)) = F (WithLp.toLp 2 L)
  rw [← basic_synth, synth, map_sum]
  simp only [map_smul]

variable {D : Region} (η : Cutoff D) {R ρ : ℝ} {o : X}

def qFamily (o : X) (j : Axis) : Flow := project D.inside (η.modeTests o) (.inr j)
def vorticity (R ρ : ℝ) (o : X) (L : Axis → ℝ) := spin ρ R L (qFamily η o)

theorem rep (he : D.set = ball o R) (hg : Region.BallGreen o R) (L : Axis → ℝ) (ρ : ℝ) :
    ⇑(vorticity η R ρ o L) =ᵐ[volume]
      (ball o R).indicator (swirlVorticity R ρ o (WithLp.toLp 2 L)) := by
  have hv (j : Axis) : agrees (ball o R) (qFamily η o j)
      (fun x => Swirl.q R (unitVec j) (x-o)) := by
    filter_upwards [η.ball_q he hg j] with x hx h
    exact hx.trans (Set.indicator_of_mem h _)
  have hh := synth_agrees hv L
  have hs : synth (qFamily η o) L ∈ D.inside := synth_mem
    (v := qFamily η o) (fun j => proj_mem _ _ _) _
  have hz : agrees (ball o R)ᶜ (synth (qFamily η o) L) 0 := by
    rw [← he]; exact hs.2
  let c := 175/(8*π*ρ*R^7)
  filter_upwards [hh,hz,Lp.coeFn_smul c (synth (qFamily η o) L)] with x hx hy hc
  change (c • synth (qFamily η o) L : Flow) x = _
  rw [hc, Pi.smul_apply]
  by_cases h : x ∈ ball o R
  · rw [Set.indicator_of_mem h, hx h, sum_q]
    rfl
  · rw [Set.indicator_of_notMem h, hy h, Pi.zero_apply, smul_zero]

theorem decomposition (he : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hρ : 0 < ρ) (I L : Axis → ℝ) :
    synth (project D.inside (η.modeTests o))
      (Sum.elim ((15/(4*π*ρ*R^5)) • I) ((175/(8*π*ρ*R^7)) • L)) =
    (2/ρ) • D.optimum (η.rotations o) I + vorticity η R ρ o L := by
  rw [η.ball_optimum he hr hg, smul_smul,
    show 2/ρ * (8*π*R^5/15)⁻¹ = 15/(4*π*ρ*R^5) by field_simp; norm_num]
  rw [synth,Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, η.ball_rot he hg,
    vorticity, spin, synth, qFamily, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem lipschitz (hr : 0 < R) (o L : X) (ρ : ℝ) :
    ∃ K : NNReal, LipschitzWith K ((ball o R).indicator (swirlVelocity R ρ o L)) := by
  have he : (ball o R).indicator (swirlVelocity R ρ o L) =
      fun x => (105/(16*π*ρ*R^7)) • ((ball (0:X) R).indicator (Swirl.t R L)) (x-o) := by
    classical
    ext x
    simp only [Set.indicator_apply, mem_ball, dist_eq_norm, sub_zero, swirlVelocity]
    split <;> simp
  rw [he]
  let c := 105 / (16 * π * ρ * R ^ 7)
  refine ⟨Real.toNNReal (‖c‖ * (3 * R^2 * ‖L‖)), LipschitzWith.of_dist_le' fun x y => ?_⟩
  rw [dist_eq_norm, ← smul_sub, norm_smul, dist_eq_norm, mul_assoc ‖c‖]
  have h := Swirl.norm_indicator_t_sub_le hr L (x-o) (y-o)
  rw [sub_sub_sub_cancel_right] at h
  exact mul_le_mul_of_nonneg_left h (norm_nonneg c)

theorem add {u₁ u₂ w₁ w₂ : Flow} (h₁ : HasVorticity u₁ w₁)
    (h₂ : HasVorticity u₂ w₂) : HasVorticity (u₁+u₂) (w₁+w₂) := by
  refine ⟨sol.add_mem h₁.1 h₂.1, ?_⟩
  intro f hf hc
  let g := (hf.continuous.memLp_of_hasCompactSupport (p := 2)
    (μ := (volume : Measure X)) hc).toLp f
  let k := (curl_mem hf hc).toLp _
  have eg : ⇑g =ᵐ[volume] f := MemLp.coeFn_toLp _
  have ek : ⇑k =ᵐ[volume] curl f := MemLp.coeFn_toLp _
  have hu (u : Flow) : (∫ x, ⟪u x, curl f x⟫_ℝ) = ⟪u,k⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (ek.symm.mono fun x he => by simp [he])
  have hw (w : Flow) : (∫ x, ⟪w x, f x⟫_ℝ) = ⟪w,g⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (eg.symm.mono fun x he => by simp [he])
  rw [hu,hw,inner_add_left,inner_add_left,← hu,← hu,h₁.2 _ hf hc,h₂.2 _ hf hc,hw,hw]

end SwirlProfile

end Vortex
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Fields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Rigid

set_option autoImplicit false

variable {Ω : Set X}

theorem rigid_synth (o x : X) (q : Six → ℝ) :
    synth (fun i => rigid o i x) q =
      WithLp.toLp 2 (q ∘ Sum.inl) + cross (WithLp.toLp 2 (q ∘ Sum.inr)) (x - o) := by
  have hu (c : Axis → ℝ) : (∑ i, c i • unitVec i) = WithLp.toLp 2 c := by
    rw [Fin.sum_univ_three]
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, unitVec, EuclideanSpace.single,
      PiLp.single_apply]
    fin_cases i <;> simp
  let L : X →ₗ[ℝ] X := (crossProduct.flip (x - o).ofLp).withLpMap 2
  rw [synth, Fintype.sum_sum_type]
  change (∑ i : Axis, (q ∘ Sum.inl) i • unitVec i) +
      (∑ i : Axis, (q ∘ Sum.inr) i • L (unitVec i)) =
      WithLp.toLp 2 (q ∘ Sum.inl) + L (WithLp.toLp 2 (q ∘ Sum.inr))
  rw [hu (q ∘ Sum.inl), ← hu (q ∘ Sum.inr), map_sum]
  simp only [map_smul]

theorem rigid_zero (hΩ : IsOpen Ω) (hn : Ω.Nonempty) (o : X) (q : Six → ℝ)
    (h : ∀ x ∈ Ω, synth (fun i => rigid o i x) q = 0) : q = 0 := by
  let a : X := WithLp.toLp 2 (q ∘ Sum.inl)
  let L : X →ₗ[ℝ] X := (crossProduct (q ∘ Sum.inr)).withLpMap 2
  have he (y : X) (hy : y ∈ Ω) : a + L (y - o) = 0 :=
    (rigid_synth o y q).symm.trans (h y hy)
  obtain ⟨x, hx⟩ := hn
  have hL (y : X) : L y = 0 := by
    have hc : Continuous (fun t : ℝ => x + t • y) := by fun_prop
    have hm : ∀ᶠ t : ℝ in 𝓝 0, x + t • y ∈ Ω :=
      (hc.tendsto' 0 x (by simp)).eventually_mem (hΩ.mem_nhds hx)
    obtain ⟨δ, hδ, hy⟩ := hm.exists_gt
    have hz := he (x + δ • y) hy
    rw [add_sub_right_comm, map_add, map_smul, ← add_assoc, he x hx, zero_add] at hz
    exact (smul_eq_zero_iff_right hδ.ne').mp hz
  have ha := he x hx
  rw [hL, add_zero] at ha
  funext i
  rcases i with j | j
  · change a j = 0
    simp only [ha, PiLp.zero_apply]
  · have hu (i k : Axis) : crossProduct (q ∘ Sum.inr) (unitVec i).ofLp k = 0 := by
      change (L (unitVec i)) k = 0
      simp only [hL, PiLp.zero_apply]
    have h₀ := hu 1 2
    have h₁ := hu 2 0
    have h₂ := hu 0 1
    simp [cross_apply, unitVec, EuclideanSpace.single] at h₀ h₁ h₂
    fin_cases j <;> assumption

theorem independent (hΩ : IsOpen Ω) (hn : Ω.Nonempty) (o : X) (v : Six → Flow)
    (hv : ∀ i, agrees Ω (v i) (rigid o i)) : LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro q h i
  change synth v q = 0 at h
  have hq := synth_agrees hv q
  rw [h] at hq
  have ha : (fun x => synth (fun j => rigid o j x) q) =ᵐ[volume.restrict Ω]
      (fun _ => (0 : X)) := by
    apply (ae_restrict_iff' hΩ.measurableSet).2
    filter_upwards [hq, Lp.coeFn_zero X 2 (volume : Measure X)] with x he hz hx
    exact (he hx).symm.trans hz
  have hc : Continuous (fun x => synth (fun j => rigid o j x) q) := by
    simp_rw [rigid_synth]
    let L : X →ₗ[ℝ] X := (crossProduct (q ∘ Sum.inr)).withLpMap 2
    change Continuous (fun x : X => WithLp.toLp 2 (q ∘ Sum.inl) + L (x - o))
    exact continuous_const.add
      (L.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have he := Measure.eqOn_open_of_ae_eq ha hΩ hc.continuousOn continuous_const.continuousOn
  exact congrFun (rigid_zero hΩ hn o q (fun _ hx => he hx)) i

end Vortex.Rigid
end

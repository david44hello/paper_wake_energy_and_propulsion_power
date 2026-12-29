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

variable {D : Region} {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem harmonic_kernel {P : Flow →ₗ[ℝ] (κ → ℝ)} (h : D.ExactPeriods P)
    {u : Flow} (hu : u ∈ D.harmonic) (hp : P u = 0) : u = 0 := by
  have he := (h u).mpr ⟨hu.1, hp⟩
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hu.2 he.2)

theorem periods_synth {P : Flow →ₗ[ℝ] (κ → ℝ)} {e : κ → Flow}
    (he : ∀ k, P (e k) = Pi.single k 1) (a : κ → ℝ) : P (synth e a) = a := by
  ext j
  simp [synth, map_sum, he, Finset.sum_apply, Pi.single_apply]

/-- Subtract the potential lift from period representatives. The exterior
harmonic remainder has the original periods and zero interior velocity. -/
theorem harmonic_basis {P : Flow →ₗ[ℝ] (κ → ℝ)} (h : D.ExactPeriods P)
    (b : κ → Flow) (hb : ∀ k, b k ∈ admissible D.set)
    (hp : ∀ k, P (b k) = Pi.single k 1) :
    let e := fun k => D.outer.starProjection (b k)
    (∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1) ∧
    (∀ u ∈ D.harmonic, synth e (P u) = u) ∧
    LinearIndependent ℝ e ∧ (gram ℝ e).PosDef ∧
    Module.finrank ℝ D.harmonic = Fintype.card κ ∧
    ∀ f : κ → Flow, (∀ k, f k ∈ D.harmonic ∧ P (f k) = Pi.single k 1) → f = e := by
  let e := fun k => D.outer.starProjection (b k)
  have he (k : κ) : e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1 := by
    have hl := (h _).mp (D.lift_mem (hb k).1)
    have hk : e k = b k - D.lift (b k) := (sub_sub_cancel _ _).symm
    constructor
    · refine ⟨?_, D.outer.starProjection_apply_mem _⟩
      rw [hk]
      exact (admissible D.set).sub_mem (hb k) hl.1
    · rw [hk, map_sub, hl.2, sub_zero, hp]
  have right := periods_synth (P := P) (e := e) (fun k => (he k).2)
  have hmem (a : κ → ℝ) : synth e a ∈ D.harmonic := synth_mem (fun k => (he k).1) a
  have left (u : Flow) (hu : u ∈ D.harmonic) : synth e (P u) = u := by
    apply sub_eq_zero.mp
    exact harmonic_kernel h (D.harmonic.sub_mem (hmem _) hu) (by rw [map_sub, right, sub_self])
  have hli : LinearIndependent ℝ e := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    change synth e a = 0 at ha
    have hz := right a
    rw [ha, map_zero] at hz
    exact congrFun hz.symm i
  refine ⟨he, left, hli, posDef_gram_of_linearIndependent hli, ?_, ?_⟩
  · let L := P.comp D.harmonic.subtype
    have hi : Function.Injective L := by
      intro u v huv
      apply Subtype.ext
      change P u.val = P v.val at huv
      exact (left _ u.property).symm.trans ((congrArg (synth e) huv).trans (left _ v.property))
    have hs : Function.Surjective L := fun a => ⟨⟨synth e a, hmem a⟩, right a⟩
    simpa using (LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq
  · intro f hf
    funext k
    apply sub_eq_zero.mp
    exact harmonic_kernel h (D.harmonic.sub_mem (hf k).1 (he k).1)
      (by rw [map_sub, (hf k).2, (he k).2, sub_self])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] in
theorem coupling_action (ρ : ℝ) (v : ι → Flow) (e : κ → Flow) (a : κ → ℝ) :
    moments ρ v (synth e a) = coupling ρ v e *ᵥ a := by
  ext i
  simp only [moments, synth, inner_sum, real_inner_smul_right, mulVec, dotProduct,
    coupling, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq κ] in
theorem inductance_cost (ρ : ℝ) (e : κ → Flow) (a : κ → ℝ) :
    kinetic ρ (synth e a) = ρ / 2 * (a ⬝ᵥ (gram ℝ e *ᵥ a)) := by
  have he := tensor_pairing 1 e a a
  simp only [tensor, one_smul, one_mul, real_inner_self_eq_norm_sq] at he
  rw [he, kinetic]

/-- The circulation-constrained minimum with both constraints recovered. -/
theorem hodge_law {P : Flow →ₗ[ℝ] (κ → ℝ)} (h : D.ExactPeriods P)
    {e : κ → Flow} (he : ∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1)
    {ρ : ℝ} (hρ : 0 < ρ) {v : ι → Flow} (hv : ∀ i, v i ∈ sol)
    (hi : LinearIndependent ℝ (D.kirchhoff v)) (p : ι → ℝ) (a : κ → ℝ) :
    let d := p - coupling ρ v e *ᵥ a
    let u₀ := synth e a + leastField ρ (D.kirchhoff v) d
    let bound := ρ/2 * (a ⬝ᵥ (gram ℝ e *ᵥ a)) + form (tensor ρ (D.kirchhoff v)) d / 2
    u₀ ∈ admissible D.set ∧ P u₀ = a ∧ moments ρ v u₀ = p ∧ kinetic ρ u₀ = bound ∧
    ∀ u ∈ admissible D.set, P u = a → moments ρ v u = p →
      bound ≤ kinetic ρ u ∧ (kinetic ρ u = bound ↔ u = u₀) := by
  let d := p - coupling ρ v e *ᵥ a
  let u₁ := leastField ρ (D.kirchhoff v) d
  obtain ⟨_, hm, hp, hc, hmin⟩ := D.energy_law hρ hv hi d
  have ha : synth e a ∈ D.harmonic := synth_mem (fun k => (he k).1) a
  have pa := periods_synth (P := P) (e := e) (fun k => (he k).2) a
  have hm' := (h _).mp hm
  have split (w : Flow) (hw : w ∈ D.potential) :
      kinetic ρ (synth e a + w) = ρ/2 * (a ⬝ᵥ (gram ℝ e *ᵥ a)) + kinetic ρ w := by
    rw [← inductance_cost, kinetic, kinetic, kinetic, norm_add_sq_real,
      Submodule.inner_right_of_mem_orthogonal ha.2 hw.2]
    ring
  refine ⟨(admissible D.set).add_mem ha.1 hm'.1, ?_, ?_, ?_, ?_⟩
  · rw [map_add, pa, hm'.2, add_zero]
  · have add (u w : Flow) : moments ρ v (u+w) = moments ρ v u + moments ρ v w := by
      ext i
      simp [moments, inner_add_right, mul_add]
    rw [add, coupling_action, hp]
    exact add_sub_cancel _ _
  · rw [split _ hm, hc]
  · intro u hu hpu hmu
    have hw := (h (u - synth e a)).mpr ⟨(admissible D.set).sub_mem hu ha.1,
      by rw [map_sub, hpu, pa, sub_self]⟩
    have hd : moments ρ v (u - synth e a) = d := by
      have sub (u w : Flow) : moments ρ v (u-w) = moments ρ v u - moments ρ v w := by
        ext i
        simp [moments, inner_sub_right, mul_sub]
      rw [sub, coupling_action, hmu]
    obtain ⟨ineq,eq⟩ := hmin _ hw hd
    have hs := split _ hw
    rw [add_sub_cancel] at hs
    rw [hs, add_le_add_iff_left, add_right_inj, eq, sub_eq_iff_eq_add', and_iff_right ineq]

end Region

end Vortex
end

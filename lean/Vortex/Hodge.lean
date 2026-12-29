-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Periods
public import Vortex.Covariance

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Region

variable {D : Region} {κ : Type} [Fintype κ] [DecidableEq κ]
    {P : Flow →ₗ[ℝ] (κ → ℝ)}

def rebase (e : κ → Flow) (A : Matrix κ κ ℝ) (i : κ) := synth e (A⁻¹ᵀ i)

theorem rebase_sum (e : κ → Flow) (A : Matrix κ κ ℝ) (a : κ → ℝ) :
    synth (rebase e A) a = synth e (A⁻¹ *ᵥ a) := by
  simp only [synth, rebase, Finset.smul_sum, smul_smul, transpose_apply, mulVec, dotProduct,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem change_basis (e : κ → Flow) (A : Matrix κ κ ℝ) (hA : IsUnit A)
    (a : κ → ℝ) {ι : Type*} (ρ : ℝ) (v : ι → Flow) :
    let f := rebase e A
    synth f (A *ᵥ a) = synth e a ∧
    gram ℝ f = A⁻¹ᵀ * gram ℝ e * A⁻¹ ∧
    (A *ᵥ a) ⬝ᵥ (gram ℝ f *ᵥ (A *ᵥ a)) = a ⬝ᵥ (gram ℝ e *ᵥ a) ∧
    coupling ρ v f *ᵥ (A *ᵥ a) = coupling ρ v e *ᵥ a := by
  let := hA.invertible
  have he : synth (rebase e A) (A *ᵥ a) = synth e a := by
    rw [rebase_sum, mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec]
  have pair (f : κ → Flow) (x y : κ → ℝ) :
      x ⬝ᵥ (gram ℝ f *ᵥ y) = ⟪synth f x, synth f y⟫_ℝ := by
    simpa [tensor] using tensor_pairing 1 f x y
  refine ⟨he, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_mul_apply, pair]
    rfl
  · rw [pair, pair, he]
  · rw [← coupling_action, ← coupling_action, he]

theorem origin_terms (a : Axis → ℝ) (ρ : ℝ) (v w : Six → Flow)
    (htrans : ∀ i, D.kirchhoff w i = synth (D.kirchhoff v) (Covariance.shear a 1 i))
    (P : Flow →ₗ[ℝ] (κ → ℝ)) (hex : D.ExactPeriods P)
    (e : κ → Flow) (he : ∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1)
    (u : Flow) (hu : u ∈ admissible D.set) :
    let impulse := fun t => moments ρ t u - coupling ρ t e *ᵥ P u
    impulse w = Covariance.shear a 1 *ᵥ impulse v ∧
    form (tensor ρ (D.kirchhoff w)) (impulse w) =
    form (tensor ρ (D.kirchhoff v)) (impulse v) := by
  have hh : synth e (P u) ∈ D.harmonic := synth_mem (fun k => (he k).1) _
  have hr := (hex (u - synth e (P u))).mpr ⟨(admissible D.set).sub_mem hu hh.1,
    by rw [map_sub, periods_synth (e := e) (fun k => (he k).2), sub_self]⟩
  have hm (t : Six → Flow) :
      moments ρ t u - coupling ρ t e *ᵥ P u =
      moments ρ (D.kirchhoff t) (u - synth e (P u)) := by
    rw [D.impulse hr, ← coupling_action]
    ext i
    simp [moments, inner_sub_right, mul_sub]
  have ch := Covariance.change ρ _ (Covariance.shear_isUnit a 1) _ _ htrans
    (u - synth e (P u)) (moments ρ (D.kirchhoff v) (u - synth e (P u)))
  dsimp only
  rw [hm w, hm v, ch.1]
  exact ⟨rfl, ch.2.2⟩

end Region

end Vortex
end

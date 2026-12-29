-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Star.Real
public import Vortex.Definitions
public import Vortex.Imports

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Fintype ι] [DecidableEq ι] in
theorem tensor_pos {c : ℝ} {v : ι → H} (hc : 0 < c) (hv : LinearIndependent ℝ v) :
    (tensor c v).PosDef :=
  (posDef_gram_of_linearIndependent hv).smul hc

omit [DecidableEq ι] in
theorem duality (c : ℝ) (v : ι → H) (q : ι → ℝ) (u : H) :
    q ⬝ᵥ moments c v u = c * ⟪synth v q, u⟫_ℝ := by
  simp only [synth, moments, dotProduct, sum_inner, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
theorem moments_synth (c : ℝ) (v : ι → H) (q : ι → ℝ) :
    moments c v (synth v q) = tensor c v *ᵥ q := by
  ext i
  simp only [moments, synth, tensor, mulVec, dotProduct, inner_sum, real_inner_smul_right,
    Matrix.smul_apply, gram_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
theorem tensor_pairing (c : ℝ) (v : ι → H) (q r : ι → ℝ) :
    q ⬝ᵥ (tensor c v *ᵥ r) = c * ⟪synth v q, synth v r⟫_ℝ := by
  rw [← moments_synth, duality]

theorem moments_least {c : ℝ} {v : ι → H} (h : (tensor c v).PosDef) (p : ι → ℝ) :
    moments c v (leastField c v p) = p := by
  let := h.isUnit.invertible
  rw [leastField, moments_synth, mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec]

theorem pairing_least {c : ℝ} {v : ι → H} {p : ι → ℝ} {u : H}
    (hu : moments c v u = p) : c * ⟪leastField c v p, u⟫_ℝ = form (tensor c v) p := by
  rw [leastField, ← duality, hu, dotProduct_comm, form]

theorem least_cost {c : ℝ} {v : ι → H} (h : (tensor c v).PosDef) (p : ι → ℝ) :
    c * ‖leastField c v p‖ ^ 2 = form (tensor c v) p := by
  rw [← real_inner_self_eq_norm_sq]
  exact pairing_least (moments_least h p)

/-- Exact excess cost for every field with the prescribed moments. -/
theorem cost_split {c : ℝ} {v : ι → H} {p : ι → ℝ} {u : H}
    (h : (tensor c v).PosDef) (hu : moments c v u = p) :
    c * ‖u‖ ^ 2 = form (tensor c v) p + c * ‖u - leastField c v p‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm _ u]
  linarith only [pairing_least hu, least_cost h p]

theorem minimum {c : ℝ} {v : ι → H} {p : ι → ℝ} {u : H}
    (hc : 0 < c) (h : (tensor c v).PosDef) (hu : moments c v u = p) :
    form (tensor c v) p ≤ c * ‖u‖ ^ 2 ∧
    (c * ‖u‖ ^ 2 = form (tensor c v) p ↔ u = leastField c v p) := by
  rw [cost_split h hu]
  exact ⟨le_add_of_nonneg_right (by positivity), by simp [hc.ne', sub_eq_zero]⟩

omit [DecidableEq ι] in
theorem synth_mem {S : Submodule ℝ H} {v : ι → H} (hv : ∀ i, v i ∈ S) (q : ι → ℝ) :
    synth v q ∈ S := S.sum_mem fun i _ => S.smul_mem _ (hv i)

omit [DecidableEq ι] in
/-- Inclusion of admissible fields with the same moments implies Loewner monotonicity. -/
theorem tensor_mono {c : ℝ} (hc : 0 < c) {v w : ι → H}
    (h : ∀ i, moments c w (v i) = moments c v (v i)) :
    (tensor c w - tensor c v).PosSemidef := by
  have hw : (tensor c w).IsHermitian := ((posSemidef_gram ℝ w).smul hc.le).1
  have hv : (tensor c v).IsHermitian := ((posSemidef_gram ℝ v).smul hc.le).1
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hw.sub hv) fun q => ?_
  have heq : c * ⟪synth w q, synth v q⟫_ℝ = c * ⟪synth v q, synth v q⟫_ℝ := by
    have expand (f : ι → H) :
        c * ⟪synth f q, synth v q⟫_ℝ = ∑ i, q i * (q ⬝ᵥ moments c f (v i)) := by
      simp only [duality]
      generalize synth f q = t
      simp only [synth, inner_sum, real_inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [expand w, expand v]
    simp_rw [h]
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, tensor_pairing, tensor_pairing,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [real_inner_self_eq_norm_sq] at heq
  have hpos := mul_nonneg hc.le (sq_nonneg ‖synth w q - synth v q‖)
  rw [norm_sub_sq_real] at hpos
  linarith only [heq, hpos]

end Vortex
end

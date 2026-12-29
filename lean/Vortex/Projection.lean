-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Minimum

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

variable {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {S T : Submodule ℝ H} [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    {c : ℝ} {v w : ι → H}

omit [Fintype ι] in
theorem proj_mem (S : Submodule ℝ H) [S.HasOrthogonalProjection] (v : ι → H) (i : ι) :
    project S v i ∈ S := S.starProjection_apply_mem _

omit [Fintype ι] in
theorem proj_moments {u : H} (hu : u ∈ S) (c : ℝ) (v : ι → H) :
    moments c (project S v) u = moments c v u := by
  ext i
  have he := S.starProjection_inner_eq_zero (v i) u hu
  rw [inner_sub_left] at he
  exact congrArg (c * ·) (sub_eq_zero.mp he).symm

theorem synth_project (S : Submodule ℝ H) [S.HasOrthogonalProjection] (v : ι → H)
    (q : ι → ℝ) : synth (project S v) q = S.starProjection (synth v q) := by
  simp [synth, project, map_sum]

theorem proj_independent
    (inj : ∀ q, synth v q ∈ Sᗮ → q = 0) : LinearIndependent ℝ (project S v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro q h i
  change synth (project S v) q = 0 at h
  rw [synth_project] at h
  have hn := S.sub_starProjection_mem_orthogonal (synth v q)
  rw [h, sub_zero] at hn
  exact congrFun (inj q hn) i

omit [Fintype ι] in
theorem subtract_gram (S : Submodule ℝ H) [S.HasOrthogonalProjection] (v : ι → H) :
    gram ℝ (project S v) = gram ℝ v - gram ℝ (dropped S v) := by
  ext i j
  have h (i j : ι) : ⟪dropped S v i, project S v j⟫_ℝ = 0 :=
    S.starProjection_inner_eq_zero (v i) _ (proj_mem S v j)
  have h' : ⟪project S v i, dropped S v j⟫_ℝ = 0 := by rw [real_inner_comm, h]
  simp only [gram_apply, Matrix.sub_apply]
  have split (k : ι) : v k = project S v k + dropped S v k := by
    unfold dropped
    abel
  conv => rhs; lhs; rw [split i, split j]
  rw [inner_add_left, inner_add_right, inner_add_right, h', h]
  ring

omit [Fintype ι] in
theorem gram_le_rigid (S : Submodule ℝ H) [S.HasOrthogonalProjection] (v : ι → H) :
    (gram ℝ v - gram ℝ (project S v)).PosSemidef := by
  rw [subtract_gram S v, sub_sub_cancel]
  exact posSemidef_gram ℝ _

theorem no_loss_iff (S : Submodule ℝ H) [S.HasOrthogonalProjection] (v : ι → H)
    (q : ι → ℝ) :
    q ⬝ᵥ (gram ℝ (project S v) *ᵥ q) = q ⬝ᵥ (gram ℝ v *ᵥ q) ↔ synth v q ∈ S := by
  have eq (f : ι → H) : q ⬝ᵥ (gram ℝ f *ᵥ q) = ‖synth f q‖ ^ 2 := by
    simpa [tensor, real_inner_self_eq_norm_sq] using tensor_pairing 1 f q q
  have hd : synth (dropped S v) q = synth v q - synth (project S v) q := by
    simp [synth, dropped, smul_sub, Finset.sum_sub_distrib]
  rw [subtract_gram S, Matrix.sub_mulVec, dotProduct_sub, eq (dropped S v), hd,
    synth_project, sub_eq_self]
  simp [sub_eq_zero, eq_comm (a := synth v q), Submodule.starProjection_eq_self_iff]

theorem proj_mono (hc : 0 < c) (hST : S ≤ T)
    (hsame : ∀ u ∈ S, moments c v u = moments c w u) :
    (tensor c (project T w) - tensor c (project S v)).PosSemidef := by
  refine tensor_mono hc fun i => ?_
  have hi := proj_mem S v i
  rw [proj_moments (hST hi), proj_moments hi, hsame _ hi]

variable [DecidableEq ι]

/-- Sharp inequality, exact equality criterion and a feasible solution at every target. -/
theorem projected_minimum (hc : 0 < c) (inj : ∀ q, synth v q ∈ Sᗮ → q = 0)
    (p : ι → ℝ) :
    let f := project S v
    let M := tensor c f
    let u₀ := leastField c f p
    M.PosDef ∧ u₀ ∈ S ∧ moments c v u₀ = p ∧ c * ‖u₀‖^2 = form M p ∧
    ∀ u ∈ S, moments c v u = p →
      form M p ≤ c * ‖u‖^2 ∧ (c * ‖u‖^2 = form M p ↔ u = u₀) := by
  have h := tensor_pos hc (proj_independent inj)
  have hmem : leastField c (project S v) p ∈ S := synth_mem (proj_mem S v) _
  refine ⟨h, hmem, (proj_moments hmem c v).symm.trans (moments_least h p), least_cost h p, ?_⟩
  exact fun u hu hp => minimum hc h ((proj_moments hu c v).trans hp)

theorem form_smul (M : Matrix ι ι ℝ) (p : ι → ℝ) (r : ℝ) :
    form M (r • p) = r^2 * form M p := by
  rw [form, form, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

end Vortex
end

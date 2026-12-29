-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Geometry
public import Wake.Poincare

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-! ### Reflections and the Poincaré inequality -/

theorem norm_grad (f : X → ℝ) (x : X) : ‖grad f x‖ = ‖fderiv ℝ f x‖ := by
  have h : fderiv ℝ f x = InnerProductSpace.toDual ℝ X (grad f x) := by
    ext v; rw [InnerProductSpace.toDual_apply_apply, grad_inner]
  rw [h, LinearIsometryEquiv.norm_map]

/-- Change the sign of one coordinate. -/
def flip (i : Fin 3) : X ≃ₗᵢ[ℝ] X :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flip_apply (i j : Fin 3) (x : X) : flip i x j = if j = i then -x j else x j := by
  simp only [flip, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> rfl

theorem HasPoincare.isometry {G : Set X} (h : HasPoincare G) (e : X ≃ₗᵢ[ℝ] X) :
    HasPoincare (e ⁻¹' G) := by
  obtain ⟨C, hC, hP⟩ := h
  have hmp : MeasurePreserving e (volume : Measure X) volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨C, hC, fun f hf => ?_⟩
  obtain ⟨c, hc⟩ := hP (f ∘ e.symm) (hf.comp e.symm.contDiff)
  refine ⟨c, ?_⟩
  have e1 := hmp.setIntegral_preimage_emb hemb (fun x => ((f ∘ e.symm) x - c) ^ 2) G
  have e2 := hmp.setIntegral_preimage_emb hemb (fun x => ‖grad (f ∘ e.symm) x‖ ^ 2) G
  rw [← e1, ← e2] at hc
  have h2 (x : X) : ‖grad (f ∘ e.symm) (e x)‖ = ‖grad f x‖ := by
    rw [norm_grad, norm_grad]
    have hd : fderiv ℝ (f ∘ e.symm) (e x) = (fderiv ℝ f x).comp
        (e.symm : X →L[ℝ] X) := by
      have h3 := (hf.differentiable (by simp) (e.symm (e x))).hasFDerivAt.comp (e x)
        (e.symm : X ≃L[ℝ] X).hasFDerivAt
      rw [LinearIsometryEquiv.symm_apply_apply] at h3
      exact h3.fderiv
    rw [hd]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e.symm
  simpa [h2] using hc

theorem HasPoincare.translate {G : Set X} (h : HasPoincare G) (a : ℝ) :
    HasPoincare (shift a ⁻¹' G) := by
  obtain ⟨C, hC, hP⟩ := h
  refine ⟨C, hC, fun f hf => ?_⟩
  obtain ⟨c, hc⟩ := hP (fun x => f (shift (-a) x)) (hf.comp (shift_contDiff (-a)))
  refine ⟨c, ?_⟩
  have e1 := setIntegral_shift a (fun x => (f (shift (-a) x) - c) ^ 2) G
  have e2 := setIntegral_shift a (fun x => ‖grad (fun x => f (shift (-a) x)) x‖ ^ 2) G
  rw [← e1, ← e2] at hc
  simpa only [shift_neg_shift, grad_comp_shift] using hc

theorem LocalCone.isometry {D : Set X} (h : LocalCone D) (e : X ≃ₗᵢ[ℝ] X) :
    LocalCone (e ⁻¹' D) := by
  intro p hp
  have hp' : e p ∈ frontier D := by
    have := e.toHomeomorph.preimage_frontier D
    rw [show (e ⁻¹' D) = e.toHomeomorph ⁻¹' D from rfl, ← this] at hp
    exact hp
  obtain ⟨d, r, δ, ε, hr, hδ, hε, hc⟩ := h _ hp'
  refine ⟨e.symm d, r, δ, ε, hr, hδ, hε, ?_⟩
  rintro y ⟨hy, hyb⟩ t ht z hz
  have hy' : e y ∈ closure D := by
    have := e.toHomeomorph.preimage_closure D
    rw [show (e ⁻¹' D) = e.toHomeomorph ⁻¹' D from rfl, ← this] at hy
    exact hy
  change e (y + t • z) ∈ D
  rw [map_add, map_smul]
  refine hc _ ⟨hy', ?_⟩ t ht _ ?_
  · rw [Metric.mem_ball, e.dist_map]; exact hyb
  · rw [Metric.mem_ball, ← e.symm.dist_map, e.symm_apply_apply]; exact hz

theorem poincare_end {D : Set X} (ho : IsOpen D) (hc : IsConnected D) (hl : LocalCone D)
    {l A : ℝ} (hl0 : 0 < l) (hA : 0 < A)
    (hfar : ∀ x : X, A / 2 < ‖x‖ → (x ∈ D ↔ x 0 < l)) :
    HasPoincare (D ∩ Metric.ball 0 A) :=
  poincare_wirtinger (ho.inter Metric.isOpen_ball)
    (Metric.isBounded_ball.subset Set.inter_subset_right) (connected_inter_ball hc hl0 hA hfar)
    (hl.inter_ball ho hl0 hA hfar)

theorem Hull.left_poincare {H : Hull} (hH : H.Regular) (A₀ : ℝ) : ∃ A : ℝ, A₀ < A ∧
    HasPoincare (H.leftExterior ∩ Metric.ball 0 A) := by
  obtain ⟨A, hA, h⟩ := H.left_far
  refine ⟨2 * A + |A₀| + 1, by linarith [le_abs_self A₀, abs_nonneg A₀], ?_⟩
  exact poincare_end H.left_open hH.left_connected hH.left_boundary.localCone H.length_pos
    (by positivity) fun x hx => h x (by linarith [abs_nonneg A₀])

theorem Hull.right_poincare {H : Hull} (hH : H.Regular) (A₀ : ℝ) : ∃ A : ℝ, A₀ < A ∧
    HasPoincare (H.rightExterior ∩ Metric.ball 0 A) := by
  obtain ⟨A, hA, h⟩ := H.right_far
  refine ⟨2 * A + |A₀| + 1, by linarith [le_abs_self A₀, abs_nonneg A₀], ?_⟩
  have hpre : IsConnected (flip 0 ⁻¹' H.rightExterior) := by
    have := (flip 0).toHomeomorph.isConnected_preimage.2 hH.right_connected
    exact this
  have h1 := poincare_end (H.right_open.preimage (flip 0).continuous) hpre
    (hH.right_boundary.localCone.isometry (flip 0)) H.length_pos
    (A := 2 * A + |A₀| + 1) (by positivity) fun x hx => by
      rw [Set.mem_preimage, h _ (by
        rw [LinearIsometryEquiv.norm_map]; linarith [abs_nonneg A₀]), flip_apply, ite_eq_left rfl]
      constructor <;> intro h <;> linarith
  have h2 := h1.isometry (flip 0)
  have hinv (x : X) : flip 0 (flip 0 x) = x := by
    ext j; rw [flip_apply, flip_apply]; split_ifs <;> simp
  convert h2 using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, hinv, mem_ball_zero_iff,
    LinearIsometryEquiv.norm_map]

end Wake
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Strain
public import Vortex.SwirlingHill

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Strain

open CurlTests

abbrev ScalarL2 := Lp ℝ 2 (volume : Measure X)

theorem axisField_mem (i : Axis) (a : ScalarL2) :
    MemLp (fun x => a x • unitVec i) 2 volume := by
  have hc : Continuous (fun _ : X => unitVec i) := continuous_const
  apply (Lp.memLp a).norm.mono'
    ((Lp.aestronglyMeasurable a).smul hc.aestronglyMeasurable)
  filter_upwards with x
  change ‖a x • unitVec i‖ ≤ ‖a x‖
  simp [norm_smul, unitVec]

def axisField (i : Axis) (a : ScalarL2) : Flow :=
  (axisField_mem i a).toLp (fun x => a x • unitVec i)

theorem axisField_rep (i : Axis) (a : ScalarL2) :
    ⇑(axisField i a) =ᵐ[volume] fun x => a x • unitVec i :=
  (axisField_mem i a).coeFn_toLp

theorem axisField_isometry (i : Axis) : Isometry (axisField i) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (axisField i a) (axisField i b),
    Lp.coeFn_sub a b, axisField_rep i a, axisField_rep i b] with x hv hu ha hb
  simp only [hv, hu, Pi.sub_apply, ha, hb, ← sub_smul,
    real_inner_self_eq_norm_sq, norm_smul,
    show ‖unitVec i‖ = 1 by simp [unitVec], mul_one]

/-- The three antisymmetric differences of the gradient entries. -/
def tensorCurl (G : DerivTensor) : Flow :=
  axisField 0 (G 1 2 - G 2 1) +
  axisField 1 (G 2 0 - G 0 2) +
  axisField 2 (G 0 1 - G 1 0)

theorem curlL2_eq_tensorCurl {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    curlL2 hf hc = tensorCurl (gradientL2 hf hc) := by
  let D := gradientL2 hf hc
  have d (i j : Axis) : ⇑(D i j) =ᵐ[volume] derivEntry f i j :=
    (derivEntry_mem hf hc i j).coeFn_toLp
  have part (i j k : Axis) :
      ⇑(axisField i (D j k - D k j)) =ᵐ[volume]
        fun x => (derivEntry f j k x - derivEntry f k j x) • unitVec i := by
    filter_upwards [axisField_rep i (D j k - D k j), Lp.coeFn_sub (D j k) (D k j),
      d j k, d k j] with x h hs hj hk
    rw [h, hs, Pi.sub_apply, hj, hk]
  have add_rep {a b : Flow} {p q : X → X}
      (ha : ⇑a =ᵐ[volume] p) (hb : ⇑b =ᵐ[volume] q) :
      ⇑(a + b) =ᵐ[volume] p + q :=
    (Lp.coeFn_add a b).trans (ha.add hb)
  have h := add_rep (add_rep (part 0 1 2) (part 1 2 0)) (part 2 0 1)
  have hw : ⇑(curlL2 hf hc) =ᵐ[volume] curl f := (curl_mem hf hc).coeFn_toLp
  change curlL2 hf hc = tensorCurl D
  unfold tensorCurl
  apply Lp.ext
  filter_upwards [hw, h] with x hx hy
  rw [hx, hy]
  apply ext3 <;>
    simp +decide [derivEntry, curl, Fin.sum_univ_three, cross0, cross1,
      cross2, unit_coord, smul_eq_mul] <;> ring

theorem tendsto_curlL2 {f : ℕ → X → X} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hc : ∀ n, HasCompactSupport (f n)) {G : DerivTensor}
    (hG : ∀ i j, Tendsto (fun n => gradientL2 (hf n) (hc n) i j)
      atTop (𝓝 (G i j))) :
    Tendsto (fun n => curlL2 (hf n) (hc n)) atTop (𝓝 (tensorCurl G)) := by
  have part (i j k : Axis) :=
    ((axisField_isometry i).continuous.tendsto (G j k - G k j)).comp
      ((hG j k).sub (hG k j))
  simp_rw [curlL2_eq_tensorCurl]
  exact ((part 0 1 2).add (part 1 2 0)).add (part 2 0 1)

private theorem test_limit {v : ℕ → Flow} {u : Flow} {f : ℕ → X → X}
    (hv : Tendsto v atTop (𝓝 u)) (hf : ∀ n, ⇑(v n) =ᵐ[volume] f n)
    {g : X → X} (hg : MemLp g 2 volume) :
    Tendsto (fun n => ∫ x, ⟪f n x, g x⟫_ℝ) atTop
      (𝓝 (∫ x, ⟪u x, g x⟫_ℝ)) := by
  have pair (z : Flow) (p : X → X) (hz : ⇑z =ᵐ[volume] p) :
      ⟪z, hg.toLp g⟫_ℝ = ∫ x, ⟪p x, g x⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have ht : Tendsto (fun n => ⟪v n, hg.toLp g⟫_ℝ) atTop
      (𝓝 ⟪u, hg.toLp g⟫_ℝ) := hv.inner tendsto_const_nhds
  rw [pair u u EventuallyEq.rfl] at ht
  exact ht.congr' (Eventually.of_forall fun n => pair (v n) (f n) (hf n))

variable {u w : Flow} {G : DerivTensor}

/-- Integration by parts identifies the strong curl limit with the weak curl. -/
theorem VelocityGradient.vorticity_eq (h : VelocityGradient u G)
    (hw : HasVorticity u w) : w = tensorCurl G := by
  obtain ⟨f, hf, hc, _, hG, hu⟩ := h
  have hv (n : ℕ) : ⇑(velocityL2 (hf n) (hc n)) =ᵐ[volume] f n :=
    ((hf n).continuous.memLp_of_hasCompactSupport (hc n)).coeFn_toLp
  have he (n : ℕ) : ⇑(curlL2 (hf n) (hc n)) =ᵐ[volume] curl (f n) :=
    (curl_mem (hf n) (hc n)).coeFn_toLp
  apply hw.unique
  constructor
  · exact hw.1
  intro g hg hk
  exact tendsto_nhds_unique_of_eventuallyEq
    (test_limit hu hv (curl_mem hg hk))
    (test_limit (tendsto_curlL2 hf hc hG) he
      (hg.continuous.memLp_of_hasCompactSupport hk))
    (Eventually.of_forall fun n => CurlIBP.smooth (f n) g (hf n) (hc n) hg hk)

theorem VelocityGradient.approximable (h : VelocityGradient u G)
    (hw : HasVorticity u w) : Approximable w G := by
  rw [h.vorticity_eq hw]
  obtain ⟨f, hf, hc, hd, hG, _⟩ := h
  exact ⟨f, hf, hc, hd, hG, tendsto_curlL2 hf hc hG⟩

theorem VelocityGradient.norm_identity (h : VelocityGradient u G)
    (hw : HasVorticity u w) :
    2 * (∑ i, ∑ j, ‖symPart G i j‖ ^ 2) = ‖w‖ ^ 2 :=
  Strain.norm_identity (h.approximable hw)

theorem VelocityGradient.strainCost_eq_dissipation (h : VelocityGradient u G)
    (hw : HasVorticity u w) (μ : ℝ) :
    strainCost μ G = dissipation μ w :=
  Strain.strainCost_eq_dissipation μ (h.approximable hw)

/-- Whole-space H¹ regularity and density of smooth solenoidal fields. -/
def SobolevDensity : Prop :=
  ∀ u w : Flow, HasVorticity u w → ∃ G : DerivTensor, VelocityGradient u G

theorem SobolevDensity.exists_gradient (hs : SobolevDensity)
    (hw : HasVorticity u w) :
    ∃ G, VelocityGradient u G ∧ Approximable w G ∧
      ∀ μ : ℝ, strainCost μ G = dissipation μ w := by
  obtain ⟨G, h⟩ := hs u w hw
  have ha := h.approximable hw
  exact ⟨G, h, ha, fun μ => strainCost_eq_dissipation μ ha⟩

end Vortex.Strain
end

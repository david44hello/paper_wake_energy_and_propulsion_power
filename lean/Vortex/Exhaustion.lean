-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.MeasureCurl
public import Vortex.WakeSetup

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open scoped ContDiff
namespace MeasureCurl

variable {o : X} {R : ℝ} {v : Flow} {f : X → X}

/-- Error produced by differentiating the cutoff in the curl. -/
def errorField (η : X → ℝ) (f : X → X) (x : X) : X :=
  ∑ i : Axis, (fderiv ℝ η x (unitVec i)) • cross (unitVec i) (f x)

def totalCurl (η : X → ℝ) (f : X → X) (v : Flow) (x : X) :=
  η x • v x + errorField η f x

theorem product {η : X → ℝ} {x : X} (hη : DifferentiableAt ℝ η x)
    (hf : DifferentiableAt ℝ f x) :
    curl (fun y => η y • f y) x = η x • curl f x + errorField η f x := by
  have hd := hη.hasFDerivAt.smul hf.hasFDerivAt
  change curl (η • f) x = _
  rw [curl, hd.fderiv, curl, errorField, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change CurlTests.crossB (unitVec i)
    (η x • fderiv ℝ f x (unitVec i) + fderiv ℝ η x (unitVec i) • f x) = _
  rw [map_add, map_smul, map_smul]
  rfl

theorem off_sphere (o : X) {R : ℝ} (hr : 0 < R) :
    ∀ᵐ x ∂volume, ‖x-o‖ ≠ R := by
  rw [ae_iff]
  simpa only [not_not, Metric.sphere, dist_eq_norm] using
    Measure.addHaar_sphere_of_ne_zero (volume : Measure X) o hr.ne'

theorem total_rep (hr : 0 < R) (hf : SplitSmooth o R f)
    (hv : ⇑v =ᵐ[volume] curl f) {η : X → ℝ} (he : ContDiff ℝ ∞ η) :
    totalCurl η f v =ᵐ[volume] curl (fun x => η x • f x) := by
  filter_upwards [hv,off_sphere o hr] with x hx ho
  rw [product (he.differentiable (by simp) x) (split_diff hr hf ho), totalCurl, hx]

theorem total_bound {η : X → ℝ} {C : ℝ} (hη : ∀ x, |η x| ≤ 1)
    (hC : ∀ x, ‖fderiv ℝ η x‖ ≤ C) (f : X → X) (v : Flow) (x : X) :
    ‖totalCurl η f v x‖ ≤ ‖v x‖ + 3*C*‖f x‖ := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη _)
  · apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_sum (g := fun _ => C * ‖f x‖) ?_).trans_eq ?_
    · intro i _
      have hi : ‖unitVec i‖ = 1 := by simp [unitVec]
      have h₁ : ‖fderiv ℝ η x (unitVec i)‖ ≤ C :=
        ((fderiv ℝ η x).le_opNorm _).trans (by rw [hi,mul_one]; exact hC x)
      rw [norm_smul]
      exact mul_le_mul h₁ ((Wake.cross_bound _ _).trans_eq
        (by rw [hi,one_mul])) (norm_nonneg _) ((norm_nonneg _).trans h₁)
    · simp [Axis, mul_assoc]

theorem total_meas {η : X → ℝ} (he : ContDiff ℝ ∞ η) (hf : Continuous f) (v : Flow) :
    AEStronglyMeasurable (totalCurl η f v) volume := by
  have herr : Continuous (errorField η f) := by
    have hd := he.continuous_fderiv (by simp)
    unfold errorField
    simp only [← CurlTests.crossB_apply]
    fun_prop
  exact (he.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)).add
    herr.aestronglyMeasurable

theorem limit_curl (hr : 0 < R) (hf : SplitSmooth o R f)
    (hv : ⇑v =ᵐ[volume] curl f) {η : ℕ → X → ℝ}
    (hη : ∀ n, ContDiff ℝ ∞ (η n))
    (ht : ∀ x, ∀ᶠ n in atTop, η n =ᶠ[𝓝 x] fun _ => 1) :
    ∀ᵐ x ∂volume, ∀ᶠ n in atTop, totalCurl (η n) f v x = v x := by
  have hall := ae_all_iff.mpr (fun n => total_rep hr hf hv (hη n))
  filter_upwards [hall,hv] with x he hx
  filter_upwards [ht x] with n hn
  have heq : (fun y => η n y • f y) =ᶠ[𝓝 x] f := by
    filter_upwards [hn] with y hy
    simp [hy]
  rw [he n,hx,curl,curl,heq.fderiv_eq]

theorem approx_sol (ha : Approximable f v) : v ∈ sol := by
  obtain ⟨g,w,_,_,_,hg,_,hw⟩ := ha
  apply gradients.isClosed_orthogonal.mem_of_tendsto hw
  exact Eventually.of_forall fun n =>
    Solenoidal.div_curl _ (hg n).1 (hg n).2.1 _ (hg n).2.2.1

theorem exhaust (hd : CompactDensity) (hr : 0 < R) (hf : SplitSmooth o R f)
    (hf₂ : MemLp f 2 volume) (hv : ⇑v =ᵐ[volume] curl f) {C : ℝ} {η : ℕ → X → ℝ}
    (hη : ∀ n, ContDiff ℝ ∞ (η n) ∧ HasCompactSupport (η n) ∧
      (∀ x, |η n x| ≤ 1) ∧ ∀ x, ‖fderiv ℝ (η n) x‖ ≤ C)
    (ht : ∀ x, ∀ᶠ n in atTop, η n =ᶠ[𝓝 x] fun _ => 1) :
    ∃ w : ℕ → Flow, (∀ n, Approximable (fun x => η n x • f x) (w n)) ∧
      ∀ u : Flow, Tendsto (fun n => ⟪u,w n⟫_ℝ) atTop (𝓝 ⟪u,v⟫_ℝ) := by
  let B := fun x => ‖v x‖ + 3*C*‖f x‖
  have hB : MemLp B 2 volume := (Lp.memLp v).norm.add (hf₂.norm.const_mul (3*C))
  have hm (n : ℕ) := total_meas (hη n).1 hf.continuous v
  have he (n : ℕ) : ∀ x, ‖totalCurl (η n) f v x‖ ≤ B x :=
    total_bound (hη n).2.2.1 (hη n).2.2.2 f v
  let w := fun n => (hB.mono' (hm n) (ae_of_all _ (he n))).toLp _
  have hw (n : ℕ) : ⇑(w n) =ᵐ[volume] totalCurl (η n) f v := MemLp.coeFn_toLp _
  refine ⟨w, fun n => hd o R hr _ (split_mul hf (hη n).1) (hη n).2.1.smul_right _
    ((hw n).trans (total_rep hr hf hv (hη n).1)), ?_⟩
  intro u
  simp only [L2.inner_def]
  apply tendsto_integral_of_dominated_convergence _
    (fun n => (L2.integrable_inner (𝕜 := ℝ) u (w n)).aestronglyMeasurable)
    ((Lp.memLp u).norm.integrable_mul hB)
  · intro n
    filter_upwards [hw n] with x hx
    rw [Real.norm_eq_abs, hx]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (he n x) (norm_nonneg _))
  · filter_upwards [ae_all_iff.mpr hw,
      limit_curl hr hf hv (fun n => (hη n).1) ht] with x heq hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [hlim] with n hn
    simp [heq n, hn]

end MeasureCurl

end Vortex
end

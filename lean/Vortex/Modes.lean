-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.VirtualMass
public import Vortex.Dissipation
public import Vortex.CurlTests
public import Vortex.OriginGradient

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open CurlTests Rigid

def rot (o : X) (i : Axis) (x : X) := cross (unitVec i) (x-o)

def modes (o : X) : Six → X → X :=
  Sum.elim (rot o) (fun i x => cross (rot o i x) (x-o))

def profile (o a b : X) (x : X) :=
  cross a (x-o) + cross (cross b (x-o)) (x-o)

theorem profile_smooth (o a b : X) : ContDiff ℝ 1 (profile o a b) := by
  change ContDiff ℝ 1 (fun x : X => crossB a (x-o) + crossB (crossB b (x-o)) (x-o))
  fun_prop

theorem curl_profile (o a b x : X) :
    curl (profile o a b) x = (2:ℝ) • a + (3:ℝ) • cross b (x-o) := by
  have ha := (linear_deriv a o x).differentiableAt
  have hb : DifferentiableAt ℝ (fun y => cross (cross b (y-o)) (y-o)) x :=
    (crossB.hasFDerivAt_of_bilinear (linear_deriv b o x) (shift_deriv o x)).differentiableAt
  rw [← curl_linear a o x, ← curl_angular b o x]
  change curl ((fun y => cross a (y-o)) + (fun y => cross (cross b (y-o)) (y-o))) x = _
  rw [curl, fderiv_add ha hb, curl, curl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_add (crossB (unitVec i)) _ _

theorem basic_synth (q : Axis → ℝ) : synth unitVec q = WithLp.toLp 2 q := by
  apply PiLp.ext
  intro i
  simp [synth, Fin.sum_univ_three, unit_coord]
  fin_cases i <;> simp

theorem synth_rot (o x : X) (q : Axis → ℝ) :
    synth (fun i => rot o i x) q = cross (WithLp.toLp 2 q) (x-o) := by
  rw [← basic_synth]
  change (∑ i, q i • (crossB.flip (x-o)) (unitVec i)) =
    (crossB.flip (x-o)) (∑ i, q i • unitVec i)
  rw [map_sum]
  simp only [map_smul]

theorem synth_modes (o x : X) (q : Six → ℝ) :
    synth (fun i => modes o i x) q =
      profile o (WithLp.toLp 2 (q ∘ Sum.inl)) (WithLp.toLp 2 (q ∘ Sum.inr)) x := by
  rw [synth, Fintype.sum_sum_type]
  change synth (fun i => rot o i x) (q ∘ Sum.inl) +
    (∑ i : Axis, q (.inr i) • (crossB.flip (x-o)) (rot o i x)) = _
  rw [synth_rot]
  simp_rw [← map_smul]
  rw [← map_sum]
  have he := synth_rot o x (q ∘ Sum.inr)
  change _ + cross (synth (fun i => rot o i x) (q ∘ Sum.inr)) (x-o) = _
  rw [he]
  rfl

namespace Region
variable {D : Region} {o : X}

theorem modes_independent (hd : D.LocalExact) {v : Six → Flow}
    (hv : ∀ i, agrees D.set (v i) (modes o i)) :
    LinearIndependent ℝ (project D.inside v) := by
  apply proj_independent
  intro q hq
  have ha := synth_agrees hv q
  let a : X := WithLp.toLp 2 (q ∘ Sum.inl)
  let b : X := WithLp.toLp 2 (q ∘ Sum.inr)
  have hag : agrees D.set (synth v q) (profile o a b) := by
    simpa only [synth_modes] using ha
  have he := hd _ _ hag (profile_smooth o a b) hq
  let d := Sum.elim ((2:ℝ) • (q ∘ Sum.inl)) ((3:ℝ) • (q ∘ Sum.inr))
  have hz : d = 0 := by
    apply rigid_zero D.isOpen D.nonempty o d
    intro x hx
    rw [rigid_synth]
    have hx' := he x hx
    rw [curl_profile] at hx'
    change (2:ℝ) • a + crossB.flip (x-o) ((3:ℝ) • b) = 0
    rw [map_smul]
    exact hx'
  funext i
  rcases i with i | i
  · have hi : 2 * q (.inl i) = 0 := congrFun hz (.inl i)
    change q (.inl i) = 0
    linarith
  · have hi : 3 * q (.inr i) = 0 := congrFun hz (.inr i)
    change q (.inr i) = 0
    linarith

theorem rot_independent (hd : D.LocalExact) {v : Axis → Flow}
    (hv : ∀ i, agrees D.set (v i) (rot o i)) :
    LinearIndependent ℝ (project D.inside v) := by
  apply proj_independent
  intro q hq
  let a : X := WithLp.toLp 2 q
  have ha : agrees D.set (synth v q) (fun x => cross a (x-o)) := by
    simpa only [synth_rot] using synth_agrees hv q
  have hc : ContDiff ℝ 1 (fun x => cross a (x-o)) := by
    change ContDiff ℝ 1 (fun x => crossB a (x-o))
    fun_prop
  obtain ⟨x,hx⟩ := D.nonempty
  have hh := hd _ _ ha hc hq x hx
  rw [curl_linear] at hh
  have hzero := (smul_eq_zero_iff_right (by norm_num : (2:ℝ) ≠ 0)).mp hh
  exact congrArg (fun t : X => t.ofLp) hzero

end Region

end Vortex
end

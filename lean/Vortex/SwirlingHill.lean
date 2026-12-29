-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.SwirlFlow
public import Vortex.HillTotals

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

theorem HasVorticity.unique {u v w : Flow} (hv : HasVorticity u v)
    (hw : HasVorticity u w) : v = w := by
  have hl (t : Flow) := (Lp.memLp t).locallyIntegrable (by norm_num)
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq (hl v) (hl w)
  intro g hg hc
  apply ext_inner_left ℝ
  intro b
  rw [← integral_inner ((hl v).integrable_smul_left_of_hasCompactSupport hg.continuous hc),
    ← integral_inner ((hl w).integrable_smul_left_of_hasCompactSupport hg.continuous hc)]
  let f := fun x => g x • b
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hg.smul contDiff_const
  have hk : HasCompactSupport f := hc.smul_right (f' := fun _ => b)
  have h := (hv.2 f hf hk).symm.trans (hw.2 f hf hk)
  simpa only [f, real_inner_smul_right, real_inner_comm b] using h

namespace SwirlProfile
open HillTotals Metric MeasureCurl

variable {D : Region} (η : Cutoff D) {R ρ μ : ℝ} {o I L : X} {vH wH vS wS : Flow}

include η in
theorem ibp (hd : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hρ : 0 < ρ) (h : HillData R ρ o I vH wH)
    (ha : Approximable (extension R ρ o L) wS)
    (hv : ⇑vS =ᵐ[volume] extension R ρ o L) :
    ⟪vH,wS⟫_ℝ = ⟪wH,vS⟫_ℝ := by
  have hw : wH ∈ D.inside := by
    have hEq : wH = (2/ρ) • D.optimum (η.rotations o) I.ofLp :=
      Lp.ext (h.profile.trans (η.hill_rep hd hr hg hρ _).symm)
    rw [hEq]
    exact D.inside.smul_mem _ (synth_mem (proj_mem _ _) _)
  have hi : Integrable (fun x => ‖wH x‖) := by
    have h₁ : IntegrableOn wH (ball o R) :=
      integrableOn_Lp_of_measure_ne_top wH (by norm_num) measure_ball_lt_top.ne
    refine ((integrable_indicator_iff measurableSet_ball).mpr h₁.norm).congr ?_
    have hz : agrees (ball o R)ᶜ wH 0 := by rw [← hd]; exact hw.2
    filter_upwards [hz] with x hx
    by_cases he : x ∈ ball o R
    · simp [he]
    · simp [he,hx he]
  rw [test_pair (ACmeasure.isCurl h.curl hi) ha, ACmeasure.pairing_polar, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]

theorem regularity (hr : 0 < R) (h : HillData R ρ o I vH wH)
    (hv : ⇑vS =ᵐ[volume] extension R ρ o L) :
    ∃ (K : NNReal) (g : X → X), LipschitzWith K g ∧ ⇑(vH+vS) =ᵐ[volume] g := by
  obtain ⟨K,f,hf,he⟩ := h.regular
  obtain ⟨J,hg⟩ := lipschitz hr o L ρ
  exact ⟨K+J,_,hf.add hg,(Lp.coeFn_add vH vS).trans (he.add hv)⟩

/-- The optimizer with a prescribed pair of impulses is the sum of the
ordinary Hill velocity and the explicit compact swirl. -/
theorem optimizer (hd : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (he : D.LocalExact) (hb : D.Inversion) (hm : CompactDensity)
    (hρ : 0 < ρ) (hμ : 0 < μ) (h : HillData R ρ o I vH wH) (L : X) :
    let p := Sum.elim I.ofLp L.ofLp
    let B := 15*μ*(I.ofLp ⬝ᵥ I.ofLp)/(2*π*ρ^2*R^5) +
      525*μ*(L.ofLp ⬝ᵥ L.ofLp)/(8*π*ρ^2*R^7)
    ∃ vS : Flow, ⇑vS =ᵐ[volume] extension R ρ o L ∧
      ∃ w ∈ D.inside, HasVorticity (vH+vS) w ∧ η.impulse o ρ (vH+vS) = p ∧
        dissipation μ w = B ∧
        kinetic ρ (vH+vS) = 5*‖I‖^2/(14*π*ρ*R^3) + 35*‖L‖^2/(24*π*ρ*R^5) ∧
        helicity (vH+vS) w = 15*⟪I,L⟫_ℝ/(2*π*ρ^2*R^5) ∧
        (∃ (K : NNReal) (g : X → X), LipschitzWith K g ∧ ⇑(vH+vS) =ᵐ[volume] g) ∧
        ∀ u w', HasVorticity u w' → w' ∈ D.inside → η.impulse o ρ u = p →
          B ≤ dissipation μ w' ∧ (dissipation μ w' = B ↔ u = vH + vS) := by
  obtain ⟨vS,hv,hs,ha⟩ := swirl_realized η hd hr hg hm ρ L
  have ht := add h.curl hs
  have hall := η.swirl_floor hd hr hg he hb hρ hμ I.ofLp L.ofLp
  have heq : wH = (2/ρ) • D.optimum (η.rotations o) I.ofLp :=
    Lp.ext (h.profile.trans (η.hill_rep hd hr hg hρ _).symm)
  dsimp only at hall
  rw [decomposition η hd hr hg hρ, ← heq] at hall
  obtain ⟨hw,hunique,hp,hc,hmin⟩ := hall
  obtain ⟨H,heH,heven⟩ := h.even
  have hh := totals hr heH heven h.profile hv (rep η hd hg L.ofLp ρ) h.energy h.untwisted
    (ibp η hd hr hg hρ h ha hv)
  refine ⟨vS,hv,_,hw,ht,hp _ ht,hc,hh.1,hh.2,regularity hr h hv,?_⟩
  intro u w hu hwm himp
  obtain ⟨hle,he'⟩ := hmin u w hu hwm himp
  refine ⟨hle,he'.trans ⟨?_,?_⟩⟩
  · rintro rfl
    exact hunique.unique hu ht
  · rintro rfl
    exact hu.unique ht

end SwirlProfile

end Vortex
end

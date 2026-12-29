-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Cutoff

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Region

variable {D : Region}

theorem core_agrees (D : Region) (u : Flow) : agrees D.set (D.core u) u := by
  have he : ⇑(D.core u) =ᵐ[volume] D.set.indicator u := MemLp.coeFn_toLp _
  filter_upwards [he] with x hx h
  simp [hx,h]

theorem core_confined (D : Region) (u : Flow) : D.core u ∈ vanish D.setᶜ := by
  have he : ⇑(D.core u) =ᵐ[volume] D.set.indicator u := MemLp.coeFn_toLp _
  change agrees _ _ _
  filter_upwards [he] with x hx h
  exact hx.trans (Set.indicator_of_notMem h _)

theorem shell_vanish (D : Region) (u : Flow) : u - D.core u ∈ vanish D.set :=
  agrees_sub (ae_of_all _ fun _ _ => rfl) (D.core_agrees u)

/-- Splitting the Gram integral between the two complementary regions. -/
theorem body_plus_added {ι : Type*} (D : Region) (ρ : ℝ) (u : ι → Flow) :
    tensor ρ u = tensor ρ (fun i => D.core (u i)) +
      tensor ρ (fun i => u i - D.core (u i)) := by
  ext i j
  simp only [tensor, Matrix.smul_apply, Matrix.add_apply, gram_apply, smul_eq_mul]
  have h (i j : ι) := disjoint_inner (D.shell_vanish (u i)) (D.core_confined (u j))
  have h' : ⟪D.core (u i), u j - D.core (u j)⟫_ℝ = 0 := by rw [real_inner_comm, h]
  have hh := h i j
  rw [inner_sub_left] at hh
  rw [inner_sub_right] at h'
  rw [inner_sub_left, inner_sub_right, inner_sub_right, sub_eq_zero.mp hh, sub_eq_zero.mp h']
  ring

end Region

namespace Cutoff

variable {D : Region} (η : Cutoff D)
theorem positive (o : X) {ρ : ℝ} (hρ : 0 < ρ) : (η.virtual o ρ).PosDef :=
  tensor_pos hρ (D.lift_independent (η.test_agrees o))

theorem same_mass (ζ : Cutoff D) (hc : DivCurl) (o : X) (ρ : ℝ) :
    η.virtual o ρ = ζ.virtual o ρ := by
  unfold virtual
  rw [D.independent_extension (η.test_sol hc o) (ζ.test_sol hc o)
    (η.test_agrees o) (ζ.test_agrees o)]

/-- Least energy for distributional impulse, including attainment at every
six-vector and the rigid interior form. Exterior exactness is used only for
the competing velocity. -/
theorem theorem_one (hc : DivCurl) (hex : D.NoPeriods)
    (o : X) {ρ : ℝ} (hρ : 0 < ρ) (p : Six → ℝ) :
    let M := η.virtual o ρ
    let u₀ := synth (D.kirchhoff (η.tests o)) (M⁻¹ *ᵥ p)
    M.PosDef ∧ u₀ ∈ D.potential ∧ u₀ ∈ admissible D.set ∧ η.impulse o ρ u₀ = p ∧
    kinetic ρ u₀ = form M p / 2 ∧
    (∀ u ∈ admissible D.set, η.impulse o ρ u = p →
      form M p / 2 ≤ kinetic ρ u ∧ (kinetic ρ u = form M p / 2 ↔ u = u₀)) ∧
    agrees D.set u₀ (fun x => WithLp.toLp 2 ((M⁻¹ *ᵥ p) ∘ Sum.inl) +
      cross (WithLp.toLp 2 ((M⁻¹ *ᵥ p) ∘ Sum.inr)) (x-o)) := by
  simp only [impulse_eq]
  have h := D.least_energy hc hex (η.test_sol hc o) (η.test_agrees o) hρ p
  exact ⟨h.1, synth_mem (v := D.kirchhoff (η.tests o))
    (fun i => D.lift_mem (η.test_sol hc o i)) _, h.2⟩

theorem shift (hc : DivCurl) (hex : D.NoPeriods) (o a : X) (ρ : ℝ)
    {u : Flow} (hu : u ∈ admissible D.set)
    {I L : Axis → ℝ} (hp : η.impulse o ρ u = Sum.elim I L) :
    let S := Covariance.shear a.ofLp 1
    η.impulse (o+a) ρ u = Sum.elim I (L - a.ofLp ⨯₃ I) ∧
    η.virtual (o+a) ρ = S * η.virtual o ρ * Sᵀ ∧
    form (η.virtual (o+a) ρ) (η.impulse (o+a) ρ u) =
      form (η.virtual o ρ) (η.impulse o ρ u) := by
  simp only [impulse_eq] at hp ⊢
  exact D.origin_shift ⟨hu.1,hex hu⟩ ρ (η.test_sol hc o) (η.test_sol hc (o+a))
    (η.test_agrees o) (η.test_agrees (o+a)) I L hp

theorem monotone {E : Region} (ζ : Cutoff E) (hc : DivCurl)
    (hle : D.set ⊆ E.set) (o : X) {ρ : ℝ} (hρ : 0 < ρ) :
    (ζ.virtual o ρ - η.virtual o ρ).PosSemidef := by
  have htest (i : Six) : agrees D.set (ζ.tests o i) (Rigid.rigid o i) := by
    filter_upwards [ζ.test_agrees o i] with x hx h
    exact hx (hle h)
  unfold virtual
  rw [D.independent_extension (η.test_sol hc o) (ζ.test_sol hc o)
    (η.test_agrees o) htest]
  exact Region.virtual_mono hle hρ (ζ.test_sol hc o)

end Cutoff

/-- Even without exterior topology assumptions, the actual compact tests
on a unit ball give a nonzero minimum field for every nonzero impulse. -/
theorem ball_witness :
    ∃ D : Region, D.set = Metric.ball 0 1 ∧
      ∃ η : Cutoff D, (η.virtual 0 1).PosDef ∧
        ∀ p : Six → ℝ, p ≠ 0 →
          0 < kinetic 1 (leastField 1 (D.kirchhoff (η.tests 0)) p) := by
  let D : Region := ⟨Metric.ball 0 1, Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self one_pos⟩, Metric.isBounded_ball⟩
  obtain ⟨η⟩ := D.has_cutoff
  refine ⟨D, rfl, η, η.positive 0 one_pos, fun p hp => ?_⟩
  have h := moments_least (η.positive 0 one_pos) p
  have hu : leastField 1 (D.kirchhoff (η.tests 0)) p ≠ 0 := by
    intro he
    apply hp
    rw [← h, he]
    ext i
    simp [moments]
  unfold kinetic
  positivity

end Vortex
end

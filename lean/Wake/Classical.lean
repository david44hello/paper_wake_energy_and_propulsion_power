-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.TheoremFive

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Wake

open Vortex

/-! ### The closure of the actuator disk -/

/-- The classical closure for an actuator disk of area `A` in a stream of speed `U`: the wake
moves at `U + Δ`, it is contracted, and the thrust is the momentum flux. The wake is a cylinder
of radius `R` that grows at speed `V`. -/
structure ActuatorDisk (ρ U A R V T Δ : ℝ) : Prop where
  area : 0 < A
  speed : V = U + Δ
  contraction : π * R ^ 2 = A * (U + Δ / 2) / (U + Δ)
  thrust : T = ρ * (π * R ^ 2) * V * Δ

variable {ρ U A R V T Δ : ℝ}

/-- The thrust in terms of the area of the disk. -/
theorem ActuatorDisk.thrust_eq (h : ActuatorDisk ρ U A R V T Δ) (hV : 0 < V) :
    T = ρ * A * (U + Δ / 2) * Δ := by
  have hV' : U + Δ ≠ 0 := by rw [← h.speed]; exact hV.ne'
  rw [h.thrust, h.contraction, h.speed]
  field_simp

/-- The axial wake-energy term under the closure. -/
theorem ActuatorDisk.term_eq (h : ActuatorDisk ρ U A R V T Δ) (hρ : 0 < ρ) (hR : 0 < R)
    (hV : 0 < V) : T ^ 2 / (2 * ρ * (π * R ^ 2) * V) = T * Δ / 2 := by
  have hπ := Real.pi_pos
  rw [h.thrust]
  field_simp

/-- The square root in the formula of Rankine and Froude. -/
theorem ActuatorDisk.root_eq (h : ActuatorDisk ρ U A R V T Δ) (hρ : 0 < ρ) (hU : 0 < U)
    (hV : 0 < V) : √(1 + T / (1 / 2 * ρ * U ^ 2 * A)) = V / U := by
  have hA := h.area
  have h1 : 1 + T / (1 / 2 * ρ * U ^ 2 * A) = (V / U) ^ 2 := by
    rw [h.thrust_eq hV, h.speed]
    field_simp
    ring
  rw [h1, Real.sqrt_sq (by positivity)]

/-- The bound of the cylinder contains the axial term and the term of the shaft torque. -/
theorem cylinderFloor_ge (hρ : 0 < ρ) (hR : 0 < R) (hV : 0 < V) (F : Fin 4 → ℝ) :
    F 0 ^ 2 / (2 * ρ * (π * R ^ 2) * V) + F 3 ^ 2 / (ρ * (π * R ^ 2) * R ^ 2 * V) ≤
      cylinderFloor ρ R V F := by
  have hπ := Real.pi_pos
  have h1 : 0 ≤ (F 1 ^ 2 + F 2 ^ 2) / (4 * ρ * (π * R ^ 2) * V) := by positivity
  unfold cylinderFloor
  linarith

/-! ### Rankine and Froude, and the hovering rotor -/

/-- The power under the closure of the actuator disk. The torque costs additional power. -/
theorem actuator_power (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    (hμ : M.viscosity = 0) {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (hc : ∀ N, 2 ≤ N → Confined H M N) {power : ℝ} {F : Fin 4 → ℝ}
    (hpower : Tendsto (M.mean M.power) atTop (𝓝 power))
    (hF : Tendsto M.meanLoad atTop (𝓝 F)) (hR : 0 < R)
    (hin : ∀ x ∈ H.lift, rsq x ≤ R ^ 2)
    (h : ActuatorDisk M.density M.speed A R (growth H M) (F 0) Δ) :
    F 0 * (M.speed + Δ / 2) + F 3 ^ 2 / (M.density * (π * R ^ 2) * R ^ 2 * growth H M) ≤
      power := by
  have h1 := cylinder_inviscid H hH hE M hμ hP hc hpower hF hR hin
  have h2 := cylinderFloor_ge M.density_pos hR (growth_pos H M) F
  rw [h.term_eq M.density_pos hR (growth_pos H M)] at h2
  linarith

/-- **Section 5, Rankine and Froude.** With the closure of the actuator disk the efficiency of an
inviscid propulsor is at most `2 / (1 + √(1 + T_c))`. It is strictly smaller when the mean shaft
torque is not zero. -/
theorem rankine_froude (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    (hμ : M.viscosity = 0) {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (hc : ∀ N, 2 ≤ N → Confined H M N) {power : ℝ} {F : Fin 4 → ℝ}
    (hpower : Tendsto (M.mean M.power) atTop (𝓝 power))
    (hF : Tendsto M.meanLoad atTop (𝓝 F)) (hR : 0 < R)
    (hin : ∀ x ∈ H.lift, rsq x ≤ R ^ 2) (hU : 0 < M.speed) (hpos : 0 < power)
    (h : ActuatorDisk M.density M.speed A R (growth H M) (F 0) Δ) :
    F 0 * M.speed / power ≤
        2 / (1 + √(1 + F 0 / (1 / 2 * M.density * M.speed ^ 2 * A))) ∧
      (F 3 ≠ 0 → F 0 * M.speed / power <
        2 / (1 + √(1 + F 0 / (1 / 2 * M.density * M.speed ^ 2 * A)))) := by
  have hπ := Real.pi_pos
  have hρ := M.density_pos
  have hV := growth_pos H M
  have h1 := actuator_power H hH hE M hμ hP hc hpower hF hR hin h
  have h2 : 0 < M.speed + Δ / 2 := by linarith [h.speed]
  have h3 : 2 / (1 + growth H M / M.speed) = M.speed / (M.speed + Δ / 2) := by
    rw [h.speed]; field_simp; ring
  rw [h.root_eq hρ hU hV, h3]
  constructor
  · rw [div_le_div_iff₀ hpos h2]
    have h4 : 0 ≤ F 3 ^ 2 / (M.density * (π * R ^ 2) * R ^ 2 * growth H M) := by positivity
    nlinarith
  · intro h5
    rw [div_lt_div_iff₀ hpos h2]
    have h4 : 0 < F 3 ^ 2 / (M.density * (π * R ^ 2) * R ^ 2 * growth H M) := by positivity
    nlinarith

/-- **Section 5, the hovering rotor.** With the closure of the actuator disk and no mean speed
the power is at least `T ^ (3/2) / √(2 ρ A)`. -/
theorem hovering (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    (hμ : M.viscosity = 0) {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (hc : ∀ N, 2 ≤ N → Confined H M N) {power : ℝ} {F : Fin 4 → ℝ}
    (hpower : Tendsto (M.mean M.power) atTop (𝓝 power))
    (hF : Tendsto M.meanLoad atTop (𝓝 F)) (hR : 0 < R)
    (hin : ∀ x ∈ H.lift, rsq x ≤ R ^ 2) (hU : M.speed = 0)
    (h : ActuatorDisk M.density M.speed A R (growth H M) (F 0) Δ) :
    F 0 ^ (3 / 2 : ℝ) / √(2 * M.density * A) ≤ power := by
  have hπ := Real.pi_pos
  have hρ := M.density_pos
  have hA := h.area
  have hV := growth_pos H M
  have hΔ : 0 < Δ := by have := h.speed; rw [hU, zero_add] at this; rwa [← this]
  have h1 := actuator_power H hH hE M hμ hP hc hpower hF hR hin h
  have h2 := h.thrust_eq hV
  rw [hU, zero_add] at h1 h2
  have h3 : 0 ≤ F 0 := by rw [h2]; positivity
  have h4 : F 0 ^ (3 / 2 : ℝ) = F 0 * √(F 0) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg h3 (by norm_num)
      (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have h5 : √(F 0) / √(2 * M.density * A) = Δ / 2 := by
    rw [← Real.sqrt_div h3, show F 0 / (2 * M.density * A) = (Δ / 2) ^ 2 by
      rw [h2]; field_simp, Real.sqrt_sq (by positivity)]
  rw [h4, mul_div_assoc, h5]
  have h6 : 0 ≤ F 3 ^ 2 / (M.density * (π * R ^ 2) * R ^ 2 * growth H M) := by positivity
  linarith

end Wake
end

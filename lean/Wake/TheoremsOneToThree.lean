-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Definitions
public import Wake.Limit
public import Wake.Upper
public import Wake.Impulse
public import Vortex.Neumann

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Wake

open Vortex

/-! ### The hull as a region -/

/-- The hull with at least one cell is a region. -/
def Hull.region (H : Hull) (N : ℕ) (hN : 1 ≤ N) (a : ℝ) : Region := H.region' N hN a

theorem Hull.mass_eq (H : Hull) (ρ : ℝ) {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    H.mass ρ N a = virtualMass (H.region N hN a) ρ := dite_eq_left (H.region_facts' N hN a)

theorem Hull.fields_eq (H : Hull) {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    H.fields N a = field (H.region N hN a) :=
  funext fun _ => dite_eq_left (H.region_facts' N hN a)

/-! ### Theorem 1 -/

theorem mass_eq_base (H : Hull) (ρ : ℝ) {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    H.mass ρ N a = virtualMass (H.region' N hN 0) ρ := by
  rw [H.mass_eq ρ hN]
  refine virtualMass_move (a := a) ?_ ρ
  change shift a '' H.base N = shift a '' (shift 0 '' H.base N)
  congr 1; ext x; simp

theorem tensor_hermitian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) (v : Fin 4 → H) : (tensor c v).IsHermitian := by
  ext i j; simp [tensor, gram_apply, real_inner_comm]

/-- **Theorem 1.** Let the shape of the hull satisfy the assumptions of Section 2
(`Hull.Regular`). Then the virtual mass per unit length converges to the density of the periodic
cell as the number of cells grows, wherever the hull stands on the axis. -/
theorem long_hulls (H : Hull) (hH : H.Regular) {ρ : ℝ} (a : ℕ → ℝ) :
    Tendsto (fun N : ℕ => ((N : ℝ) * H.length)⁻¹ • H.mass ρ N (a N)) atTop
      (𝓝 (H.density ρ)) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  have hq (q : Fin 4 → ℝ) : Tendsto (fun n : ℕ => q ⬝ᵥ
      ((((n + 2 : ℕ) : ℝ) * H.length)⁻¹ • H.mass ρ (n + 2) (a (n + 2))) *ᵥ q) atTop
      (𝓝 (q ⬝ᵥ (H.density ρ *ᵥ q))) := by
    have h := (energy_limit hH q).const_mul (ρ / H.length)
    rw [H.toCell.density_quadratic ρ q (H.toCell.synth_isField q)]
    refine h.congr fun n => ?_
    rw [mass_eq_base H ρ (by omega), smul_mulVec, dotProduct_smul, virtualMass_quadratic,
      smul_eq_mul, mul_inv]
    ring
  have hherm (N : ℕ) (hN : 1 ≤ N) (c b : ℝ) : (c • H.mass ρ N b).IsHermitian := by
    rw [mass_eq_base H ρ hN, virtualMass_eq]
    have h := tensor_hermitian ρ (field (H.region' N hN 0))
    ext i j
    have h2 := h.apply i j
    simp only [star_trivial] at h2
    simp [h2]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hd : (H.density ρ).IsHermitian := by
    rw [H.toCell.density_eq]; exact tensor_hermitian _ _
  rw [entry_polar hd i j]
  refine (((hq _).sub (hq _)).sub (hq _)).div_const 2 |>.congr fun n => ?_
  exact (entry_polar (hherm (n + 2) (by omega) _ _) i j).symm

/-! ### Theorem 2 -/

theorem kinetic_split (M : Motion) (t : ℝ) : M.density / 2 * ‖M.velocity t‖ ^ 2 =
    RigidBody.fluidEnergy M.density (M.body t) (M.velocity t) +
      M.density / 2 * ∫ x in M.body t, ‖M.velocity t x‖ ^ 2 := by
  have hi : Integrable (fun x => ‖M.velocity t x‖ ^ 2) (volume : Measure X) :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  rw [sq_integral, ← integral_add_compl (M.body_measurable t) hi, RigidBody.fluidEnergy]; ring

theorem interior_energy (M : Motion) (N : ℕ) :
    ∫ x in M.body (N * M.period), ‖M.velocity (N * M.period) x‖ ^ 2 =
      ∫ x in M.body 0, ‖M.velocity 0 x‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
      have ht : (0 : ℝ) ≤ n * M.period := mul_nonneg (Nat.cast_nonneg n) M.period_pos.le
      have hs : ((n + 1 : ℕ) : ℝ) * M.period = n * M.period + M.period := by push_cast; ring
      rw [hs, ← ih, M.body_periodic _ ht]
      have hpre : shift (M.speed * M.period) ⁻¹'
          (shift (M.speed * M.period) '' M.body (n * M.period)) = M.body (n * M.period) :=
        Set.preimage_image_eq _ (shiftHomeo (M.speed * M.period)).injective
      rw [← setIntegral_shift (M.speed * M.period), hpre]
      refine setIntegral_congr_ae (M.body_measurable _) ?_
      filter_upwards [M.interior_periodic _ ht] with x hx hm
      rw [hx hm]

theorem interval_of_local {f : ℝ → ℝ} (h : LocallyIntegrable f (volume.restrict (Set.Ici 0)))
    {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable f volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hsub : Set.Icc 0 T ⊆ Set.Ici (0 : ℝ) := Set.Icc_subset_Ici_self
  have h1 := h.integrableOn_isCompact (isCompact_Icc (a := 0) (b := T))
  rwa [IntegrableOn, Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 hsub] at h1

/-- The energy inequality divided by the time. -/
theorem mean_energy (M : Motion) {N : ℕ} (hN : 1 ≤ N) :
    M.speed * M.meanLoad N 0 + (N * M.period)⁻¹ *
        (M.density / 2 * ‖M.velocity (N * M.period)‖ ^ 2) +
      M.mean M.rate N - (M.startEnergy + M.bodyEnergy) / (N * M.period) ≤ M.mean M.power N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hT : 0 < N * M.period := mul_pos hN0 M.period_pos
  have h := M.energy_inequality N hN
  have hl := interval_of_local (M.load_integrable 0) hT.le
  have hp := interval_of_local M.power_integrable hT.le
  rw [intervalIntegral.integral_add (hl.const_mul _) hp, intervalIntegral.integral_const_mul] at h
  have hk := kinetic_split M (N * M.period)
  rw [interior_energy] at hk
  have hinv := inv_pos.2 hT
  unfold Motion.meanLoad Motion.mean Motion.rate Motion.startEnergy Motion.bodyEnergy
  rw [hk, div_eq_mul_inv]
  have h2 := sub_nonpos.2 (mul_le_mul_of_nonneg_left h hinv.le)
  refine le_of_sub_nonpos ?_
  convert h2 using 1
  ring

/-- Projection onto the span of the mode fields. -/
theorem projection_bound {D : Region} {ρ : ℝ} (hρ : 0 < ρ) (u : Flow) :
    form (virtualMass D ρ) (moments ρ (field D) u) ≤ ρ * ‖u‖ ^ 2 := by
  rw [virtualMass_eq]
  exact (minimum hρ (virtualMass_posDef D hρ) rfl).1

theorem form_smul_smul {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.PosDef) {c d : ℝ} (hc : c ≠ 0)
    (p : Fin 4 → ℝ) : form (c • A) (d • p) = d ^ 2 / c * form A p := by
  unfold form
  have hu : IsUnit A.det := (A.isUnit_iff_isUnit_det).1 hA.isUnit
  let := invertibleOfNonzero hc
  rw [Matrix.inv_smul A c hu, invOf_eq_inv]
  simp only [mulVec_smul, smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem wake_term (H : Hull) (M : Motion) {N : ℕ} (hN : 1 ≤ N) :
    (2 * growth H M)⁻¹ * form (massPerLength H M N) (capturedForce H M N) ≤
      (N * M.period)⁻¹ * (M.density / 2 * ‖M.velocity (N * M.period)‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hT : 0 < N * M.period := mul_pos hN0 M.period_pos
  have hl := H.length_pos
  have hpd := virtualMass_posDef (H.region N hN (offset H M N)) M.density_pos
  have hf : H.fields N (offset H M N) = field (H.region N hN (offset H M N)) := H.fields_eq hN _
  have hm : H.mass M.density N (offset H M N) =
      virtualMass (H.region N hN (offset H M N)) M.density := H.mass_eq _ hN _
  have h := projection_bound (D := H.region N hN (offset H M N)) M.density_pos
    (M.velocity (N * M.period))
  have hcf : capturedForce H M N = (-(N * M.period)⁻¹) •
      moments M.density (field (H.region N hN (offset H M N))) (M.velocity (N * M.period)) := by
    rw [capturedForce, captured, hf, neg_smul]
  rw [massPerLength, hm, hcf, form_smul_smul hpd (inv_ne_zero (mul_pos hN0 hl).ne'), growth]
  have hp := M.period_pos
  calc _ = (N * M.period)⁻¹ * (form (virtualMass (H.region N hN (offset H M N)) M.density)
        (moments M.density (field (H.region N hN (offset H M N)))
          (M.velocity (N * M.period))) / 2) := by field_simp
    _ ≤ (N * M.period)⁻¹ * (M.density * ‖M.velocity (N * M.period)‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hT).le
    _ = _ := by ring

/-- **Theorem 2.** For every viscosity and at least two periods, the mean power is at least the
sum of the thrust power, the wake-energy term of the captured force (an energy per unit time) and
the mean dissipation, minus the kinetic energy at the start divided by the time `N * M.period`.
The energy at the start is that of the fluid and of the extension into the body, both with the
density of the fluid. There is no hypothesis on the support of the vorticity or on the shape of
the hull. -/
theorem finite_time (H : Hull) (M : Motion) (N : ℕ) (hN : 2 ≤ N) :
    M.speed * M.meanLoad N 0 +
        (2 * growth H M)⁻¹ * form (massPerLength H M N) (capturedForce H M N) +
        M.mean M.rate N - (M.startEnergy + M.bodyEnergy) / (N * M.period) ≤
      M.mean M.power N := by
  have h1 := mean_energy M (N := N) (by omega)
  have h2 := wake_term H M (N := N) (by omega)
  linarith

/-- **Theorem 2, second statement.** If the flow obeys the impulse balance, then after at least
two periods the captured force is the mean load plus the tail defect minus the impulse at the
start, both divided by the time `N * M.period`. -/
theorem tail_defect (H : Hull) (M : Motion) {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (N : ℕ) (hN : 2 ≤ N) :
    capturedForce H M N = M.meanLoad N +
      ((N : ℝ) * M.period)⁻¹ • ((P N - captured H M N) - P 0) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hT : (N : ℝ) * M.period ≠ 0 := (mul_pos hN0 M.period_pos).ne'
  have h := hP.2 N (by omega)
  have h2 : P N - captured H M N - P 0 =
      -((N : ℝ) * M.period) • M.meanLoad N - captured H M N := by rw [← h]; abel
  rw [h2, capturedForce, smul_sub, smul_smul, mul_neg, inv_mul_cancel₀ hT, neg_one_smul]
  abel

/-- The boundary and the exterior of the translated hull are those of the hull. -/
theorem lipschitz_shift {Ω : Set X} (h : LipschitzBoundary Ω) (a : ℝ) :
    LipschitzBoundary (shift a '' Ω) := by
  intro p hp
  have hf : frontier (shift a '' Ω) = shift a '' frontier Ω :=
    ((shiftHomeo a).image_frontier Ω).symm
  rw [hf] at hp
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨n, r, k, K, γ, hn, hr, hk, hγ, hh⟩ := h p hp
  refine ⟨n, r, k, K, γ, hn, hr, hk, hγ, fun y h1 h2 => ?_⟩
  have he : y - shift a p = shift (-a) y - p := by simp only [shift, neg_smul]; abel
  rw [he] at h1 h2 ⊢
  rw [mem_shift_image]
  exact hh _ h1 h2

theorem exterior_shift {Ω : Set X} (h : SimplyConnectedSpace ↥(closure Ω)ᶜ) (a : ℝ) :
    SimplyConnectedSpace ↥(closure (shift a '' Ω))ᶜ := by
  have he : (closure (shift a '' Ω))ᶜ = shiftHomeo a '' (closure Ω)ᶜ := by
    rw [Set.image_compl_eq (shiftHomeo a).bijective, (shiftHomeo a).image_closure]; rfl
  rw [he]
  exact ((shiftHomeo a).image (closure Ω)ᶜ).symm.toHomotopyEquiv.simplyConnectedSpace

/-- **Theorem 2, last statement.** Let the shape of the hull satisfy the assumptions of Section 2,
and let the flow obey the impulse balance. After at least two periods the tail defect vanishes
when the vorticity lies in the closed hull. Cited input: `ExteriorTheory`. -/
theorem tail_defect_zero (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P) (N : ℕ) (hN : 2 ≤ N)
    (hc : Confined H M N) : P N - captured H M N = 0 := by
  have hN1 : 1 ≤ N := by omega
  set D := H.region N hN1 (offset H M N) with hD
  obtain ⟨hex, hd⟩ := hE D (lipschitz_shift (hH.boundary N hN) _)
    (exterior_shift (hH.exterior N hN) _)
  have hnp := D.no_periods hex hd
  have hpot : M.velocity (N * M.period) ∈ D.potential := ⟨hc.1, hnp hc⟩
  have hf : H.fields N (offset H M N) = field D := H.fields_eq hN1 _
  rw [sub_eq_zero]
  funext i
  rw [(hP.1 N).eq_impulse (D := D) (someCutoff D) hc i, captured, hf, Cutoff.impulse_eq]
  have h := D.impulse hpot ((someCutoff D).tests 0) M.density
  exact (congrFun h (emb i)).symm

/-! ### Theorem 3 -/

theorem matrix_inv_tendsto {A : ℕ → Matrix (Fin 4) (Fin 4) ℝ} {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B.PosDef) (h : Tendsto A atTop (𝓝 B)) : Tendsto (fun n => (A n)⁻¹) atTop (𝓝 B⁻¹) := by
  have hdet : B.det ≠ 0 := hB.det_pos.ne'
  have h1 : Tendsto (fun n => (A n).det) atTop (𝓝 B.det) :=
    (continuous_id.matrix_det.tendsto B).comp h
  have h2 : Tendsto (fun n => (A n).adjugate) atTop (𝓝 B.adjugate) :=
    (continuous_id.matrix_adjugate.tendsto B).comp h
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (h1.inv₀ hdet).smul h2

theorem form_tendsto {A : ℕ → Matrix (Fin 4) (Fin 4) ℝ} {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B.PosDef) (h : Tendsto A atTop (𝓝 B)) {p : ℕ → Fin 4 → ℝ} {q : Fin 4 → ℝ}
    (hp : Tendsto p atTop (𝓝 q)) : Tendsto (fun n => form (A n) (p n)) atTop (𝓝 (form B q)) := by
  have hc : Continuous fun z : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) => z.2 ⬝ᵥ (z.1 *ᵥ z.2) := by
    fun_prop
  exact (hc.tendsto (B⁻¹, q)).comp ((matrix_inv_tendsto hB h).prodMk_nhds hp)

theorem travelled_inv (M : Motion) :
    Tendsto (fun N : ℕ => ((N : ℝ) * M.period)⁻¹) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const M.period_pos).inv_tendsto_atTop

/-- The captured force of a confined wake has the limit of the mean load. -/
theorem confined_limit (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P) (hc : ∀ N, 2 ≤ N → Confined H M N)
    {F : Fin 4 → ℝ} (hF : Tendsto M.meanLoad atTop (𝓝 F)) :
    Tendsto (capturedForce H M) atTop (𝓝 F) := by
  have h : Tendsto (fun N : ℕ => M.meanLoad N + ((N : ℝ) * M.period)⁻¹ • -P 0) atTop
      (𝓝 (F + (0 : ℝ) • -P 0)) := hF.add ((travelled_inv M).smul_const _)
  rw [zero_smul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [tail_defect H M hP N hN, tail_defect_zero H hH hE M hP N hN (hc N hN), zero_sub]

/-- **Theorem 3.** The bound with the true mean load, for an inviscid flow that obeys the impulse
balance, whose vorticity lies in the closed hull at the ends of all periods from the second on,
and whose mean power and mean load converge. The shape of the hull satisfies the assumptions of
Section 2. Cited input: `ExteriorTheory`. -/
theorem inviscid_limit (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    (hμ : M.viscosity = 0) {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (hc : ∀ N, 2 ≤ N → Confined H M N) {power : ℝ} {F : Fin 4 → ℝ}
    (hpower : Tendsto (M.mean M.power) atTop (𝓝 power))
    (hF : Tendsto M.meanLoad atTop (𝓝 F)) :
    F 0 * M.speed + (2 * growth H M)⁻¹ * form (H.density M.density) F ≤ power := by
  have hrate : ∀ N, M.mean M.rate N = 0 := by
    intro N
    have : M.rate = fun _ => 0 := by
      funext t; simp [Motion.rate, RigidBody.fluidStrain, hμ]
    simp [Motion.mean, this]
  have h1 := form_tendsto (H.toCell.density_posDef M.density_pos)
    (long_hulls H hH (ρ := M.density) (offset H M)) (confined_limit H hH hE M hP hc hF)
  have h2 : Tendsto (fun N : ℕ => M.speed * M.meanLoad N 0 +
      (2 * growth H M)⁻¹ * form (massPerLength H M N) (capturedForce H M N) +
      M.mean M.rate N - (M.startEnergy + M.bodyEnergy) * ((N : ℝ) * M.period)⁻¹) atTop
      (𝓝 (M.speed * F 0 + (2 * growth H M)⁻¹ * form (H.density M.density) F + 0 -
        (M.startEnergy + M.bodyEnergy) * 0)) := by
    refine ((((tendsto_pi_nhds.1 hF 0).const_mul _).add (h1.const_mul _)).add ?_).sub
      ((travelled_inv M).const_mul _)
    exact tendsto_const_nhds.congr fun N => (hrate N).symm
  have h3 := le_of_tendsto_of_tendsto h2 hpower (by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have := finite_time H M N hN
    rwa [div_eq_mul_inv] at this)
  linarith

end Wake
end

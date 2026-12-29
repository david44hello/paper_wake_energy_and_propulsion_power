-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Tactic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Statements of the theorems

The definitions of the library and the statements of the main theorems, without the library.
Theorem numbers are those of version 1 of the paper. The proofs of the compared theorems are
left open here. They stand in the library `Wake`. The facts that the definitions need are
proved here.

Two results of other authors are hypotheses, and each theorem that uses one names it:
`ExteriorTheory` and `LambDisk`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

section
namespace Vortex
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def moments (c : ℝ) (v : ι → H) (u : H) : ι → ℝ := fun i => c * ⟪v i, u⟫_ℝ
def tensor (c : ℝ) (v : ι → H) : Matrix ι ι ℝ := c • gram ℝ v
def form (M : Matrix ι ι ℝ) (p : ι → ℝ) : ℝ := p ⬝ᵥ (M⁻¹ *ᵥ p)
end Vortex
end

section
namespace Vortex
abbrev Axis := Fin 3
abbrev Six := Axis ⊕ Axis
abbrev X := EuclideanSpace ℝ Axis
abbrev Flow := Lp X 2 (volume : Measure X)
def unitVec (i : Axis) : X := EuclideanSpace.single i 1
def cross (a b : X) : X := WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)
def curl (f : X → X) (x : X) : X :=
  ∑ i : Axis, cross (unitVec i) (fderiv ℝ f x (unitVec i))
def grad (f : X → ℝ) (x : X) : X :=
  WithLp.toLp 2 (fun i => fderiv ℝ f x (unitVec i))
def agrees (Ω : Set X) (u : Flow) (f : X → X) : Prop :=
  ∀ᵐ x ∂volume, x ∈ Ω → u x = f x
def vanish (Ω : Set X) : Submodule ℝ Flow where
  carrier := {u | agrees Ω u 0}
  zero_mem' := by
    change agrees Ω 0 0
    filter_upwards [Lp.coeFn_zero X 2 (volume : Measure X)] with x hx _
    exact hx
  add_mem' := by
    intro u v hu hv
    change agrees Ω u 0 at hu
    change agrees Ω v 0 at hv
    change agrees Ω (u+v) 0
    filter_upwards [hu, hv, Lp.coeFn_add u v] with x h k hx he
    rw [hx]
    simp [h he, k he]
  smul_mem' := by
    intro c u hu
    change agrees Ω u 0 at hu
    change agrees Ω (c • u) 0
    filter_upwards [hu, Lp.coeFn_smul c u] with x h hx he
    simp [hx, h he]
def disjoint_inner {Ω : Set X} {u v : Flow}
    (hu : u ∈ vanish Ω) (hv : v ∈ vanish Ωᶜ) : ⟪u,v⟫_ℝ = 0 := by
  change agrees Ω u 0 at hu
  change agrees Ωᶜ v 0 at hv
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu, hv] with x h k
  by_cases hx : x ∈ Ω
  · simp [h hx]
  · simp [k hx]
def vanish_dual {Ω : Set X} (hΩ : MeasurableSet Ω) : (vanish Ωᶜ)ᗮ = vanish Ω := by
  refine le_antisymm ?_ (fun u hu => (Submodule.mem_orthogonal' _ _).2
    (fun _ hv => disjoint_inner hu hv))
  intro u hu
  let w := ((Lp.memLp u).indicator hΩ.nullMeasurableSet).toLp _
  have hw : ⇑w =ᵐ[volume] Ω.indicator u := MemLp.coeFn_toLp _
  have hwm : w ∈ vanish Ωᶜ := by
    change agrees Ωᶜ w 0
    filter_upwards [hw] with x he hx
    exact he.trans (Set.indicator_of_notMem hx _)
  have hsub : u - w ∈ vanish Ω := by
    change agrees Ω (u-w) 0
    filter_upwards [hw, Lp.coeFn_sub u w] with x he hs hx
    rw [hs]
    simp [he, hx]
  have he := disjoint_inner hsub hwm
  rw [inner_sub_left, Submodule.inner_left_of_mem_orthogonal hwm hu, zero_sub,
    neg_eq_zero, inner_self_eq_zero] at he
  rwa [he, sub_zero] at hsub
open scoped ContDiff in
def gradients : Submodule ℝ Flow :=
  Submodule.span ℝ {g : Flow | ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (g : X → X) =ᵐ[volume] grad f}
abbrev sol : Submodule ℝ Flow := gradientsᗮ
def confined (Ω : Set X) : Submodule ℝ Flow := sol ⊓ vanish Ωᶜ
def confined_closed {Ω : Set X} (hΩ : MeasurableSet Ω) :
    IsClosed (confined Ω : Set Flow) := by
  change IsClosed ((sol : Set Flow) ∩ (vanish Ωᶜ : Set Flow))
  rw [← vanish_dual hΩ.compl]
  exact (Submodule.isClosed_orthogonal _).inter (Submodule.isClosed_orthogonal _)
open scoped ContDiff in
def exteriorTests (Ω : Set X) : Submodule ℝ Flow :=
  Submodule.span ℝ {g : Flow | ∃ f : X → X, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ (closure Ω)ᶜ ∧ (g : X → X) =ᵐ[volume] curl f}
def admissible (Ω : Set X) : Submodule ℝ Flow := sol ⊓ (exteriorTests Ω)ᗮ
end Vortex
end

section
namespace Vortex
structure Region where
  set : Set X
  isOpen : IsOpen set
  nonempty : set.Nonempty
  bounded : Bornology.IsBounded set
namespace Region
variable (D : Region)
def outer : Submodule ℝ Flow := sol ⊓ vanish D.set
instance outerComplete : CompleteSpace D.outer := by
  have h := confined_closed D.isOpen.measurableSet.compl
  simp only [confined, compl_compl] at h
  exact h.completeSpace_coe
def lift (v : Flow) := v - D.outer.starProjection v
variable {ι : Type*}
def kirchhoff (v : ι → Flow) := fun i => D.lift (v i)
end Region
end Vortex
end

section
open scoped ContDiff
namespace Vortex.Rigid
variable {Ω : Set X}
def rigid (o : X) : Six → X → X :=
  Sum.elim (fun i _ => unitVec i) (fun i x => cross (unitVec i) (x - o))
end Vortex.Rigid
end

section
open scoped ContDiff
namespace Vortex.CurlTests
def crossB : X →L[ℝ] X →L[ℝ] X :=
  let e : X ≃ₗ[ℝ] (Axis → ℝ) := WithLp.linearEquiv 2 ℝ (Axis → ℝ)
  let B := (crossProduct (R := ℝ)).compl₁₂ e.toLinearMap e.toLinearMap
  (B.compr₂ e.symm.toLinearMap).toContinuousBilinearMap
def crossB_apply (a b : X) : crossB a b = cross a b := rfl
end Vortex.CurlTests
end

section
namespace Vortex
open CurlTests Rigid
open scoped ContDiff
def vectorPotential (η : X → ℝ) (o : X) : Six → X → X :=
  Sum.elim (fun i y => (η y / 2) • cross (unitVec i) (y-o))
    (fun i y => (η y / 3) • cross (cross (unitVec i) (y-o)) (y-o))
def potential_smooth {η : X → ℝ} (hη : ContDiff ℝ ∞ η) (o : X) (i : Six) :
    ContDiff ℝ ∞ (vectorPotential η o i) := by
  rcases i with i | i <;>
    simp only [vectorPotential, Sum.elim_inl, Sum.elim_inr, ← crossB_apply] <;> fun_prop
def potential_compact {η : X → ℝ} (hη : HasCompactSupport η) (o : X) (i : Six) :
    HasCompactSupport (vectorPotential η o i) := by
  refine hη.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
  intro x hx he
  apply hx
  have hz : η x = 0 := he
  rcases i with i | i <;> simp [vectorPotential, hz]
def curl_mem {f : X → X} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    MemLp (curl f) 2 volume := by
  have hcont : Continuous (curl f) := by
    have hder := hf.continuous_fderiv (by simp)
    unfold curl
    simp only [← crossB_apply]
    fun_prop
  apply hcont.memLp_of_hasCompactSupport
  refine hfc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  by_contra h
  exact hx (by simp [curl, fderiv_of_notMem_tsupport ℝ h, cross])
structure Cutoff (D : Region) where
  value : X → ℝ
  smooth : ContDiff ℝ ∞ value
  compact : HasCompactSupport value
  near : ∀ x ∈ closure D.set, value =ᶠ[𝓝 x] fun _ => 1
namespace Cutoff
variable {D : Region} (η : Cutoff D)
def tests (o : X) (i : Six) : Flow :=
  (curl_mem (potential_smooth η.smooth o i) (potential_compact η.compact o i)).toLp _
def impulse (o : X) (ρ : ℝ) (u : Flow) : Six → ℝ :=
  fun i => ρ * ∫ x, ⟪u x, curl (vectorPotential η.value o i) x⟫_ℝ
end Cutoff
end Vortex
end

section
namespace Vortex
namespace Cutoff
variable {D : Region} (η : Cutoff D)
def virtual (o : X) (ρ : ℝ) := tensor ρ (D.kirchhoff (η.tests o))
end Cutoff
end Vortex
end

section
namespace Vortex
open scoped ContDiff
namespace Region
def PotentialOn (D : Region) (u : Flow) (φ : X → ℝ) : Prop :=
  ContDiffOn ℝ ∞ φ (closure D.set)ᶜ ∧
  MemLp (fun x => φ x / (1 + ‖x‖)) 2 (volume.restrict (closure D.set)ᶜ) ∧
  agrees (closure D.set)ᶜ u (grad φ)
def ExteriorExact (D : Region) : Prop :=
  ∀ u ∈ admissible D.set, ∃ φ, D.PotentialOn u φ
def ExteriorDensity (D : Region) : Prop :=
  ∀ (u : Flow) (φ : X → ℝ), D.PotentialOn u φ →
    u ∈ (gradients ⊔ vanish D.setᶜ).topologicalClosure
variable {D : Region}
end Region
end Vortex
end

section
namespace Vortex.Swirl
open scoped RealInnerProductSpace Gradient
abbrev E : Type := EuclideanSpace ℝ (Fin 3)
def div (f : E → E) (x : E) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ f x (EuclideanSpace.single i 1) i
end Vortex.Swirl
end

section
open scoped ContDiff
namespace Vortex.Strain
open CurlTests
abbrev DerivTensor := Axis → Axis → Lp ℝ 2 (volume : Measure X)
def derivEntry (f : X → X) (i j : Axis) (x : X) : ℝ :=
  fderiv ℝ f x (unitVec i) j
def symPart (G : DerivTensor) : DerivTensor :=
  fun i j => (1 / 2 : ℝ) • (G i j + G j i)
end Vortex.Strain
end

section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Vortex.RigidBody
open CurlTests
def fluidEnergy (ρ : ℝ) (B : Set X) (u : Flow) : ℝ :=
  ρ / 2 * ∫ x in Bᶜ, ‖u x‖ ^ 2
def fluidStrain (μ : ℝ) (B : Set X) (G : Strain.DerivTensor) : ℝ :=
  2 * μ * ∑ i, ∑ j, ∫ x in Bᶜ, (Strain.symPart G i j x) ^ 2
end Vortex.RigidBody
end

section
open scoped ContDiff
namespace Wake

open Vortex

/-! ### Rigid modes that do not depend on the axial coordinate -/

/-- Translation along the axis of the wake. -/
def shift (a : ℝ) (x : X) : X := x + a • unitVec 0

/-- The squared distance to the axis. -/
def rsq (x : X) : ℝ := x 1 ^ 2 + x 2 ^ 2

/-- Points with axial coordinate strictly between `a` and `b`. -/
def slab (a b : ℝ) : Set X := {x | a < x 0 ∧ x 0 < b}

/-- The components (I, L_x) among the six components of the impulse. -/
def emb : Fin 4 → Six := ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0]

/-- The three unit translations and the unit rotation about the axis. -/
def mode (i : Fin 4) : X → X := Rigid.rigid 0 (emb i)

/-- The rigid motion with translation (q 0, q 1, q 2) and axial angular velocity q 3. -/
def motion (q : Fin 4 → ℝ) (x : X) : X := ∑ i, q i • mode i x

/-! ### Lipschitz boundaries -/

/-- The part of `y` orthogonal to the unit vector `n`. -/
def perp (n y : X) : X := y - ⟪n, y⟫_ℝ • n

/-- Near every boundary point the set is the open region above a Lipschitz graph. -/
def LipschitzBoundary (Ω : Set X) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (n : X) (r h : ℝ) (K : NNReal) (γ : X → ℝ),
    ‖n‖ = 1 ∧ 0 < r ∧ 0 < h ∧ LipschitzWith K γ ∧
    ∀ y : X, ‖perp n (y - p)‖ < r → |⟪n, y - p⟫_ℝ| < h →
      (y ∈ Ω ↔ γ (perp n (y - p)) < ⟪n, y - p⟫_ℝ)

/-! ### The virtual mass of a bounded region -/

theorem exists_cutoff (D : Region) : Nonempty (Cutoff D) := by
  obtain ⟨r, hr, hs⟩ := D.bounded.closure.subset_ball_lt 0 (0 : X)
  let η : ContDiffBump (0 : X) := ⟨r, r + 1, hr, by linarith⟩
  exact ⟨⟨η, η.contDiff, η.hasCompactSupport,
    fun x hx => η.eventuallyEq_one_of_mem_ball (hs hx)⟩⟩

/-- A cutoff equal to one near the closure of the region. -/
def someCutoff (D : Region) : Cutoff D := Classical.choice (exists_cutoff D)

/-- The solenoidal field equal to the rigid mode in the region and orthogonal to all
solenoidal fields that vanish there. -/
def field (D : Region) (i : Fin 4) : Flow :=
  D.kirchhoff ((someCutoff D).tests 0) (emb i)

/-- The block of the virtual-mass tensor for the components (I, L_x). -/
def virtualMass (D : Region) (ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((someCutoff D).virtual 0 ρ).submatrix emb emb

open Classical in
/-- The virtual mass of a set of points. It is zero unless the set is open, nonempty and bounded. -/
def setMass (S : Set X) (ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  if h : IsOpen S ∧ S.Nonempty ∧ Bornology.IsBounded S then
    virtualMass ⟨S, h.1, h.2.1, h.2.2⟩ ρ else 0

open Classical in
/-- The fields of the rigid modes for a set of points, zero unless the set is open, nonempty
and bounded. -/
def setField (S : Set X) (i : Fin 4) : Flow :=
  if h : IsOpen S ∧ S.Nonempty ∧ Bornology.IsBounded S then
    field ⟨S, h.1, h.2.1, h.2.2⟩ i else 0

/-! ### The periodic cell -/

/-- A periodic wake cell, given by its lift to space: a nonempty open set that is periodic along the
axis and lies in a cylinder around it. -/
structure Cell where
  length : ℝ
  length_pos : 0 < length
  radius : ℝ
  radius_pos : 0 < radius
  lift : Set X
  isOpen : IsOpen lift
  nonempty : lift.Nonempty
  periodic : ∀ x, shift length x ∈ lift ↔ x ∈ lift
  within : ∀ x ∈ lift, rsq x ≤ radius ^ 2

/-- The cell has a Lipschitz boundary and its periodic exterior is connected. -/
structure Cell.Regular (C : Cell) : Prop where
  boundary : LipschitzBoundary C.lift
  exterior : IsConnected
    ((fun x : X => ((x 0 : AddCircle C.length), x 1, x 2)) '' (closure C.lift)ᶜ)

/-- One fundamental cell. -/
def Cell.cell (C : Cell) : Set X := C.lift ∩ slab 0 C.length

/-- Square integrable fields on one period. -/
abbrev PerFlow (l : ℝ) := Lp X 2 ((volume : Measure X).restrict (slab 0 l))

/-- Smooth periodic functions that vanish far from the axis. -/
structure PeriodicTest (l : ℝ) (f : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : ∀ x, f (shift l x) = f x
  compact : ∃ R : ℝ, ∀ x, R < rsq x → f x = 0

/-- Gradients of periodic tests. -/
def perGradients (l : ℝ) : Submodule ℝ (PerFlow l) :=
  Submodule.span ℝ {g | ∃ f : X → ℝ, PeriodicTest l f ∧
    (g : X → X) =ᵐ[volume.restrict (slab 0 l)] grad f}

/-- Periodic square integrable solenoidal fields. -/
abbrev perSol (l : ℝ) : Submodule ℝ (PerFlow l) := (perGradients l)ᗮ

/-- Fields on one period that vanish on a set. -/
def perVanish (l : ℝ) (S : Set X) : Submodule ℝ (PerFlow l) where
  carrier := {u | ∀ᵐ x ∂volume.restrict (slab 0 l), x ∈ S → u x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero X 2 (volume.restrict (slab 0 l))] with x hx _
    exact hx
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu, hv, Lp.coeFn_add u v] with x h k he hx
    rw [he, Pi.add_apply, h hx, k hx, add_zero]
  smul_mem' := by
    intro c u hu
    filter_upwards [hu, Lp.coeFn_smul c u] with x h he hx
    rw [he, Pi.smul_apply, h hx, smul_zero]

/-- The periodic field of a rigid motion. It is solenoidal, equals the motion in the cell,
and its exterior part is a limit of gradients of periodic functions. -/
structure Cell.IsField (C : Cell) (q : Fin 4 → ℝ) (u : PerFlow C.length) : Prop where
  solenoidal : u ∈ perSol C.length
  interior : ∀ᵐ x ∂volume.restrict (slab 0 C.length), x ∈ C.lift → u x = motion q x
  gradient : u ∈ (perGradients C.length ⊔ perVanish C.length C.liftᶜ).topologicalClosure

open Classical in
/-- The periodic field of a mode. `Cell.exists_unique_field` proves that it exists. -/
def Cell.field (C : Cell) (i : Fin 4) : PerFlow C.length :=
  if h : ∃ u, C.IsField (Pi.single i 1) u then h.choose else 0

/-- The periodic virtual-inertia density: the density of the fluid times the Gram matrix of the
periodic fields over one period, in the cell and outside, divided by the length of the period. -/
def Cell.density (C : Cell) (ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (ρ / C.length) • gram ℝ C.field

/-! ### The hull of the wake -/

/-- A periodic cell and a bounded cap in front of it. In the paper the cap contains the body. -/
structure Hull extends Cell where
  cap : Set X
  capLength : ℝ
  capRadius : ℝ
  capLength_nonneg : 0 ≤ capLength
  capRadius_nonneg : 0 ≤ capRadius
  cap_within : ∀ x ∈ cap, 0 ≤ x 0 ∧ x 0 ≤ capLength ∧ rsq x ≤ capRadius ^ 2

namespace Hull
variable (H : Hull)

/-- `N` cells on `[0, N length]` followed by the cap. -/
def base (N : ℕ) : Set X :=
  interior ((⋃ j ∈ Finset.range N, shift (j * H.length) '' closure H.cell) ∪
    shift (N * H.length) '' closure H.cap)

/-- The hull moved along the axis by `a`. -/
def set (N : ℕ) (a : ℝ) : Set X := shift a '' H.base N

/-- The exterior of the left end cell in the half-space `x < length`. -/
def leftExterior : Set X :=
  {x | x 0 < H.length} \ closure (H.base 2 ∩ {x | x 0 < H.length})

/-- The exterior of the last cell and the cap, with the cap at the origin. -/
def rightExterior : Set X :=
  {x | -H.length < x 0} \
    closure (shift (-(2 * H.length)) '' (H.base 2 ∩ {x | H.length < x 0}))

/-- The two geometric assumptions on the hull. -/
structure Regular : Prop where
  cell : H.toCell.Regular
  boundary : ∀ N, 2 ≤ N → LipschitzBoundary (H.base N)
  exterior : ∀ N, 2 ≤ N → SimplyConnectedSpace ↥(closure (H.base N))ᶜ
  left_connected : IsConnected H.leftExterior
  left_boundary : LipschitzBoundary H.leftExterior
  right_connected : IsConnected H.rightExterior
  right_boundary : LipschitzBoundary H.rightExterior

end Hull

/-! ### Cylinders and spheroids -/

/-- The round cylinder of radius `R`, as a cell of any length. -/
def cylinder (l R : ℝ) (hl : 0 < l) (hR : 0 < R) : Cell where
  length := l
  length_pos := hl
  radius := R
  radius_pos := hR
  lift := {x | rsq x < R ^ 2}
  isOpen := isOpen_lt (by unfold rsq; fun_prop) continuous_const
  nonempty := ⟨0, by simp [rsq, hR]⟩
  periodic := fun x => by simp [shift, rsq, unitVec]
  within := fun _ hx => le_of_lt hx

/-- The oblate spheroid with radius `R` and axial semiaxis `e R`, centered at the origin. -/
def spheroidSet (R e : ℝ) : Set X := {x | (x 0 / e) ^ 2 + rsq x < R ^ 2}

/-- A periodic row of oblate spheroids with the centers at `(j + 1/2) l`. -/
def spheroidLift (l R e : ℝ) : Set X :=
  ⋃ j : ℤ, {x | shift (-((j + 1 / 2) * l)) x ∈ spheroidSet R e}

/-- The virtual-inertia density of a cylinder of radius `R`. -/
def cylinderDensity (ρ R : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![ρ * (π * R ^ 2), 2 * ρ * (π * R ^ 2), 2 * ρ * (π * R ^ 2),
    ρ * (π * R ^ 2) * R ^ 2 / 2]

/-! ### Rows of spheroids -/

@[simp] theorem unitVec_zero_zero : (unitVec 0 : X) 0 = 1 := by simp [unitVec]
@[simp] theorem unitVec_zero_one : (unitVec 0 : X) 1 = 0 := by simp [unitVec]
@[simp] theorem unitVec_zero_two : (unitVec 0 : X) 2 = 0 := by simp [unitVec]

@[simp] theorem shift_zero_coord (a : ℝ) (x : X) : shift a x 0 = x 0 + a := by simp [shift]
@[simp] theorem shift_one_coord (a : ℝ) (x : X) : shift a x 1 = x 1 := by simp [shift]
@[simp] theorem shift_two_coord (a : ℝ) (x : X) : shift a x 2 = x 2 := by simp [shift]

@[simp] theorem rsq_shift (a : ℝ) (x : X) : rsq (shift a x) = rsq x := by simp [rsq]

theorem shift_shift (a b : ℝ) (x : X) : shift a (shift b x) = shift (a + b) x := by
  rw [shift, shift, shift, add_smul, add_assoc, add_comm (b • unitVec 0)]

@[simp] theorem shift_zero (x : X) : shift 0 x = x := by simp [shift]

theorem shift_neg_shift (a : ℝ) (x : X) : shift (-a) (shift a x) = x := by
  rw [shift_shift, neg_add_cancel, shift_zero]

theorem shift_continuous (a : ℝ) : Continuous (shift a) := continuous_id.add continuous_const

theorem coord_continuous (i : Fin 3) : Continuous (fun x : X => x i) :=
  (EuclideanSpace.proj i : X →L[ℝ] ℝ).continuous

theorem rsq_continuous : Continuous rsq := by
  unfold rsq
  exact ((coord_continuous 1).pow 2).add ((coord_continuous 2).pow 2)

theorem spheroid_open (R e : ℝ) : IsOpen (spheroidSet R e) :=
  isOpen_lt (((coord_continuous 0).div_const e |>.pow 2).add rsq_continuous) continuous_const

theorem spheroid_bound {R e : ℝ} (hR : 0 < R) (he : 0 < e) {x : X} (hx : x ∈ spheroidSet R e) :
    |x 0| < e * R ∧ rsq x < R ^ 2 := by
  have h1 : (x 0 / e) ^ 2 + rsq x < R ^ 2 := hx
  have h2 : 0 ≤ rsq x := by unfold rsq; positivity
  constructor
  · have h3 : (x 0 / e) ^ 2 < R ^ 2 := by linarith
    have h4 := abs_lt_of_sq_lt_sq h3 hR.le
    rw [abs_div, abs_of_pos he, div_lt_iff₀ he] at h4
    linarith
  · linarith [sq_nonneg (x 0 / e)]

/-- The periodic row of spheroids as a cell. -/
def spheroidCell (l R e : ℝ) (hl : 0 < l) (hR : 0 < R) (he : 0 < e) : Cell where
  length := l
  length_pos := hl
  radius := R
  radius_pos := hR
  lift := spheroidLift l R e
  isOpen := isOpen_iUnion fun j => (spheroid_open R e).preimage (shift_continuous _)
  nonempty := ⟨shift ((((0 : ℤ) : ℝ) + 1 / 2) * l) 0, Set.mem_iUnion.2 ⟨0, by
    rw [Set.mem_ofPred_eq, shift_neg_shift]; simp [spheroidSet, rsq, hR]⟩⟩
  periodic := fun x => by
    have hstep (j : ℤ) : shift (-((((j + 1 : ℤ) : ℝ) + 1 / 2) * l)) (shift l x) =
        shift (-(((j : ℝ) + 1 / 2) * l)) x := by
      rw [shift_shift]; congr 1; push_cast; ring
    constructor
    · intro h
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
      refine Set.mem_iUnion.2 ⟨j - 1, ?_⟩
      change shift _ x ∈ spheroidSet R e
      rw [← hstep (j - 1), sub_add_cancel]
      exact hj
    · intro h
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
      refine Set.mem_iUnion.2 ⟨j + 1, ?_⟩
      change shift _ (shift l x) ∈ spheroidSet R e
      rw [hstep j]
      exact hj
  within := fun x hx => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    have h := (spheroid_bound hR he hj).2
    rw [rsq_shift] at h
    exact h.le

/-- Axial virtual mass of one spheroid in free space. -/
def spheroidMass (ρ R e : ℝ) : ℝ := setMass (spheroidSet R e) ρ 0 0

open Classical in
/-- Axial density of the periodic row of spheroids. -/
def spheroidDensity (ρ l R e : ℝ) : ℝ :=
  if h : 0 < l ∧ 0 < R ∧ 0 < e then (spheroidCell l R e h.1 h.2.1 h.2.2).density ρ 0 0 else 0

/-- The virtual mass of a thin disk in broadside motion (Lamb, Hydrodynamics, §108). -/
def LambDisk : Prop :=
  ∀ ρ R : ℝ, 0 < ρ → 0 < R →
    Tendsto (spheroidMass ρ R) (𝓝[>] 0) (𝓝 (8 / 3 * ρ * R ^ 3))

/-! ### Moving the axis -/

/-- The change of the rigid motions when a set is moved sideways by `(0, a, b)`. This is the same as
moving the reference axis by `(0, -a, -b)`. -/
def axisChange (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, -b; 0, 0, 1, a; 0, 0, 0, 1]

/-- The cell moved sideways by the vector `(0, a, b)`. -/
def Cell.moved (C : Cell) (a b : ℝ) : Cell where
  length := C.length
  length_pos := C.length_pos
  radius := √(2 * (C.radius ^ 2 + a ^ 2 + b ^ 2))
  radius_pos := Real.sqrt_pos.2 (by have := C.radius_pos; positivity)
  lift := {x | x - !₂[0, a, b] ∈ C.lift}
  isOpen := C.isOpen.preimage (continuous_id.sub continuous_const)
  nonempty := by
    obtain ⟨x, hx⟩ := C.nonempty
    exact ⟨x + !₂[0, a, b], by rw [Set.mem_ofPred_eq, add_sub_cancel_right]; exact hx⟩
  periodic := fun x => by
    have h : shift C.length x - !₂[0, a, b] = shift C.length (x - !₂[0, a, b]) := by
      rw [shift, shift, add_sub_right_comm]
    change shift C.length x - !₂[0, a, b] ∈ C.lift ↔ x - !₂[0, a, b] ∈ C.lift
    rw [h]; exact C.periodic _
  within := fun x hx => by
    have h := C.within _ hx
    simp only [rsq, PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val] at h
    rw [Real.sq_sqrt (by positivity), rsq]
    nlinarith [sq_nonneg (x 1 - 2 * a), sq_nonneg (x 2 - 2 * b)]

/-! ### The body and the flow -/

/-- A bounded body that moves periodically, and a finite-energy flow of positive density that obeys
the integrated energy inequality. `velocity t` is a solenoidal extension of the fluid velocity into
the body, and its part inside the body is periodic.
`load t` holds the force of the fluid on the body and its axial torque. `power t` is the
actuation power. The strain of the velocity `gradient t` gives the dissipation. -/
structure Motion where
  density : ℝ
  viscosity : ℝ
  speed : ℝ
  period : ℝ
  density_pos : 0 < density
  viscosity_nonneg : 0 ≤ viscosity
  speed_nonneg : 0 ≤ speed
  period_pos : 0 < period
  body : ℝ → Set X
  body_measurable : ∀ t, MeasurableSet (body t)
  body_bounded : ∃ R : ℝ, ∀ t ∈ Set.Icc 0 period, body t ⊆ Metric.closedBall 0 R
  body_periodic : ∀ t, 0 ≤ t → body (t + period) = shift (speed * period) '' body t
  velocity : ℝ → Flow
  solenoidal : ∀ t, velocity t ∈ sol
  interior_periodic : ∀ t, 0 ≤ t → ∀ᵐ x ∂volume, x ∈ body t →
    velocity (t + period) (shift (speed * period) x) = velocity t x
  load : ℝ → Fin 4 → ℝ
  power : ℝ → ℝ
  gradient : ℝ → Strain.DerivTensor
  load_integrable : ∀ i, LocallyIntegrable (fun t => load t i) (volume.restrict (Set.Ici 0))
  power_integrable : LocallyIntegrable power (volume.restrict (Set.Ici 0))
  rate_integrable : LocallyIntegrable
    (fun t => RigidBody.fluidStrain viscosity (body t) (gradient t)) (volume.restrict (Set.Ici 0))
  energy_inequality : ∀ N : ℕ, 1 ≤ N →
    RigidBody.fluidEnergy density (body (N * period)) (velocity (N * period)) -
        RigidBody.fluidEnergy density (body 0) (velocity 0) +
      ∫ t in (0 : ℝ)..(N * period), RigidBody.fluidStrain viscosity (body t) (gradient t) ≤
    ∫ t in (0 : ℝ)..(N * period), (-speed * load t 0 + power t)

namespace Motion
variable (M : Motion)

/-- Mean over the first `N` periods. -/
def mean (f : ℝ → ℝ) (N : ℕ) : ℝ := (N * M.period)⁻¹ * ∫ t in (0 : ℝ)..(N * M.period), f t

/-- The rate of viscous dissipation in the fluid. -/
def rate (t : ℝ) : ℝ := RigidBody.fluidStrain M.viscosity (M.body t) (M.gradient t)

/-- The mean load (thrust, side force, lift, axial torque of the fluid on the body).
Its last component is minus the mean shaft torque. -/
def meanLoad (N : ℕ) : Fin 4 → ℝ := fun i => M.mean (fun t => M.load t i) N

/-- Kinetic energy of the interior extension at the start, with the density of the fluid. -/
def bodyEnergy : ℝ := M.density / 2 * ∫ x in M.body 0, ‖M.velocity 0 x‖ ^ 2

/-- Kinetic energy of the fluid at the start. -/
def startEnergy : ℝ := RigidBody.fluidEnergy M.density (M.body 0) (M.velocity 0)

/-- The distance travelled in `N` periods. -/
def travel (N : ℕ) : ℝ := M.speed * (N * M.period)

end Motion

/-! ### Impulse -/

/-- The components (I, L_x) of the impulse of a field. The vorticity either has compact
support, and the impulse is tested with a cutoff, or it is an integrable function with
integrable second moment. -/
def HasImpulse (ρ : ℝ) (u : Flow) (P : Fin 4 → ℝ) : Prop :=
  (∃ (D : Region) (η : Cutoff D), u ∈ admissible D.set ∧
      ∀ i, P i = η.impulse 0 ρ u (emb i)) ∨
  ∃ w : X → X, AEStronglyMeasurable w volume ∧
    Integrable (fun x => (1 + ‖x‖ ^ 2) * ‖w x‖) volume ∧
    (∀ f : X → X, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, ⟪u x, curl f x⟫_ℝ) = ∫ x, ⟪w x, f x⟫_ℝ) ∧
    (∀ i : Fin 3, P i.castSucc = ρ / 2 * ∫ x, ⟪unitVec i, cross x (w x)⟫_ℝ) ∧
    P 3 = ρ / 3 * ∫ x, ⟪unitVec 0, cross x (cross x (w x))⟫_ℝ

/-- The impulse of the wake changes by the momentum and the axial angular momentum that the
body hands to the fluid. -/
def Motion.ImpulseBalance (M : Motion) (P : ℕ → Fin 4 → ℝ) : Prop :=
  (∀ N : ℕ, HasImpulse M.density (M.velocity (N * M.period)) (P N)) ∧
  ∀ N : ℕ, 1 ≤ N → P N - P 0 = -((N : ℝ) * M.period) • M.meanLoad N

/-! ### The hull that follows the body -/

/-- The speed at which the hull grows. -/
def growth (H : Hull) (M : Motion) : ℝ := H.length / M.period

/-- The position of the first cell after `N` periods. -/
def offset (H : Hull) (M : Motion) (N : ℕ) : ℝ := M.travel N - N * H.length

/-! ### Virtual mass and captured force of the hull -/

/-- The virtual mass of the hull with `N` cells, first cell at `a`. -/
def Hull.mass (H : Hull) (ρ : ℝ) (N : ℕ) (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  setMass (H.set N a) ρ

/-- The fields of the rigid modes for the hull. -/
def Hull.fields (H : Hull) (N : ℕ) (a : ℝ) (i : Fin 4) : Flow := setField (H.set N a) i

/-- The part of the impulse that the hull captures. -/
def captured (H : Hull) (M : Motion) (N : ℕ) : Fin 4 → ℝ :=
  moments M.density (H.fields N (offset H M N)) (M.velocity (N * M.period))

/-- The captured force. -/
def capturedForce (H : Hull) (M : Motion) (N : ℕ) : Fin 4 → ℝ :=
  -((N * M.period)⁻¹ • captured H M N)

/-- The virtual mass after `N` periods, divided by the length of the `N` cells without the cap. -/
def massPerLength (H : Hull) (M : Motion) (N : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((N : ℝ) * H.length)⁻¹ • H.mass M.density N (offset H M N)

/-- The vorticity after `N` periods lies in the closed hull. -/
def Confined (H : Hull) (M : Motion) (N : ℕ) : Prop :=
  M.velocity (N * M.period) ∈ admissible (H.set N (offset H M N))

/-! ### Published inputs -/

/-- Exterior potential theory for a bounded Lipschitz set with connected and simply connected
exterior. An L² field without divergence and without curl outside the set is there the
gradient of a potential, and such gradients are limits of gradients of test functions. -/
def ExteriorTheory : Prop :=
  ∀ D : Region, LipschitzBoundary D.set → SimplyConnectedSpace ↥(closure D.set)ᶜ →
    D.ExteriorExact ∧ D.ExteriorDensity

/-! ### Viscous flow -/

/-- Outside the body `B` the field `u` has the gradient `G`, and on the surface of `B` it has the
values of the smooth field `v`: there are smooth fields of compact support that agree with `v` near
the points of `B` and converge to `u` outside `B`, while their gradients converge there to `G`. Both
limits are taken in the square mean. -/
def AttainsSurface (B : Set X) (v : X → X) (u : Flow) (G : Strain.DerivTensor) : Prop :=
  ∃ f : ℕ → X → X, (∀ n, ContDiff ℝ ∞ (f n)) ∧ (∀ n, HasCompactSupport (f n)) ∧
    (∀ n, ∀ x ∈ B, f n =ᶠ[𝓝 x] v) ∧
    Tendsto (fun n => ∫ x in Bᶜ, ‖f n x - u x‖ ^ 2) atTop (𝓝 0) ∧
    ∀ i j, Tendsto (fun n => ∫ x in Bᶜ, (Strain.derivEntry (f n) i j x - G i j x) ^ 2) atTop (𝓝 0)

/-- The no-slip condition in its weak form. The surface velocity is smooth, and it is periodic in
the frame of the body. It is given by a smooth field `v`, of which only the values near the body
matter. At almost every time the velocity of the fluid has the values of `v` on the surface. -/
structure NoSlip (M : Motion) (v : ℝ → X → X) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × X => v p.1 p.2)
  periodic : ∀ t, 0 ≤ t → ∀ x, v (t + M.period) (shift (M.speed * M.period) x) = v t x
  attained : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    AttainsSurface (M.body t) (v t) (M.velocity t) (M.gradient t)

/-- The weak momentum equation, tested with solenoidal fields that stay in the fluid. -/
def Momentum (M : Motion) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ g : X → X, ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ x, Swirl.div g x = 0) →
    (∀ r ∈ Set.Icc s t, Disjoint (tsupport g) (closure (M.body r))) →
    (∫ x, ⟪M.velocity t x, g x⟫_ℝ) - (∫ x, ⟪M.velocity s x, g x⟫_ℝ) =
      ∫ r in s..t, ((∑ i, ∑ j, ∫ x, M.velocity r x i * M.velocity r x j *
            Strain.derivEntry g i j x) -
          2 * (M.viscosity / M.density) *
            ∑ i, ∑ j, ∫ x, Strain.symPart (M.gradient r) i j x * Strain.derivEntry g i j x)

/-- A tube of fixed radius around the axis. It reaches from a fixed distance ahead of the position
after `N` periods to a distance proportional to `N` behind it. -/
def tube (H : Hull) (M : Motion) (c : ℝ) (N : ℕ) : Set X :=
  {x | M.travel N - c * N * H.length ≤ x 0 ∧ x 0 ≤ M.travel N + H.capLength ∧
    rsq x ≤ H.radius ^ 2}

/-! ### Wake-energy terms -/

/-- The wake-energy terms of a cylinder. -/
def cylinderFloor (ρ R V : ℝ) (F : Fin 4 → ℝ) : ℝ :=
  F 0 ^ 2 / (2 * ρ * (π * R ^ 2) * V) + (F 1 ^ 2 + F 2 ^ 2) / (4 * ρ * (π * R ^ 2) * V) +
    F 3 ^ 2 / (ρ * (π * R ^ 2) * R ^ 2 * V)

/-- The axial density when the other components of the force are zero. -/
def Cell.effective (C : Cell) (ρ : ℝ) : ℝ := ((C.density ρ)⁻¹ 0 0)⁻¹

/-- The wake-energy term, an energy per unit time. -/
def Cell.floor (C : Cell) (ρ V : ℝ) (F : Fin 4 → ℝ) : ℝ := (2 * V)⁻¹ * form (C.density ρ) F

/-- The cell is symmetric under rotations about the axis. -/
def Cell.Axisymmetric (C : Cell) : Prop :=
  ∀ x y : X, x 0 = y 0 → rsq x = rsq y → (x ∈ C.lift ↔ y ∈ C.lift)


/-! ### The theorems -/

/-- Every rigid motion has exactly one periodic field, so the density is well defined. -/
theorem Cell.exists_unique_field (C : Cell) (q : Fin 4 → ℝ) : ∃! u, C.IsField q u := by
  sorry

/-- The period times the quadratic form of the density is twice the kinetic energy of one period:
the part of the rigid motion in the cell and the part of the field outside. -/
theorem Cell.density_form (C : Cell) {ρ : ℝ} (q : Fin 4 → ℝ)
    {u : PerFlow C.length} (hu : C.IsField q u) :
    C.length * (q ⬝ᵥ (C.density ρ *ᵥ q)) =
      ρ * (∫ x in C.cell, ‖motion q x‖ ^ 2) +
        ρ * ∫ x in slab 0 C.length \ C.lift, ‖u x‖ ^ 2 := by
  sorry

/-- The density is symmetric and positive definite when the density of the fluid is positive. -/
theorem Cell.density_posDef (C : Cell) {ρ : ℝ} (hρ : 0 < ρ) : (C.density ρ).PosDef := by
  sorry

/-- **Theorem 1.** Let the shape of the hull satisfy the assumptions of Section 2
(`Hull.Regular`). Then the virtual mass per unit length converges to the density of the periodic
cell as the number of cells grows, wherever the hull stands on the axis. -/
theorem long_hulls (H : Hull) (hH : H.Regular) {ρ : ℝ} (a : ℕ → ℝ) :
    Tendsto (fun N : ℕ => ((N : ℝ) * H.length)⁻¹ • H.mass ρ N (a N)) atTop
      (𝓝 (H.density ρ)) := by
  sorry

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
  sorry

/-- **Theorem 2, second statement.** If the flow obeys the impulse balance, then after at least
two periods the captured force is the mean load plus the tail defect minus the impulse at the
start, both divided by the time `N * M.period`. -/
theorem tail_defect (H : Hull) (M : Motion) {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (N : ℕ) (hN : 2 ≤ N) :
    capturedForce H M N = M.meanLoad N +
      ((N : ℝ) * M.period)⁻¹ • ((P N - captured H M N) - P 0) := by
  sorry

/-- **Theorem 2, last statement.** Let the shape of the hull satisfy the assumptions of Section 2,
and let the flow obey the impulse balance. After at least two periods the tail defect vanishes
when the vorticity lies in the closed hull. Cited input: `ExteriorTheory`. -/
theorem tail_defect_zero (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P) (N : ℕ) (hN : 2 ≤ N)
    (hc : Confined H M N) : P N - captured H M N = 0 := by
  sorry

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
  sorry

/-- **Theorem 4(i).** Let the viscosity be positive, let the flow satisfy the no-slip condition
and the weak momentum equation, and let the shape of the hull satisfy the assumptions of Section
2. If the long-time means of power, thrust and dissipation exist and are finite, then the captured
force tends to zero along a sequence of periods. Whenever it has a limit, the limit is zero and
the wake-energy term tends to zero. The mean power is at least the thrust power plus the mean
dissipation. No hypothesis is made on the support of the vorticity. -/
theorem viscous_captured (H : Hull) (hH : H.Regular) (M : Motion) (hμ : 0 < M.viscosity)
    {v : ℝ → X → X} (hs : NoSlip M v) (hm : Momentum M)
    {power thrust rate : ℝ} (hpower : Tendsto (M.mean M.power) atTop (𝓝 power))
    (hthrust : Tendsto (fun N => M.meanLoad N 0) atTop (𝓝 thrust))
    (hrate : Tendsto (M.mean M.rate) atTop (𝓝 rate)) :
    (∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun j => capturedForce H M (s j)) atTop (𝓝 0)) ∧
    (∀ F, Tendsto (capturedForce H M) atTop (𝓝 F) → F = 0 ∧
      Tendsto (fun N => (2 * growth H M)⁻¹ *
        form (massPerLength H M N) (capturedForce H M N)) atTop (𝓝 0)) ∧
    thrust * M.speed + rate ≤ power := by
  sorry

/-- **Theorem 4(ii).** In the setting of part (i), let the vorticity lie in the closed hull at the
ends of all periods from the second on, let the flow obey the impulse balance, and let the mean
load have a nonzero limit. Then the mean power and the mean dissipation do not both have finite
limits. Cited input: `ExteriorTheory`. -/
theorem viscous_incompatible (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    (hμ : 0 < M.viscosity) {v : ℝ → X → X} (hs : NoSlip M v) (hm : Momentum M)
    {P : ℕ → Fin 4 → ℝ}
    (hP : M.ImpulseBalance P) (hc : ∀ N, 2 ≤ N → Confined H M N) {F : Fin 4 → ℝ}
    (hF : Tendsto M.meanLoad atTop (𝓝 F)) (hF0 : F ≠ 0) :
    ¬ ∃ power rate : ℝ, Tendsto (M.mean M.power) atTop (𝓝 power) ∧
      Tendsto (M.mean M.rate) atTop (𝓝 rate) := by
  sorry

/-- **Theorem 4(iii), at the ends of the periods.** Let the viscosity be positive, and let the
flow satisfy the no-slip condition and obey the impulse balance. At the ends of all periods from
the second on, let the vorticity lie in the closed hull, and let the velocity have there a square
integrable gradient and the surface velocity on the body. If the mean thrust has a nonzero limit,
the dissipation at the ends of the periods grows at least linearly. -/
theorem endpoint_growth (H : Hull) (M : Motion) (hμ : 0 < M.viscosity)
    {v : ℝ → X → X} (hs : NoSlip M v)
    (hreg : ∀ N : ℕ, 2 ≤ N → AttainsSurface (M.body (N * M.period)) (v (N * M.period))
      (M.velocity (N * M.period)) (M.gradient (N * M.period)))
    {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (hc : ∀ N, 2 ≤ N → Confined H M N) {T : ℝ} (hT : T ≠ 0)
    (hF : Tendsto (fun N => M.meanLoad N 0) atTop (𝓝 T)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 2 ≤ N → c₁ * N - c₂ ≤ M.rate (N * M.period) := by
  sorry

/-- **Theorem 4(iii), for almost every time.** Let the viscosity be positive, and let the flow
satisfy the no-slip condition. At almost every time of the `N`-th period let the vorticity lie in
the closure of a region inside a tube of fixed radius around the axis, which reaches from a fixed
distance ahead of the body to a distance proportional to `N` behind it (`tube`). If the axial
impulse grows at least linearly (`0 < liminf |P t 0| / t`), the dissipation per cycle grows at
least linearly, and the mean dissipation is infinite. Here `P t` is the impulse at almost every
time `t`, and the lower limit is taken over all times. -/
theorem cycle_growth (H : Hull) (M : Motion) (hμ : 0 < M.viscosity)
    {v : ℝ → X → X} (hs : NoSlip M v) {c : ℝ} (hc : 0 < c)
    (region : ℝ → Region)
    (hregion : ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ t ∂volume.restrict (Set.Icc (((N : ℝ) - 1) * M.period) (N * M.period)),
        (region t).set ⊆ tube H M c N)
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      M.velocity t ∈ admissible (region t).set)
    (P : ℝ → Fin 4 → ℝ)
    (hP : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), HasImpulse M.density (M.velocity t) (P t))
    (hgrow : 0 < liminf (fun t : ℝ => ENNReal.ofReal (|P t 0| / t)) atTop) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 1 ≤ N →
      c₁ * N - c₂ ≤ ∫ t in (((N : ℝ) - 1) * M.period)..(N * M.period), M.rate t) ∧
    Tendsto (M.mean M.rate) atTop atTop := by
  sorry

/-- **Theorem 5, first part.** The density of a cell inside the cylinder of radius `R` is at most
the density of the cylinder, in the order of symmetric matrices. The density of the fluid is
positive. -/
theorem cylinder_bound (C : Cell) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hin : ∀ x ∈ C.lift, rsq x ≤ R ^ 2) : (cylinderDensity ρ R - C.density ρ).PosSemidef := by
  sorry

/-- **Theorem 5, inviscid bound.** Under the hypotheses of Theorem 3, for a cell inside the
cylinder of radius `R`, the mean power is at least the thrust power plus explicit terms for
thrust, side forces and torque. Cited input: `ExteriorTheory`. -/
theorem cylinder_inviscid (H : Hull) (hH : H.Regular) (hE : ExteriorTheory) (M : Motion)
    (hμ : M.viscosity = 0) {P : ℕ → Fin 4 → ℝ} (hP : M.ImpulseBalance P)
    (hc : ∀ N, 2 ≤ N → Confined H M N) {power : ℝ} {F : Fin 4 → ℝ}
    (hpower : Tendsto (M.mean M.power) atTop (𝓝 power))
    (hF : Tendsto M.meanLoad atTop (𝓝 F)) {R : ℝ} (hR : 0 < R)
    (hin : ∀ x ∈ H.lift, rsq x ≤ R ^ 2) :
    F 0 * M.speed + cylinderFloor M.density R (growth H M) F ≤ power := by
  sorry

/-- **Theorem 5, bound after finitely many periods.** Let all hulls with at least two cells, with
their caps, lie in the cylinder of radius `R`, and let the density of the fluid be positive. There
is a constant `C`, independent of the number of cells, for which the virtual mass, divided by the
length of the `N` cells without the cap, is at most `1 + C / N` times the density of the cylinder.
So the bound of Theorem 2 holds with `(1 + C / N)⁻¹` times the terms of the cylinder at the
captured force. For each positive growth speed the terms differ from those of the periodic
cylinder by at most a multiple of `‖F‖² / N`. -/
theorem cylinder_finite (H : Hull) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hin : ∀ N : ℕ, 2 ≤ N → ∀ x ∈ H.base N, rsq x ≤ R ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ N : ℕ, 2 ≤ N → ∀ a : ℝ,
        ((1 + C / N) • cylinderDensity ρ R -
          ((N : ℝ) * H.length)⁻¹ • H.mass ρ N a).PosSemidef) ∧
      (∀ M : Motion, M.density = ρ → ∀ N : ℕ, 2 ≤ N →
        M.speed * M.meanLoad N 0 +
            (1 + C / N)⁻¹ * cylinderFloor ρ R (growth H M) (capturedForce H M N) +
            M.mean M.rate N - (M.startEnergy + M.bodyEnergy) / (N * M.period) ≤
          M.mean M.power N) ∧
      ∀ V : ℝ, 0 < V → ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ F : Fin 4 → ℝ,
        |(1 + C / N)⁻¹ * cylinderFloor ρ R V F - cylinderFloor ρ R V F| ≤
          K * ‖F‖ ^ 2 / N := by
  sorry

/-- **Theorem 5, the reference axis.** When the cell is moved sideways by `(0, a, b)`, which is
the same as moving the reference axis by `(0, -a, -b)`, its density changes by congruence with
`axisChange a b`. The wake-energy term stays the same when the load is transformed by the
transpose of `axisChange a b`. The density of the fluid and the growth speed are positive. -/
theorem axis_shift (C : Cell) {ρ V : ℝ} (hρ : 0 < ρ) (_hV : 0 < V) (a b : ℝ) :
    (C.moved a b).density ρ = (axisChange a b)ᵀ * C.density ρ * axisChange a b ∧
    ∀ F, (C.moved a b).floor ρ V ((axisChange a b)ᵀ *ᵥ F) = C.floor ρ V F := by
  sorry

/-- **Theorem 5, the reference axis, for the hull.** When the hull with `N ≥ 1` cells is moved
sideways by `(0, a, b)`, its virtual mass changes by the same congruence, and its quadratic form
stays the same for the impulse transformed by the transpose of `axisChange a b`. The density of
the fluid is positive. -/
theorem axis_shift_hull (H : Hull) {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (hN : 1 ≤ N) (s a b : ℝ) :
    setMass ((fun x => x + !₂[0, a, b]) '' H.set N s) ρ =
        (axisChange a b)ᵀ * H.mass ρ N s * axisChange a b ∧
      ∀ F, form (setMass ((fun x => x + !₂[0, a, b]) '' H.set N s) ρ) ((axisChange a b)ᵀ *ᵥ F) =
        form (H.mass ρ N s) F := by
  sorry

/-- **Theorem 6.** With zero side forces and torque the wake-energy term is governed by the
effective axial density. The density of the fluid and the growth speed are positive. -/
theorem axial_floor (C : Cell) {ρ V T : ℝ} (_hρ : 0 < ρ) (_hV : 0 < V) :
    C.floor ρ V ![T, 0, 0, 0] = T ^ 2 / (2 * V * C.effective ρ) := by
  sorry

/-- **Theorem 6.** When the side forces and the torque are free, the least wake-energy term is
governed by the axial density, and it is attained. The density of the fluid and the growth speed
are positive. -/
theorem free_floor (C : Cell) {ρ V T : ℝ} (hρ : 0 < ρ) (hV : 0 < V) :
    IsLeast {e | ∃ F : Fin 4 → ℝ, F 0 = T ∧ e = C.floor ρ V F}
      (T ^ 2 / (2 * V * C.density ρ 0 0)) := by
  sorry

/-- **Theorem 6.** The order of the axial densities of a cell inside the cylinder of radius `R`,
for a positive density of the fluid. -/
theorem density_order (C : Cell) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hin : ∀ x ∈ C.lift, rsq x ≤ R ^ 2) :
    C.effective ρ ≤ C.density ρ 0 0 ∧ C.density ρ 0 0 ≤ ρ * π * R ^ 2 := by
  sorry

/-- **Theorem 6.** For a cell that is symmetric about the axis the two axial densities agree. The
density of the fluid is positive. -/
theorem axisymmetric_density (C : Cell) (hC : C.Axisymmetric) {ρ : ℝ} (hρ : 0 < ρ) :
    C.effective ρ = C.density ρ 0 0 := by
  sorry

/-- **Theorem 6, comparison with a steady jet.** Let the cell lie in the cylinder of radius `R`.
The density of the fluid is positive, and both wakes have the same nonzero thrust and the same
positive growth speed. For zero side forces and torque, the periodic wake has a smaller
wake-energy term than the steady cylindrical wake of a nozzle of diameter `d` if and only if its
effective axial density is larger. For free side forces and torque, its least wake-energy term is
smaller if and only if its axial density is larger. In both cases `d / 2 < R`. -/
theorem pulsed_criterion (C : Cell) {ρ V T R d : ℝ} (hρ : 0 < ρ) (hV : 0 < V) (hT : T ≠ 0)
    (hR : 0 < R) (hd : 0 < d) (hin : ∀ x ∈ C.lift, rsq x ≤ R ^ 2) :
    (cylinder C.length (d / 2) C.length_pos (half_pos hd)).floor ρ V ![T, 0, 0, 0] =
        T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) ∧
    (C.floor ρ V ![T, 0, 0, 0] < T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) ↔
      ρ * π * (d / 2) ^ 2 < C.effective ρ) ∧
    (T ^ 2 / (2 * V * C.density ρ 0 0) < T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) ↔
      ρ * π * (d / 2) ^ 2 < C.density ρ 0 0) ∧
    (ρ * π * (d / 2) ^ 2 < C.density ρ 0 0 → d / 2 < R) ∧
    (ρ * π * (d / 2) ^ 2 < C.effective ρ → d / 2 < R) := by
  sorry

/-- **Theorem 6, thin disks.** For a period `l > 4 R` and a positive density of the fluid, the
axial density of a row of oblate spheroids of radius `R` is monotone in the thickness. Its limit
for vanishing thickness, the axial density of a row of thin disks, is `(4 / 3π) St (1 + O(St³)) ρ
π R²` with `St = 2 R / l` and one constant for all such `R` and `l`. Cited input: `LambDisk`, the
virtual mass of a single thin disk. -/
theorem thin_disks (hL : LambDisk) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ R l : ℝ, 0 < R → 4 * R < l →
      MonotoneOn (spheroidDensity ρ l R) (Set.Ioi 0) ∧ ∃ m : ℝ,
      Tendsto (spheroidDensity ρ l R) (𝓝[>] 0) (𝓝 m) ∧
      |m - 4 / (3 * π) * (2 * R / l) * (ρ * π * R ^ 2)| ≤
        C * (2 * R / l) ^ 3 * (4 / (3 * π) * (2 * R / l) * (ρ * π * R ^ 2)) := by
  sorry

/-- **Theorem 6, a wide wake is not enough.** For every radius and every nozzle there is a regular
cell, symmetric about the axis, whose closure reaches the radius and still has a larger
wake-energy term than the steady jet at every nonzero thrust and positive growth speed, with zero
or with free side forces and torque. It fills the axis too thinly. The density of the fluid is
positive. -/
theorem not_sufficient {ρ R d : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hd : 0 < d) :
    ∃ C : Cell, C.Regular ∧ C.Axisymmetric ∧ (∀ x ∈ C.lift, rsq x ≤ R ^ 2) ∧
      (∀ r, 0 ≤ r → r < R → ∃ x ∈ C.lift, r ^ 2 < rsq x) ∧
      ∀ V T : ℝ, 0 < V → T ≠ 0 →
        T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) < C.floor ρ V ![T, 0, 0, 0] ∧
        T ^ 2 / (2 * V * (ρ * π * (d / 2) ^ 2)) < T ^ 2 / (2 * V * C.density ρ 0 0) := by
  sorry

end Wake
end

end

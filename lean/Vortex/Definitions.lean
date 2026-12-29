-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

section
namespace Vortex
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def synth (v : ι → H) (q : ι → ℝ) := ∑ i, q i • v i
def leastField (c : ℝ) (v : ι → H) (p : ι → ℝ) : H :=
  synth v ((tensor c v)⁻¹ *ᵥ p)
end Vortex
end

section
namespace Vortex
variable {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def project (S : Submodule ℝ H) [S.HasOrthogonalProjection] (v : ι → H) : ι → H :=
  fun i => S.starProjection (v i)
def dropped (S : Submodule ℝ H) [S.HasOrthogonalProjection] (v : ι → H) : ι → H :=
  fun i => v i - project S v i
end Vortex
end

section
namespace Vortex
def kinetic (ρ : ℝ) (u : Flow) := ρ / 2 * ‖u‖^2
def enstrophy (ω : Flow) := ‖ω‖^2
def dissipation (μ : ℝ) (ω : Flow) := μ * enstrophy ω
def helicity (u ω : Flow) := ⟪u,ω⟫_ℝ
end Vortex
end

section
namespace Vortex
namespace Region
variable (D : Region)
abbrev inside := confined D.set
instance insideComplete : CompleteSpace D.inside :=
  (confined_closed D.isOpen.measurableSet).completeSpace_coe
def potential : Submodule ℝ Flow := sol ⊓ D.outerᗮ
variable {ι : Type*}
end Region
end Vortex
end

section
open scoped ContDiff
namespace Vortex.Covariance
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def crossMatrix (a : Axis → ℝ) : Matrix Axis Axis ℝ :=
  LinearMap.toMatrix' (crossProduct a)
def shear (a : Axis → ℝ) (k : ℝ) : Matrix Six Six ℝ :=
  Matrix.fromBlocks 1 0 ((-k) • crossMatrix a) 1
end Vortex.Covariance
end

section
namespace Vortex
namespace Region
def harmonic (D : Region) := admissible D.set ⊓ D.outer
variable {D : Region} {κ : Type*} [Fintype κ] [DecidableEq κ]
def ExactPeriods (D : Region) (P : Flow →ₗ[ℝ] (κ → ℝ)) : Prop :=
  ∀ u : Flow, u ∈ D.potential ↔ u ∈ admissible D.set ∧ P u = 0
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def coupling (ρ : ℝ) (v : ι → Flow) (e : κ → Flow) : Matrix ι κ ℝ :=
  Matrix.of fun i j => moments ρ v (e j) i
end Region
end Vortex
end

section
namespace Vortex
open Rigid Covariance
namespace Region
variable (D : Region)
def NoPeriods : Prop := admissible D.set ≤ D.outerᗮ
end Region
end Vortex
end

section
namespace Vortex
namespace Region
def core (D : Region) (u : Flow) : Flow :=
  ((Lp.memLp u).indicator D.isOpen.measurableSet.nullMeasurableSet).toLp _
variable {D : Region}
end Region
end Vortex
end

section
namespace Vortex
open scoped ContDiff
namespace Region
variable {D : Region}
def Matched (D : Region) (f : X → X) (φ : X → ℝ) : Prop :=
  ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in D.setᶜ, ⟪grad φ x, grad ψ x⟫_ℝ) = -(∫ x in D.set, ⟪f x, grad ψ x⟫_ℝ)
end Region
end Vortex
end

section
namespace Vortex
def lineIntegral (γ : ℝ → X) (f : X → X) : ℝ :=
  ∫ t in (0:ℝ)..1, ⟪f (γ t), deriv γ t⟫_ℝ
def wire (α : ℝ → X) (x : X) : X :=
  (1/(4*π)) • ∫ t in (0:ℝ)..1,
    (‖x - α t‖^3 : ℝ)⁻¹ • cross (deriv α t) (x - α t)
end Vortex
end

section
namespace Vortex
open scoped ContDiff in
def HasVorticity (u w : Flow) : Prop :=
  u ∈ sol ∧ ∀ f : X → X, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ x, ⟪u x, curl f x⟫_ℝ) = ∫ x, ⟪w x, f x⟫_ℝ
namespace Region
variable {D : Region}
def Inversion (D : Region) : Prop :=
  ∀ w ∈ D.inside, ∃! u : Flow, HasVorticity u w
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def inertia (D : Region) (v : ι → Flow) := gram ℝ (project D.inside v)
def optimum (D : Region) (v : ι → Flow) (p : ι → ℝ) :=
  synth (project D.inside v) ((D.inertia v)⁻¹ *ᵥ p)
def linearImpulse (ρ : ℝ) (v : Axis → Flow) (w : Flow) : Axis → ℝ := (ρ/2) • moments 1 v w
end Region
end Vortex
end

section
namespace Vortex
namespace Cutoff
variable {D : Region} (η : Cutoff D)
def scale : Six → ℝ := Sum.elim (fun _ => 2) (fun _ => 3)
def modeTests (o : X) (i : Six) : Flow :=
  scale i • D.core ((show MemLp (vectorPotential η.value o i) 2 volume from
    (potential_smooth η.smooth o i).continuous.memLp_of_hasCompactSupport
      (potential_compact η.compact o i)).toLp _)
def rotations (o : X) : Axis → Flow := fun i => η.modeTests o (.inl i)
def inertia (o : X) := D.inertia (η.rotations o)
def coupled (o : X) := D.inertia (η.modeTests o)
end Cutoff
end Vortex
end

section
namespace Vortex
namespace Region
variable {κ : Type} {D : Region} {P : Flow →ₗ[ℝ] (κ → ℝ)}
def PotentialExact (D : Region) : Prop :=
  ∀ u ∈ D.potential, ∃ φ, D.PotentialOn u φ
def VanishingPeriods (D : Region) (P : Flow →ₗ[ℝ] (κ → ℝ)) : Prop :=
  ∀ u ∈ admissible D.set, P u = 0 ↔ ∃ φ, D.PotentialOn u φ
end Region
end Vortex
end

section
open scoped ContDiff
namespace Vortex.Region
variable {D : Region} {κ ι : Type}
def PeriodsOn (D : Region) (P : Flow →ₗ[ℝ] (κ → ℝ)) (γ : κ → ℝ → X) : Prop :=
  ∀ u ∈ admissible D.set, ∀ f : X → X, agrees (closure D.set)ᶜ u f →
    ContDiffOn ℝ 1 f (closure D.set)ᶜ → ∀ i, P u i = lineIntegral (γ i) f
def Weyl (D : Region) : Prop :=
  ∀ u ∈ admissible D.set, ∃ f : X → X, agrees (closure D.set)ᶜ u f ∧
    ContDiffOn ℝ 1 f (closure D.set)ᶜ
def GradientOn (D : Region) : Prop :=
  ∀ g ∈ solᗮ, ∀ f : X → X, agrees (closure D.set)ᶜ g f →
    ContDiffOn ℝ 1 f (closure D.set)ᶜ →
    ∃ φ : X → ℝ, ContDiffOn ℝ 1 φ (closure D.set)ᶜ ∧
      Set.EqOn (grad φ) f (closure D.set)ᶜ
structure ExteriorLoop (D : Region) (γ : ℝ → X) : Prop where
  smooth : ContDiff ℝ 1 γ
  exterior : ∀ t, γ t ∈ (closure D.set)ᶜ
  closed : γ 1 = γ 0
end Vortex.Region
end

section
namespace Vortex.Swirl
open scoped RealInnerProductSpace Gradient
def V (u x : E) : E :=
  WithLp.toLp 2 (crossProduct u.ofLp x.ofLp)
def t (R : ℝ) (b x : E) : E :=
  (R ^ 2 - ‖x‖ ^ 2) • V b x
end Vortex.Swirl
end

section
namespace Vortex
open Metric CurlTests
namespace Region
def BallGreen (o : X) (R : ℝ) : Prop :=
  ∀ f : X → X, ContDiff ℝ 1 f → (∀ x, Swirl.div f x = 0) →
    (∀ x : X, ‖x‖ = R → ⟪f x,x⟫_ℝ = 0) →
    ∀ w : Flow, ⇑w =ᵐ[volume] (ball o R).indicator (fun x => f (x-o)) → w ∈ sol
end Region
end Vortex
end

section
namespace Vortex
open Metric
def hillVorticity (R ρ : ℝ) (o : X) (I : Axis → ℝ) (x : X) : X :=
  (15/(4*π*ρ*R^5)) • cross (WithLp.toLp 2 I) (x-o)
end Vortex
end

section
open scoped ContDiff
namespace Vortex.HillTotals
open Metric
def swirlVelocity (R ρ : ℝ) (o L x : X) : X :=
  (105 / (16 * π * ρ * R ^ 7)) • Swirl.t R L (x - o)
end Vortex.HillTotals
end

section
namespace Vortex
open scoped ContDiff
namespace MeasureCurl
structure Polar where
  mass : Measure X
  localFinite : IsLocallyFiniteMeasure mass
  dir : X → X
  measurable : Measurable dir
  unit : ∀ᵐ x ∂mass, ‖dir x‖ = 1
def pairing (m : Polar) (f : X → X) := ∫ x, ⟪f x,m.dir x⟫_ℝ ∂m.mass
def IsCurl (m : Polar) (u : Flow) : Prop :=
  ∀ f : X → X, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ x, ⟪u x,curl f x⟫_ℝ) = pairing m f
def Approximable (f : X → X) (v : Flow) : Prop :=
  ∃ (g : ℕ → X → X) (w : ℕ → Flow) (s : Set X) (C : ℝ),
    IsCompact s ∧ (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n) ∧
      ⇑(w n) =ᵐ[volume] curl (g n) ∧ ∀ x, ‖g n x‖ ≤ s.indicator (fun _ => C) x) ∧
    (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧ Tendsto w atTop (𝓝 v)
structure SplitSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : X) (R : ℝ) (f : X → E) : Prop where
  continuous : Continuous f
  inner : ∃ g : X → E, ContDiff ℝ 1 g ∧ Set.EqOn f g (Metric.closedBall o R)
  outer : ∃ g : X → E, ContDiffOn ℝ 1 g {o}ᶜ ∧ Set.EqOn f g (Metric.ball o R)ᶜ
def CompactDensity : Prop :=
  ∀ (o : X) (R : ℝ), 0 < R → ∀ f : X → X,
    SplitSmooth o R f → HasCompactSupport f → ∀ v : Flow,
    ⇑v =ᵐ[volume] curl f → Approximable f v
def ScalarDensity : Prop :=
  ∀ (o : X) (R : ℝ), 0 < R → ∀ f : X → ℝ,
    SplitSmooth o R f → MemLp f 2 volume → ∀ v : Flow,
    ⇑v =ᵐ[volume] grad f → v ∈ gradients.topologicalClosure
end MeasureCurl
end Vortex
end

section
namespace Vortex
open HillTotals Metric MeasureCurl
namespace SwirlProfile
variable {D : Region} (η : Cutoff D) {R ρ μ : ℝ} {o : X}
def extension (R ρ : ℝ) (o L : X) : X → X :=
  (ball o R).indicator (swirlVelocity R ρ o L)
end SwirlProfile
end Vortex
end

section
namespace Vortex
namespace SwirlProfile
open HillTotals Metric MeasureCurl
structure HillData (R ρ : ℝ) (o I : X) (v w : Flow) : Prop where
  curl : HasVorticity v w
  profile : ⇑w =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I.ofLp)
  even : ∃ H : X → X, agrees (ball o R) v (fun x => H (x-o)) ∧ ∀ y, H (-y) = H y
  energy : kinetic ρ v = 5 * ‖I‖^2 / (14*π*ρ*R^3)
  untwisted : helicity v w = 0
  regular : ∃ (K : NNReal) (h : X → X), LipschitzWith K h ∧ ⇑v =ᵐ[volume] h
end SwirlProfile
end Vortex
end

section
open scoped ContDiff
namespace Vortex.SmoothAxis
structure Rotation (a o : X) (R : ℝ → X → X) : Prop where
  at_zero : R 0 = id
  preserves_volume : ∀ t : ℝ, MeasurePreserving (R t) volume volume
  fixes_axis : ∀ t s : ℝ, R t (o + s • a) = o + s • a
  pullback : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t : ℝ, ContDiff ℝ ∞ (fun z => φ (R t z)) ∧ HasCompactSupport (fun z => φ (R t z))
  chain_rule : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ (t : ℝ) (x : X), HasDerivAt (fun s => φ (R s x))
      ⟪cross a (x - o), grad (fun z => φ (R t z)) x⟫_ℝ t
  continuous_deriv : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Continuous (fun p : ℝ × X =>
      ⟪cross a (p.2 - o), grad (fun z => φ (R p.1 z)) p.2⟫_ℝ)
end Vortex.SmoothAxis
end

section
open scoped RealInnerProductSpace Topology
namespace Vortex
def cpSq (p : ℝ) : ℝ :=
  2 * π^2 / (3 * sin (5*π/(2*p)) * (5:ℝ)^(5/(2*p)) * (2*p-5)^(1-5/(2*p)))
end Vortex
end

section
namespace Vortex
namespace Wake
def weight (p R : ℝ) (o x : X) : ℝ := 1 + (‖x-o‖ / R)^(2*p)
def momentDensity (p : ℝ) (o : X) (w : Flow) (x : X) := ‖x-o‖^(2*p) * ‖w x‖^2
def moment (p : ℝ) (o : X) (w : Flow) := ∫ x, momentDensity p o w x
def globalImpulse (ρ : ℝ) (o : X) (w : Flow) := (ρ/2) • ∫ x, cross (x-o) (w x)
def profileAt (p R c : ℝ) (o e x : X) := (c / weight p R o x) • cross e (x-o)
end Wake
end Vortex
end

section
namespace Vortex
namespace Wake
variable {p R ρ : ℝ} {o e : X} {w : Flow}
def sharp (p ρ Z M : ℝ) := cpSq p * ρ^2 * Z^((2*p-5)/(2*p)) * M^(5/(2*p))
end Wake
end Vortex
end

section
open scoped ContDiff
namespace Vortex.WakeDivergence
open CurlTests
def div (f : X → X) (x : X) : ℝ :=
  ∑ i : Axis, fderiv ℝ f x (unitVec i) i
end Vortex.WakeDivergence
end

section
namespace Vortex
namespace Wake
def Inversion : Prop :=
  ∀ w ∈ sol, Integrable (fun x => ‖w x‖) → Integrable (fun x => ‖x‖ * ‖w x‖) →
    ∃! u : Flow, HasVorticity u w
end Wake
end Vortex
end

section
open scoped ContDiff
namespace Vortex.SphereTest
open CurlTests
def weight (R : ℝ) (x : X) : ℝ :=
  if ‖x‖ ≤ R then 1 else R ^ 3 / ‖x‖ ^ 3
def phi (R : ℝ) (b x : X) : ℝ :=
  -(R ^ 3 / (2 * ‖x‖ ^ 3)) * ⟪b,x⟫_ℝ
def sheet (R : ℝ) (b x : X) : X :=
  if ‖x‖ < R then b else grad (phi R b) x
end Vortex.SphereTest
end

section
namespace Vortex
open MeasureCurl SphereTest Metric
namespace Truncated
variable {o : X} {R ρ : ℝ} {m : Polar} {u : Flow}
def finiteVariation (m : Polar) (o : X) : Prop :=
  Integrable (fun x => ((1 + ‖x-o‖)⁻¹)^2) m.mass
def eff (ρ R : ℝ) (o : X) (m : Polar) : X :=
  (ρ/2) • ∫ x, (weight R (x-o)) • cross (x-o) (m.dir x) ∂m.mass
end Truncated
end Vortex
end

section
open scoped ContDiff
namespace Vortex.Stroke
def Dp (p K ρ I M : ℝ) : ℝ :=
  if I ≠ 0 ∧ 0 < M then
    (|I| ^ 2 / (K * ρ ^ 2 * M ^ (5 / (2 * p)))) ^ (2 * p / (2 * p - 5))
  else 0
section
variable {p K ρ I M Z : ℝ}
end
abbrev timeMeasure (τ : ℝ) : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) τ)
end Vortex.Stroke
end

section
open scoped ContDiff
namespace Vortex.TimeBound
variable {D : Region}
def terminalFloor (η : Cutoff D) (o : X) (ρ : ℝ) (u : Flow) : ℝ :=
  let M := tensor ρ (fun i : Axis => D.kirchhoff (η.tests o) (.inl i))
  let I : Axis → ℝ := η.impulse o ρ u ∘ Sum.inl
  form M I / 2
end Vortex.TimeBound
end

section
open scoped ContDiff
namespace Vortex.Strain
open CurlTests
def derivEntry_mem {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Axis) :
    MemLp (derivEntry f i j) 2 volume := by
  let P : X →L[ℝ] ℝ := EuclideanSpace.proj j
  have h : Continuous (fun x => fderiv ℝ f x (unitVec i)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (P.continuous.comp h).memLp_of_hasCompactSupport
    ((hc.fderiv_apply ℝ (unitVec i)).comp_left (map_zero P))
def gradientL2 {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : DerivTensor :=
  fun i j => (derivEntry_mem hf hc i j).toLp (derivEntry f i j)
def curlL2 {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Flow :=
  (curl_mem hf hc).toLp (curl f)
def Approximable (w : Flow) (G : DerivTensor) : Prop :=
  ∃ (f : ℕ → X → X) (hf : ∀ n, ContDiff ℝ ∞ (f n))
      (hc : ∀ n, HasCompactSupport (f n)),
    (∀ n x, Swirl.div (f n) x = 0) ∧
    (∀ i j, Tendsto (fun n => gradientL2 (hf n) (hc n) i j)
      atTop (𝓝 (G i j))) ∧
    Tendsto (fun n => curlL2 (hf n) (hc n)) atTop (𝓝 w)
def strainCost (μ : ℝ) (G : DerivTensor) : ℝ :=
  2 * μ * ∑ i, ∑ j, ‖symPart G i j‖ ^ 2
end Vortex.Strain
end

section
open MeasureTheory Filter
open scoped ContDiff
namespace Vortex.Strain
open CurlTests
def velocityL2 {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Flow :=
  (hf.continuous.memLp_of_hasCompactSupport hc).toLp f
def VelocityGradient (u : Flow) (G : DerivTensor) : Prop :=
  ∃ (f : ℕ → X → X) (hf : ∀ n, ContDiff ℝ ∞ (f n))
      (hc : ∀ n, HasCompactSupport (f n)),
    (∀ n x, Swirl.div (f n) x = 0) ∧
    (∀ i j, Tendsto (fun n => gradientL2 (hf n) (hc n) i j)
      atTop (𝓝 (G i j))) ∧
    Tendsto (fun n => velocityL2 (hf n) (hc n)) atTop (𝓝 u)
end Vortex.Strain
end

section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Vortex.RigidBody
open CurlTests
def rigidVelocity (V Ω o x : X) : X := V + cross Ω (x - o)
def RigidGradientOn (B : Set X) (G : Strain.DerivTensor) (V Ω o : X) : Prop :=
  ∀ᵐ x ∂volume, x ∈ B → ∀ i j : Axis,
    G i j x = Strain.derivEntry (rigidVelocity V Ω o) i j x
end Vortex.RigidBody
end

section
namespace Vortex.RigidBody
open Stroke MeasureCurl Truncated Wake TimeBound
def TimeMeasurable (w : ℝ → Flow) (τ : ℝ) : Prop :=
  letI : MeasurableSpace Flow := borel Flow
  AEMeasurable w (timeMeasure τ)
variable {τ ρ μ p R W : ℝ} {o : X} {u : Flow}
  {B : ℝ → Set X} {G : ℝ → Strain.DerivTensor} {w : ℝ → Flow}
def rate (μ : ℝ) (B : ℝ → Set X) (G : ℝ → Strain.DerivTensor) (t : ℝ) :=
  fluidStrain μ (B t) (G t)
def input (ρ μ τ : ℝ) (B : ℝ → Set X) (G : ℝ → Strain.DerivTensor) (u : Flow) :=
  fluidEnergy ρ (B τ) u + ∫ t in Set.Icc (0:ℝ) τ, rate μ B G t
structure Extension (τ : ℝ) (B : ℝ → Set X) (G : ℝ → Strain.DerivTensor)
    (w : ℝ → Flow) (u : Flow) : Prop where
  body : ∀ t, MeasurableSet (B t)
  rest : agrees (B τ) u 0
  gradient : ∀ᵐ t ∂timeMeasure τ, Strain.Approximable (w t) (G t) ∧
    ∃ V Ω x, RigidGradientOn (B t) (G t) V Ω x
end Vortex.RigidBody
end

end

# Guide to the proofs

Dave Goel

Read the [comparison file](RegistryChallenge.lean) first. It contains all definitions and the 24 statements, and it does not import the library. In the library the same definitions stand in [one file](Wake/Definitions.lean).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The objects

* `X` is three-dimensional Euclidean space and `Flow` its space of square integrable vector fields. The coordinates 0, 1 and 2 are `x`, `y` and `z`, and `rsq` is the squared distance to the `x`-axis. Equality of fields means equality almost everywhere.
* `sol` is the space of solenoidal fields: those orthogonal to the gradients of all test functions. `admissible S` adds that the curl vanishes away from the closure of `S`, in the weak sense. Vortex sheets are allowed.
* `Cell` is a nonempty open set that is periodic in `x` and bounded in the other directions, with its period and a radius. `Hull` adds a bounded cap in front, which contains the body in the paper. `Hull.base N` is the interior of the union of `N` closed cells in a row and the closed cap at their front end. `Hull.set N a` is this set moved along the axis by `a`. `Hull.Regular` collects the assumptions on the shape: Lipschitz boundaries, a connected periodic exterior, simply connected exteriors of the hulls, and connected exteriors of the two ends. No theorem needs the assumption that the cap contains the body.
* `virtualMass` is the density of the fluid times the Gram matrix of the fields of the four rigid motions that do not depend on `x`: three translations and the rotation about the axis. The field of a motion equals the motion in the set and is orthogonal to all solenoidal fields that vanish there. `Cell.density` is the same matrix for one period, divided by the length. `Cell.IsField` characterizes the periodic fields, and `Cell.exists_unique_field` proves that there is exactly one for each motion.
* `Motion` is a bounded body that moves periodically, and a square integrable solenoidal velocity of a fluid of positive density. The part of the velocity inside the body is periodic, and the flow obeys the integrated energy inequality. The function `load` has four components: thrust, side force, lift and the axial torque of the fluid on the body. The fourth is minus the shaft torque. `mean` is the average over the first `N` periods. `captured` is the part of the impulse that the hull captures, and `capturedForce` is minus this part per unit time.
* `HasImpulse` defines the impulse in the two cases of the paper: vorticity of compact support, tested with a cutoff, or an integrable vorticity with an integrable second moment.
* `growth` is the speed `V` at which the hull grows, `Cell.floor` is the wake-energy term `(2V)⁻¹ Fᵀ m⁻¹ F`, and `Cell.effective` is the effective axial density `1/(m⁻¹)₀₀`.

A division by zero has the value zero in Lean. The theorems have the hypotheses that exclude it where it would matter.

## Theorem 1

The density is a limit from both sides.

*Upper bound.* [Upper](Wake/Upper.lean) constructs a solenoidal field that equals the rigid motion in the hull and the periodic field on the inner cells. By Kelvin's principle its energy is at least that of the field of the hull. [Trim](Wake/Trim.lean) first changes the periodic field by a small amount far from the axis, so that its axial component has zero mean there. [Ramp](Wake/Ramp.lean) and [Flux](Wake/Flux.lean) treat the divergence that a cutoff creates, and [Glue](Wake/Glue.lean) removes it by a field in the exterior of each end. This field comes from the Riesz representation theorem ([Riesz](Wake/Riesz.lean)) and the Poincaré–Wirtinger inequality on bounded connected open sets with the cone property ([Poincare](Wake/Poincare.lean), [Lipschitz](Wake/Lipschitz.lean), [Cone](Wake/Cone.lean)). The inequality is proved in the library.

*Lower bound.* [Lower](Wake/Lower.lean) uses Dirichlet's principle with a periodic test function, cut off near the ends and far from the axis. [Limit](Wake/Limit.lean) combines both bounds.

## Theorems 2 and 3

[TheoremsOneToThree](Wake/TheoremsOneToThree.lean) projects the velocity on the span of the four fields of the hull. The energy of the projection, divided by the time, is the wake-energy term, and the energy inequality gives the bound. The tail defect vanishes under confinement because the velocity is then orthogonal to all solenoidal fields that vanish in the hull. This is the place where `ExteriorTheory` enters. [Impulse](Wake/Impulse.lean) proves that the impulse does not depend on the cutoff. Theorem 3 is the limit of Theorem 2.

## Theorem 4

*No slip.* The condition `NoSlip` speaks only of the surface velocity and of the fluid outside the body. [NoSlip](Wake/NoSlip.lean) continues the surface velocity into the body. It proves that the joined field has a square integrable gradient on all of space, and that the field and its strain in the body are bounded uniformly in time.

*Part (i).* [PeriodicDense](Wake/PeriodicDense.lean) approximates the periodic field by the sum of all translates of one smooth solenoidal field of compact support. The density of such sums follows from a theorem of Liouville type in [Harmonic](Wake/Harmonic.lean). [TestFields](Wake/TestFields.lean) cuts the sum to a finite row that stays behind the body. The row is bounded together with its derivatives, and its support has a volume proportional to `N`. Finite long-time means give infinitely many periods of bounded dissipation. In such a period the Sobolev inequality ([Sobolev](Wake/Sobolev.lean)) and the bound of the gradient by the strain give a time at which the velocity has a small pairing with the row, and the momentum equation carries this to the end of the period ([Viscous](Wake/Viscous.lean)). [TheoremFour](Wake/TheoremFour.lean) concludes. Part (ii) follows from part (i) and the vanishing tail defect.

*Part (iii).* [Growth](Wake/Growth.lean) writes the axial impulse as an integral of the vorticity over a tube that contains hull and body, and applies the Cauchy–Schwarz inequality. For a field with a square integrable gradient on all of space, the squared norm of the curl is at most twice that of the strain. The field that continues the velocity into the body need not be solenoidal there. Its divergence changes the impulse by an amount that the strain bounds as well. [TheoremFourGrowth](Wake/TheoremFourGrowth.lean) applies this at the ends of the periods and at almost every time.

## Theorem 5

The field of a cylinder is explicit: [PerField](Wake/PerField.lean) for the periodic one, and [CrossField](Wake/CrossField.lean) and [Tube](Wake/Tube.lean) for finite cylinders. [TheoremFive](Wake/TheoremFive.lean) uses these fields in Kelvin's principle and inverts the order of the matrices. [Classical](Wake/Classical.lean) adds the closure of the actuator disk and derives the bound of Rankine and Froude, its strict form when the shaft torque is not zero, and the power of a hovering rotor.

## Theorem 6

[TheoremSix](Wake/TheoremSix.lean) contains the algebra of the two axial densities, the comparison with a steady wake and the change of the axis for a cell and for the hull. [Symmetry](Wake/Symmetry.lean) shows that a cell that is symmetric about the axis has no coupling between the axial and the other motions.

*Thin disks.* The library compares the energy of a source for the periodic and for the free problem. The two projections differ by a field that is harmonic near the source ([Isolated](Wake/Isolated.lean)). Such a field has a small pairing with a source of radius `R` in a period of length `l` ([Pairing](Wake/Pairing.lean)), and using this twice bounds the error, relative to the value of the single disk, by `C (R/l)³` ([Comparison](Wake/Comparison.lean)). [Disks](Wake/Disks.lean) passes to the limit of thin spheroids. The value for a single disk is the input `LambDisk`. The same comparison gives `not_sufficient`, which needs no input. Its cells are rows of balls, and [Rows](Wake/Rows.lean) proves that they are regular cells.

## Differences from the paper

- Theorem 1: the paper bounds the correction at the ends with Hardy's inequality and an extension theorem. The library uses the Poincaré–Wirtinger inequality on the part of the exterior of each end inside a large ball, and makes the axial flux zero first.
- Theorem 4 (i): the paper proves the density of periodic test fields with Fourier series. The library uses the theorem of Liouville type.
- Theorem 4: the paper continues the velocity into the body by a smooth solenoidal field. The library continues it by the smooth field that gives the surface velocity. This field need not be solenoidal. The two inequalities between gradient, curl and strain hold without the solenoidal condition.
- Theorem 4 (iii): the paper refers to its Proposition 2. The library proves the estimate directly.
- Theorem 5, finite time: the paper uses the construction for Theorem 1 on the enclosing cylinder. The library uses an explicit flow in a tube.
- Theorem 6, thin disks: the paper uses stream functions. The library compares two projections.
- The energy inequality, the no-slip condition and the weak momentum equation are properties of the flow in the definitions `Motion`, `NoSlip` and `Momentum`. The boundary integrals for force, torque and power do not appear. The function `load` and the power enter through the energy inequality and the balance of impulse. The strain enters through the energy inequality. `NoSlip` makes it the strain of the velocity in Theorem 4, and Theorem 2 needs no such link.
- In Theorem 4 (iii), at the ends of the periods, the regularity at these times is a hypothesis: the velocity has a square integrable gradient there and the surface velocity on the body (`AttainsSurface`).

## What the checks mean

Lean's kernel checks every proof. The [axiom report](PrintAxioms.lean) shows on which axioms the compared theorems rest: propositional extensionality, classical choice and the soundness of quotients, the three standard axioms of Lean. The [audit](AUDIT.md) lists them for each theorem of the [claim map](CLAIM_MAP.tsv). The comparison file repeats the definitions and the 24 statements with open proofs. Comparator checks that the library proves exactly these statements. It cannot compare a Lean statement with the text of the paper. For that, read the definitions and the statements.

The project uses Lean 4.37.1 and Mathlib 4.37.1. The files in `Vortex/` are the part of the [proof library of the companion paper](https://github.com/david44hello/paper_least_energy_and_dissipation_at_given_impulse) that this proof needs. One of them contains an integral adapted from QICLean by Sirui Lu under [Apache 2.0](licenses/QICLean.txt), see the [notice](NOTICE).

Copyright (C) Dave Goel 2026–now. See [LICENSE](../LICENSE).

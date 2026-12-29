<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given two cited results from the literature that are not formalized in this repository (listed below; zero custom Lean axioms). Of the 24 compared statements, 19 need neither of them. The limits of Prandtl, Munk and Cone (Section 5) and the numerical comparisons (Section 6 and Appendix A) are not in Lean.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs of the main theorems. | Passed |
| Comparator | The theorems that are proved are exactly the ones stated in the comparison file. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_wake_energy_and_propulsion_power/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# At Finite Power, No Hull of Fixed Width Keeps a Lasting Share of a Viscous Wake's Momentum

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_wake_energy_and_propulsion_power).

A body moves periodically through a fluid at mean speed `U ≥ 0`. After `N` periods its wake is compared with a hull made of `N` equal cells in a row and a fixed bounded cap at the front, which contains the body in the paper. The hull grows at speed `V > 0`. Its virtual mass measures how much kinetic energy an impulse costs. The theorems bound the mean power from below.

## What is proved

The density `ρ` of the fluid is positive throughout, and so is the growth speed `V` wherever it occurs. The statements use these words:

- A *periodic cell* is a nonempty open set that is periodic along the axis and lies in a cylinder around it. A *regular cell* also has a Lipschitz boundary and a connected periodic exterior.
- A *regular hull* has a regular cell and satisfies the assumptions (i) and (ii) of Section 2.4 of the paper on its shape.
- The *virtual mass* of a set is a matrix: `ρ` times the integrals of the products of its four fields. Each field is a rigid motion in the set and a potential flow outside, so the fluid in the set counts. For a hull, *per unit length* means divided by the length of its `N` cells, without the cap.
- The *density* of a cell is the same matrix for one period, divided by the length of the period.
- A load `F` has four components: thrust, side force, lift and the axial torque of the fluid on the body, which is minus the shaft torque.
- The *wake-energy term* of a load is `(2V)⁻¹ Fᵀ m⁻¹ F`, an energy per unit time, where `m` is the virtual mass per unit length or the density of the cell.

The last column names the cited result that a theorem uses.

| Paper | Lean | Statement | Cited result |
| --- | --- | --- | --- |
| Theorem 1 | `long_hulls` | For a regular hull the virtual mass per unit length converges to the density of one periodic cell. | none |
| Theorem 2, bound | `finite_time` | For `N ≥ 2` and every viscosity, the mean power is at least the thrust power, plus the wake-energy term of the captured force, plus the mean dissipation, minus the kinetic energy at the start divided by the time. The energy at the start is that of the fluid and of the extension into the body, both with the density of the fluid. Nothing is assumed about the support of the vorticity. | none |
| Theorem 2, tail defect | `tail_defect` | Under the impulse balance and for `N ≥ 2`, the captured force is the mean force plus the tail defect minus the impulse at the start, both divided by the time. | none |
| Theorem 2, last statement | `tail_defect_zero` | For a regular hull, under the impulse balance and for `N ≥ 2`, the tail defect vanishes when the vorticity lies in the closed hull. | exterior potentials |
| Theorem 3 | `inviscid_limit` | For a regular hull: the bound with the true mean load, for an inviscid flow that obeys the impulse balance, whose vorticity lies in the closed hull at the ends of all periods `N ≥ 2`, and whose mean power and mean load (forces and axial torque) converge. | exterior potentials |
| Theorem 4 (i) | `viscous_captured` | For a regular hull and a viscous flow with no slip and finite long-time means of power, thrust and dissipation, the captured force tends to zero along a sequence of periods. If it has a limit, the limit is zero and the wake-energy term tends to zero. The mean power is at least the thrust power plus the mean dissipation. | none |
| Theorem 4 (ii) | `viscous_incompatible` | For a regular hull and a viscous flow with no slip: confinement at the ends of all periods `N ≥ 2`, the impulse balance and a nonzero limit of the mean load (forces and axial torque) are incompatible with finite limits of the mean power and the mean dissipation. | exterior potentials |
| Theorem 4 (iii), ends of periods | `endpoint_growth` | For a viscous flow with no slip that obeys the impulse balance, with vorticity in the closed hull, a square integrable gradient and no slip at the ends of all periods `N ≥ 2`: if the mean thrust has a nonzero limit, the dissipation at the ends of the periods grows at least linearly. | none |
| Theorem 4 (iii), almost all times | `cycle_growth` | For a viscous flow with no slip whose vorticity lies, at almost every time `t` of the `N`-th period, in a tube of fixed radius around the axis, which reaches from a fixed distance ahead of the body to a distance proportional to `N` behind it: if the axial impulse grows at least linearly (the lower limit of its modulus divided by `t` is positive), the dissipation per period grows at least linearly, and the mean dissipation is infinite. | none |
| Theorem 5, density | `cylinder_bound` | A cell inside a cylinder of radius `R` has at most the density of the cylinder, `diag(ρA, 2ρA, 2ρA, ρAR²/2)` with `A = πR²`. | none |
| Theorem 5, inviscid bound | `cylinder_inviscid` | Under the hypotheses of Theorem 3 and for a cell inside the cylinder: the explicit bound with thrust, side force, lift and shaft torque. | exterior potentials |
| Theorem 5, finite time | `cylinder_finite` | If all hulls with `N ≥ 2` cells lie in the cylinder, the virtual mass divided by the length of the `N` cells, without the cap, is at most `1 + C/N` times the density of the cylinder. So the bound of Theorem 2 holds with `(1 + C/N)⁻¹` times the explicit terms, at the captured force. For each growth speed these differ from the explicit terms by at most a multiple of `‖F‖²/N`, where `F` contains force and torque. | none |
| Theorem 5, reference axis | `axis_shift`, `axis_shift_hull` | A sideways shift of the reference axis, or of the cell, changes the density by a congruence. The wake-energy term stays the same when the load is transformed by the transposed matrix. This is the usual rule for the torque, which is not derived in Lean. Both hold for the periodic cell and for the hull with `N ≥ 1` cells. | none |
| Theorem 6, two loads | `axial_floor`, `free_floor` | The least wake-energy term at given thrust: with zero side forces and torque it is governed by the effective axial density, with free side forces and torque by the axial density. | none |
| Theorem 6, order | `density_order`, `axisymmetric_density` | For a cell inside a cylinder of radius `R`: effective axial density ≤ axial density ≤ `ρπR²`. The first two agree for a cell that is symmetric about the axis. | none |
| Theorem 6, thin disks | `thin_disks` | For a period `l > 4R`, the axial density of a row of oblate spheroids of radius `R` does not increase when they get thinner. Its limit is `(4/3π) St (1 + O(St³)) ρπR²` with `St = 2R/l` and one constant for all such `R` and `l`. | thin disk |
| Theorem 6, comparison | `pulsed_criterion` | At the same nonzero thrust and growth speed, a periodic wake is compared with the steady cylindrical wake of a nozzle. For zero side forces and torque its wake-energy term is smaller if and only if its effective axial density is larger. For free side forces and torque its least wake-energy term is smaller if and only if its axial density is larger. In both cases the cylinder around the wake is wider than the nozzle. | none |
| Theorem 6, comparison | `not_sufficient` | A wider wake is not enough: for every radius and every nozzle there is a regular cell, symmetric about the axis, whose closure reaches the radius and has a larger term than the steady wake at every nonzero thrust, with zero or with free side forces and torque. | none |
| Section 2 | `Cell.exists_unique_field`, `Cell.density_form`, `Cell.density_posDef` | The density of a cell is well defined and positive definite. The period times its quadratic form is twice the kinetic energy of one period. | none |

All names are in the namespace `Wake`. These 24 statements are the ones in the [comparison file](RegistryChallenge.lean). The library also proves two [classical limits](Wake/Classical.lean) of Section 5 from Theorem 5 and the closure of the actuator disk: the bound of Rankine and Froude, for positive mean speed and positive mean power, and the power of a hovering rotor.

## Cited results

Two results of other authors are not proved here. Each is a hypothesis with a name, and each theorem that uses it shows it in its statement.

- **Exterior potentials**, `ExteriorTheory`. Let a bounded open set have a Lipschitz boundary and a simply connected exterior. Then a square integrable solenoidal field on space whose curl vanishes in the exterior is there the gradient of a smooth potential `φ` with `φ/(1+|x|)` square integrable. Such a gradient is a limit of gradients of test functions. Sources: G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*, 2nd edition, Springer, 2011; V. Girault and P.-A. Raviart, *Finite Element Methods for Navier–Stokes Equations*, Springer, 1986. It is used in four statements: `tail_defect_zero`, `inviscid_limit`, `viscous_incompatible` and `cylinder_inviscid`, and in the classical limits, which rest on the last one.
- **Thin disk**, `LambDisk`. The virtual mass of an oblate spheroid of radius `R` in axial motion tends to `(8/3)ρR³` when its thickness tends to zero. Source: H. Lamb, *Hydrodynamics*, 6th edition, Cambridge University Press, 1932, §108. It is used only in `thin_disks`.

No step of the paper's own proofs is assumed. The two propositions that the paper quotes from its companion paper are not hypotheses either. The library proves the parts that the theorems need.

## How the flow is described

The theorems do not construct a flow. As in the paper, they hold for every body and flow with the properties of its Section 2. In Lean these are

- `Motion`: a bounded body that moves periodically, a square integrable solenoidal velocity whose part inside the body is periodic, the load, the power, the strain, and the energy inequality at the ends of the periods. Load, power and dissipation rate are locally integrable in time.
- `NoSlip`, for Theorem 4: the no-slip condition in its weak form. A smooth field `v`, periodic in the frame of the body, gives the surface velocity. At almost every time there are smooth fields of compact support that agree with `v` near the body and converge outside the body to the velocity of the fluid, together with their gradients. The library proves from this that velocity and surface velocity form one field with a square integrable gradient on all of space and with uniform bounds in the body ([NoSlip](Wake/NoSlip.lean)).
- `Momentum`, for Theorem 4 (i) and (ii): the momentum equation in its weak form, for solenoidal test fields that stay in the fluid.
- `ImpulseBalance`: the balance of impulse of Section 2, wherever the paper assumes it.
- `Hull.Regular`: a regular cell, and the assumptions (i) and (ii) of the paper on the shape of the hull.

That solutions of the Euler or Navier–Stokes equations have these properties is not proved in Lean.

## What is not in Lean

- The swirl estimates for propellers beyond the strict inequality in `rankine_froude`, and the limits of Prandtl, Munk and Cone in Section 5.
- Section 6 and Appendix A: all numbers, data and computations.
- The remarks between the theorems, for example on smooth flows and analyticity.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, Bash and Python 3. Then run in this folder:

```sh
scripts/check.sh
```

The script compares the files with their hashes, builds the library and checks the axioms of all theorems of the [claim map](CLAIM_MAP.tsv). Its last line is `PASS mapped declarations and kernel dependencies`. To compare the statements with the proved theorems, run afterwards:

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator
```

It ends with `Your solution is okay!`. The first part of the line lets Lake find nanoda, which comes with Lean. The open proofs in [RegistryChallenge.lean](RegistryChallenge.lean) are intentional.

The [guide](WHAT_TO_READ.md) explains the definitions and the proofs. The [audit](AUDIT.md) lists the axioms of each theorem.

Copyright (C) Dave Goel 2026–now. All rights reserved for the original material. See the [license](../LICENSE) and the [third-party notice](NOTICE).

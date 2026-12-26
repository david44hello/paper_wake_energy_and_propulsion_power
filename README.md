# At Finite Power, No Hull of Fixed Width Keeps a Lasting Share of a Viscous Wake's Momentum

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/QSCDN.NLBPB  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25660634  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25660633

## Abstract

A propeller that pulls a load, a hovering rotor or a lifting wing leaves momentum and angular momentum behind in its wake, and this costs power. We bound this power from below for rigid or deforming bodies whose motion repeats periodically, directly from the three-dimensional incompressible Euler and Navier-Stokes balances. The wake is compared with a hull made of N equal cells, and we prove that the virtual mass of the hull per unit length converges to that of one periodic cell as N → ∞. Three results follow. First, after any finite number of periods the mean power obeys an exact lower bound in terms of the part of the wake impulse that the hull captures. Second, for an inviscid flow whose vorticity stays in the hull and whose long-time means exist, the bound holds in the limit with the true mean force and torque; for a cylindrical wake it is explicit, and it contains a term for the shaft torque. With the actuator-disk closure it gives the limits of Rankine and Froude and of a hovering rotor. A separate projection on the lift gives, with the lifting-sheet closure, those of Prandtl, Munk and Cone. Third, viscosity sets an obstruction: when the mean power, thrust and dissipation are finite, the force that a hull of fixed width captures tends to zero along a sequence of periods, and it cannot have a nonzero limit. So in the long run no such hull keeps a lasting share of the momentum that the body hands to a viscous fluid. With the closure of Rankine and Froude, the explicit bound lies below the measured power in all 27,463 thrust-producing operating points of the UIUC propeller database; this comparison is an estimate, because the bound is proved for inviscid flow and because the radius and the speed of the far wake were not measured.

## Contents

- `paper/wake_energy_and_propulsion_power_v1.pdf`: the paper (v1, 17 pages).
- `paper/wake_energy_and_propulsion_power_v1.tex`: its LaTeX source.
- `paper/fig1_propellers.pdf, paper/fig2_periodic_train.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:05:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981703** (`2026-12-26 16:21:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

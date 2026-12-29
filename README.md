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
- `lean/`: Lean 4 formalization (`RegistryChallenge.lean`, `RegistrySolution.lean`, `Wake/`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, `scripts/check.sh`).
- `LICENSE`: copyright and licensing terms.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_wake_energy_and_propulsion_power/tree/main/lean

The `lean/` folder contains a Lean 4 formalization of all main theorems of version 1 of the paper (`24` compared statements, checked with Lean 4, `nanoda`, and `lake comparator`, with no custom axioms and no step of the paper's own proofs assumed). Two cited results from the literature are supplied as explicit named hypotheses rather than proved in this repository: exterior potentials on Lipschitz domains (`ExteriorTheory`, Galdi 2011; Girault–Raviart 1986, used in 4 statements) and the thin-disk virtual mass limit (`LambDisk`, Lamb 1932 §108, used in 1 statement); `19` of the `24` compared statements use neither hypothesis. The limits of Prandtl, Munk and Cone (Section 5) and the numerical comparisons (Section 6 and Appendix A) are not in Lean (details in [`lean/README.md`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/lean/README.md) and [`lean/WHAT_TO_READ.md`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/lean/WHAT_TO_READ.md)).

## License

- The paper (`paper/`) and original Lean 4 files (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/LICENSE).
- Material adapted from QICLean in `lean/Vortex/External/Reflection.lean` retains its original Apache-2.0 license; see [`lean/NOTICE`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/lean/NOTICE) and [`lean/licenses/QICLean.txt`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/lean/licenses/QICLean.txt).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:05:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981703** (`2026-12-26 16:21:57 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (112 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-29 23:09:19 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 23:09 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

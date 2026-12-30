# At Finite Power, No Hull of Fixed Width Keeps a Lasting Share of a Viscous Wake's Momentum

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/QSCDN.NLBPB  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25772317  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25660633

## Abstract

A propeller that pulls a load, a hovering rotor or a lifting wing leaves momentum and angular momentum behind in its wake, and this costs power. We bound this power from below for rigid or deforming bodies whose motion repeats periodically, directly from the three-dimensional incompressible Euler and Navier-Stokes balances. The wake is compared with a hull made of N equal cells, and we prove that the virtual mass of the hull per unit length converges to that of one periodic cell as N → ∞. Three results follow. First, after any finite number of periods the mean power obeys an exact lower bound in terms of the part of the wake impulse that the hull captures. Second, for an inviscid flow whose vorticity stays in the hull and whose long-time means exist, the bound holds in the limit with the true mean force and torque; for a cylindrical wake it is explicit, and it contains a term for the shaft torque. With the actuator-disk closure it gives the limits of Rankine and Froude and of a hovering rotor. A separate projection on the lift gives, with the lifting-sheet closure, those of Prandtl, Munk and Cone. Third, viscosity sets an obstruction: when the mean power, thrust and dissipation are finite, the force that a hull of fixed width captures tends to zero along a sequence of periods, and it cannot have a nonzero limit. So in the long run no such hull keeps a lasting share of the momentum that the body hands to a viscous fluid. With the closure of Rankine and Froude, the explicit bound lies below the measured power in all 27,463 thrust-producing operating points of the UIUC propeller database; this comparison is an estimate, because the bound is proved for inviscid flow and because the radius and the speed of the far wake were not measured.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_wake_energy_and_propulsion_power/tree/main/lean

**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.** All six main theorems of the paper (Theorems 1–6; 24 compared statements in `RegistryChallenge.lean`, of which 19 are proved unconditionally and 5 are proved given two cited external results from the literature, plus the Rankine–Froude and hovering-rotor limits in `Wake/Classical.lean`) are proved in Lean 4 (`v4.37.1`) using only Lean's three standard axioms, with no custom axioms, no unchecked numerical inputs, and no steps of this paper's own proofs assumed. The two cited external results—which are supplied as explicit named hypotheses and are not proved in this repository—are exterior potential theory on bounded Lipschitz domains with simply connected exterior (`ExteriorTheory`, Galdi 2011; Girault and Raviart 1986, used in 4 compared statements) and the broadside thin-disk virtual mass (`LambDisk`, Lamb 1932, §108, used in `thin_disks`). The limits of Prandtl, Munk, and Cone (Section 5), the propeller swirl estimates beyond the strict inequality in `rankine_froude` (Section 5), and all numerical and UIUC empirical comparisons (Section 6 and Appendix A) are not formalized in Lean. Lean 4 and `nanoda` checked the proofs, and `lake comparator` confirmed the 24 proved theorems match their Lean statements in `RegistryChallenge.lean` (Comparator does not check statements against the paper prose). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_wake_energy_and_propulsion_power/

## Contents

- `paper/wake_energy_and_propulsion_power_v2.pdf`: the paper (v2, 18 pages).
- `paper/wake_energy_and_propulsion_power_v2.tex`: its LaTeX source.
- `paper/fig1_propellers.pdf, paper/fig2_periodic_train.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:05:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981703** (`2026-12-26 16:21:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 23:35:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982224** (`2026-12-30 00:04:34 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_wake_energy_and_propulsion_power/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (112 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-29 23:09:19 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 23:09 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

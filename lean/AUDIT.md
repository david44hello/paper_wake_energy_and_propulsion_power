# Kernel audit of the wake theorems

Lean reports the kernel dependencies of 26 declarations. The comparator checks 24 of their statements.

Explicit mathematical hypotheses remain in the types. See CLAIM_MAP.tsv and WHAT_TO_READ.md.

| Declaration | Claim map lines | Kernel axioms |
| --- | --- | --- |
| `Wake.Cell.density_form` | 3 | Classical.choice, Quot.sound, propext |
| `Wake.Cell.density_posDef` | 4 | Classical.choice, Quot.sound, propext |
| `Wake.Cell.exists_unique_field` | 2 | Classical.choice, Quot.sound, propext |
| `Wake.axial_floor` | 19 | Classical.choice, Quot.sound, propext |
| `Wake.axis_shift` | 17 | Classical.choice, Quot.sound, propext |
| `Wake.axis_shift_hull` | 18 | Classical.choice, Quot.sound, propext |
| `Wake.axisymmetric_density` | 22 | Classical.choice, Quot.sound, propext |
| `Wake.cycle_growth` | 13 | Classical.choice, Quot.sound, propext |
| `Wake.cylinder_bound` | 14 | Classical.choice, Quot.sound, propext |
| `Wake.cylinder_finite` | 16 | Classical.choice, Quot.sound, propext |
| `Wake.cylinder_inviscid` | 15 | Classical.choice, Quot.sound, propext |
| `Wake.density_order` | 21 | Classical.choice, Quot.sound, propext |
| `Wake.endpoint_growth` | 12 | Classical.choice, Quot.sound, propext |
| `Wake.finite_time` | 6 | Classical.choice, Quot.sound, propext |
| `Wake.free_floor` | 20 | Classical.choice, Quot.sound, propext |
| `Wake.hovering` | 27 | Classical.choice, Quot.sound, propext |
| `Wake.inviscid_limit` | 9 | Classical.choice, Quot.sound, propext |
| `Wake.long_hulls` | 5 | Classical.choice, Quot.sound, propext |
| `Wake.not_sufficient` | 25 | Classical.choice, Quot.sound, propext |
| `Wake.pulsed_criterion` | 24 | Classical.choice, Quot.sound, propext |
| `Wake.rankine_froude` | 26 | Classical.choice, Quot.sound, propext |
| `Wake.tail_defect` | 7 | Classical.choice, Quot.sound, propext |
| `Wake.tail_defect_zero` | 8 | Classical.choice, Quot.sound, propext |
| `Wake.thin_disks` | 23 | Classical.choice, Quot.sound, propext |
| `Wake.viscous_captured` | 10 | Classical.choice, Quot.sound, propext |
| `Wake.viscous_incompatible` | 11 | Classical.choice, Quot.sound, propext |

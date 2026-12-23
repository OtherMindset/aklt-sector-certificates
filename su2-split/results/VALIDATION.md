# Validation of the SU(2) split against sectors already certified whole

Runs of 22 Dec 2026 (Claude Opus 5.5), code `su2split.py` (first version, before the streaming edit, which
changed only how blocks are returned). For each sector the exact builder's whole S^z = 0 pencil (B, C/rho)
was compared with the highest-weight blocks (B_J, C_J/rho) of the split.

| Sector | n | sum of block orders | exact nullity, whole | sum of block nullities | comparison |
|---|---|---|---|---|---|
| mm-mm | 83 | 83 | 7 | 7 | characteristic polynomial of B^-1 C equal to the product over J (exact, rational) |
| (mm,mm)\|mm | 83 | 83 | 7 | 7 | same, equal |
| mp-mp | 194 | 194 | 20 | 20 | same, equal |
| mm-x | 342 | 342 | 32 | 32 | same, equal |
| x-mp | 552 | 552 | 58 | 58 | floating spectra agree to 1.2e-14 (largest eigenvalue below 1: 0.027137) |
| (mm,x)\|mp | 552 | 552 | 58 | 58 | floating spectra agree to 2.2e-15 (0.042873) |
| (mp,pm)\|mp | 824 | 824 | 84 | 84 | floating spectra agree to 1.2e-14 (0.043359) |

Block sizes for mm-mm and (mm,mm)|mm: J = 0..5 with orders 9, 24, 24, 17, 7, 2. All B_J and C_J computed
with `full=True` (every block pair computed, none mirrored) were exactly symmetric.

The exact polynomial identity is what the reduction lemma predicts: in the basis f^J h (h a basis of the
highest-weight vectors of spin J), the S^z = 0 forms are the direct sums of (2J)! B_J and (2J)! C_J.

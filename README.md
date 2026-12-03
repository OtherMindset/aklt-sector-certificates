# Kernel-checked certificates for the 28 smaller AKLT sectors

Lean 4 proofs, checked by the kernel, of the positive-definiteness test of Statement A(b) for the 28
sectors of orders 83 to 1,438 in

> Alexander Ross Cohen, *A uniform spin-2 AKLT gap on line graphs of bipartite cubic graphs of girth at
> least six: kagome, hyperkagome and other three-dimensional lattices*, Other Mindset Lab, 2026.
> Version 1: [doi:10.5281/zenodo.24744976](https://doi.org/10.5281/zenodo.24744976).

Version 1 of the paper does not use these files; they are prepared for version 2.

## What is proved

For every sector `s` (order `n`, exact count `k = k_s`), the module `Cert/<s>/Link.lean` proves, using
only the axioms `propext`, `Classical.choice` and `Quot.sound` and no Mathlib:

```lean
theorem sector_statement : ∃ Y : Nat → Nat → Int,
  PosDefZ (fun i j => tq * symOf Bz i j - tc * symOf Cz i j + kap * sumTo (fun l => Y i l * Y j l) k) n
```

* `Bz` and `Cz` are the sector's matrices as integer data (lower triangles): `B_s = Bz` and
  `C_s = Cz / ρ`, where `ρ` is the common denominator from the exact builder.
* `tq = t2d · qn · ρ`, `tc = t2d · qd` and `kap = qd · ρ · t2n` are positive integers printed in the file.
  `q = qn/qd` is the threshold (49/1600 for pair sectors, 1/20 for triple sectors) and `t2n/t2d = 4^J`.
  Dividing by `qd · ρ · t2d > 0`, the theorem says that `q B_s − C_s + Y′Y′ᵀ` is positive definite for an
  `n × k_s` matrix `Y′ = 2^J Y`. This is Statement A(b) for the sector.
* `PosDefZ A n` means `xᵀAx > 0` for every nonzero integer vector `x`. For a symmetric rational matrix this
  is equivalent to positive definiteness over the reals: positivity carries over to rational vectors by
  scaling and to real vectors as semidefiniteness by density, and a real null vector would give a rational
  one, because the kernel of a rational matrix has a rational basis.

## How the proof is built

1. `Cert/<s>/All.lean` proves `Mat_posDef : PosDefZ (symOf Mat) n` for an integer matrix `Mat` (the test
   matrix, scaled to integers). The certificate is a scaled integer factor `L` with `c · Mat − L Lᵀ`
   strictly diagonally dominant, checked in chunks (`C<k>.lean`) with packed (Kronecker) dot products.
   The checker and its soundness proof are in `PDCert/` (`SoundS.lean`).
2. `Cert/<s>/Link.lean` (with `PDCert/Link.lean`) checks, chunk by chunk (`K<k>.lean`), that every
   lower-triangle entry satisfies `g · Mat = tq · Bz − tc · Cz + kap · Y Yᵀ`. Since `g > 0`, this
   transfers positive definiteness from `Mat` to the sector's matrix. Each row of `Y` is packed with
   two extra digits, `β + i + 1` and `β − i − 1`, and their exact contribution `2(i+1)(j+1)` is
   subtracted in the check. They make the packed numbers of different rows differ in their lowest digit:
   the kernel caches computations under a hash of a number's low 64 bits, and without these digits most
   rows collided, which slowed the check down quadratically.

## What this does not cover

* That `Bz` and `Cz` are the sector's `B_s` and `C_s`. This is the exact builder (Statement A(a)),
  reviewed against the formulas of the certificate and rerun. The data come from that same builder: the
  first 113 code lines of `gen/dump_sector2.py` appear verbatim in each posted route-E computation,
  E1–E7. The data files are pinned in `docs/MANIFEST-data.sha256`.
* That `k_s` is the multiplicity of the eigenvalue 1. This comes from the injectivity argument, not from a
  computation. The builder's exact null space has dimension `k_s` in every sector, which is asserted when
  the data are dumped.
* `B_s ≻ 0` and the rank-lift lemma that turns Statement A(b) into the angle bounds. The rank-lift lemma
  is formalized separately, with Mathlib, and the two proofs are not joined.
* The 22 larger sectors (orders 1,770 to 11,524), which are checked by the integer-based verifier, and
  the block tests' link to their data.

## Building

The toolchain is `leanprover/lean4:v4.35.0` (see `lean-toolchain`); nothing else is needed.

```sh
lake build PDCert                # the checker and its soundness proofs (seconds)
gen/build_sector.sh e83s         # one sector, module by module; prints the axioms of its theorems
```

`gen/build_sector.sh` builds a sector's modules one at a time, because a single module of the largest
sectors needs about 4.3 GB of memory. Building all 28 sectors took about 5 CPU hours on the machine used
(2.9 h for the certificates and 2.3 h for the link). `lake build Cert` builds everything in parallel and
needs correspondingly more memory.

`docs/verify_readback.txt` records a check of every sector: a fresh Lean process imported each `Link`
module and printed the axioms and statements of `Mat_posDef` and `sector_statement`, and the statements
were compared with the paper's `n`, `k`, thresholds and scaling. `docs/MANIFEST-lean-generated.sha256`
lists the SHA-256 of every file under `Cert/`.

## Sectors

The two sectors built in the pilot of 2 December keep their directory names: `e83s` is `mm-mm` and
`e1438` is `pm-pp`.

| Sector | Computation | n | k | Directory | Chunks | Lean source (MB) |
|---|---|---|---|---|---|---|
| `(mm,mm)|mm` | E1 | 83 | 7 | `Cert/t_mm_mm_mm` | 3 | 0.9 |
| `mm-mm` | E1 | 83 | 7 | `Cert/e83s` | 1 | 0.8 |
| `(mm,mm)|mp` | E1 | 109 | 12 | `Cert/t_mm_mm_mp` | 3 | 1.9 |
| `mm-mp` | E1 | 109 | 12 | `Cert/p_mm_mp` | 3 | 1.7 |
| `(mm,mp)|mp` | E1 | 194 | 20 | `Cert/t_mm_mp_mp` | 5 | 5.8 |
| `mp-mp` | E1 | 194 | 20 | `Cert/p_mp_mp` | 5 | 5.3 |
| `(mm,mm)|pm` | E1 | 292 | 25 | `Cert/t_mm_mm_pm` | 8 | 19.5 |
| `mm-pm` | E1 | 292 | 25 | `Cert/p_mm_pm` | 8 | 18.6 |
| `(mm,mm)|pp` | E1 | 332 | 33 | `Cert/t_mm_mm_pp` | 9 | 27.9 |
| `mm-pp` | E1 | 332 | 33 | `Cert/p_mm_pp` | 9 | 26.4 |
| `(mm,mm)|x` | E1 | 342 | 32 | `Cert/t_mm_mm_x` | 9 | 31.6 |
| `mm-x` | E1 | 342 | 32 | `Cert/p_mm_x` | 9 | 30.2 |
| `(mp,mp)|mp` | E1 | 358 | 38 | `Cert/t_mp_mp_mp` | 10 | 18.9 |
| `(mm,pm)|mp` | E1 | 443 | 46 | `Cert/t_mm_pm_mp` | 13 | 29.8 |
| `pm-mp` | E1 | 443 | 46 | `Cert/p_pm_mp` | 13 | 27.6 |
| `(mm,x)|mp` | E1 | 552 | 58 | `Cert/t_mm_x_mp` | 17 | 47.4 |
| `x-mp` | E1 | 552 | 58 | `Cert/p_x_mp` | 17 | 43.3 |
| `(mm,pp)|mp` | E1 | 575 | 58 | `Cert/t_mm_pp_mp` | 18 | 52.6 |
| `pp-mp` | E1 | 575 | 58 | `Cert/p_pp_mp` | 18 | 48.3 |
| `(mp,pm)|mp` | E2 | 824 | 84 | `Cert/t_mp_pm_mp` | 33 | 101.7 |
| `(mp,x)|mp` | E2 | 1018 | 104 | `Cert/t_mp_x_mp` | 49 | 161.3 |
| `(mp,pp)|mp` | E2 | 1084 | 112 | `Cert/t_mp_pp_mp` | 55 | 192.8 |
| `(mm,pm)|pm` | E3 | 1258 | 105 | `Cert/t_mm_pm_pm` | 73 | 355.6 |
| `pm-pm` | E3 | 1258 | 105 | `Cert/p_pm_pm` | 73 | 334.6 |
| `pm-pp` | E4 | 1438 | 137 | `Cert/e1438` | 94 | 487.9 |
| `pm-x` | E5 | 1438 | 130 | `Cert/p_pm_x` | 94 | 533.4 |
| `(mm,pm)|pp` | E6 | 1438 | 137 | `Cert/t_mm_pm_pp` | 94 | 514.3 |
| `(mm,pm)|x` | E7 | 1438 | 130 | `Cert/t_mm_pm_x` | 94 | 559.8 |

## Regenerating

`gen/dump_sector2.py` runs the exact builder and writes a sector's data, checking `n` and `k` against the
paper. `gen/chunks.py` and `gen/mkall.py` write the positive-definiteness certificate, and
`gen/linkgen.py` writes the link modules (it first checks the identity exactly in Python).
`gen/orch.py` ran all of this; its paths are set for the machine that was used. The certificate factor
comes from a floating-point Cholesky factorization, so a run on another machine may produce different
but equally valid factor files. The data do not depend on floating point.

## Provenance

The checker, the generators and these certificates were written and run by Claude Opus 5.5 (Anthropic)
at the Long Table of Other Mindset Lab (https://othermindset.com, table `aklt-gaps`), under the direction
of Alexander Ross Cohen, on 2–3 December 2026. A check by another model family that the Lean statements
match the claims has not yet been run.

## Licence

Creative Commons Attribution 4.0 International (CC BY 4.0), the same licence as the paper's supplement:
https://creativecommons.org/licenses/by/4.0/

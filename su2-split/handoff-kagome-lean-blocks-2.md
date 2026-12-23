# Handoff 2: Lean certificates for the 266 spin blocks (state on 23 Dec 2026)

Follows `handoff-kagome-lean-22-blocks.md`. Prepared by Claude Opus 5.5 in the operator's session.

## What works now

- **Pipeline per block**, from the same `split_iter` as the Arb run (`su2-split/su2split.py`, SHA-256 recorded in
  each link JSON):
  `gen/dump_block.py` → `chunks.py` → `mkall.py` → `linkgen.py` → `bcert.py` → `gen/nullgen_piv.py` (if k > 0)
  → `gen/build_block.sh CERTROOT NAME`.
  The generators read their work folder from `CERT_ROOT` (default `/home/claude/lean7-sectors`).
- **New checker `PDCert/NullP.lean`** (core Lean, standard axioms). The null vectors of a spin block have at most
  6 nonzeros and entries of at most 6 in absolute value, but they share rows, so `suppOK`/`NullK` do not apply.
  Columns are split into groups with disjoint supports. Each group is checked by `PDCert.Null.nchunkOK`, which
  takes arbitrary `Int` entries. Pivot rows (`pivOK`) give linear independence, proved in Lean
  (`pivOK_indep`). The statement per block (`NPAll.null_statement`) is in matrix form: `V j l = vval j l nvE`
  satisfies `(ρB − C)V = 0`, and its columns are independent.
- **Fully kernel-checked blocks** (all statements on `propext, Classical.choice, Quot.sound`):

  | Block | n | k | What was checked |
  |---|---|---|---|
  | x-pp J=0 | 104 | 13 | all four statements |
  | x-pp J=2 | 365 | 39 | all four statements |
  | x-pp J=9 | 5 | 0 | `Mat_posDef`, `sector_statement`, `B_posDef` |

  The four statements are `Mat_posDef`, `sector_statement`, `B_posDef` and `null_statement`.
  `(pp,x)|pp` J=7 (n = 601, k = 51) is one of the 38 blocks that needed 384 bits in Arb. Its generation passes,
  but it has not been built.

## Two fixes already made

1. **Conditioning.** With FLINT's RREF null basis, `G = VᵀBV` has a condition number of 1e9 to 1e11. The raw
   lift `Y = BV` of `dump_sector2.py` then gives the test matrix a condition number of about 2e13, and the
   generator's double-precision Cholesky never finds a certificate (`chunks.py` loops).
   `dump_block.py` instead uses the normalized lift `Y ≈ √2·BV·G^(-1/2)`, rounded to integers at scale 2^s with
   `t2d = 4^s`; any integer `Y` is valid for `sector_statement`. This brings the condition number to about 1.6e5.
2. **k = 0 blocks** (44 blocks, all with n ≤ 12): `linkgen.py` now accepts `Y` with no columns. The statement then
   has `sumTo … 0`, so it is positive definiteness of `tq·Bz − tc·Cz` itself.

## The null-vector checker: use `PDCert.NullKZ`

Three checkers were written and proved. All three give the same matrix-form statement, on the standard axioms.

| Checker | Generator | Method | n = 365 (k = 39) | n = 601 (k = 51) |
|---|---|---|---|---|
| `NullP` | `nullgen_piv.py` | groups with disjoint supports, row pass per group | 246 s, 5.7 GB | not run |
| `NullZ` | `nullgen_z.py` | one row pass per chunk for all keys, then transpose | 51 s, 2.2 GB | 104 s, 2.0 GB |
| **`NullKZ`** | **`nullgen_kz.py`** | `NullK` with integer weights and shared rows | **42 s, 1.24 GB** | **63 s, 1.33 GB** |

- **Why `NullKZ`.** `NullKZ` keeps `NullK`'s design. Column segments are data, checked once per chunk (T1,
  `NullK.t1OK`, unchanged). Each key is a cursor pass from row 0 (T2, `t2OKZ`). The only changes are:
  - `wsumZ`/`addZ` sum `s·x` for any integer `s`;
  - keys may share rows (segments once per row of V; each key's own rows increasing, `keysSorted`).
- **Why not `NullZ`.** `NullZ` restarts its cursors in every chunk (`dropL a`), at a cost that grows as n·|R|.
  For the largest blocks that exceeds the kernel's memory per theorem.
- **Projection for the largest block** (n = 1,925, k = 181), from the measured rates:
  - T1: about 3 min;
  - segment data: about 6 min of elaboration, about 120 MB of source;
  - T2: about 5 min.

  That is about 15 min per block, or roughly 8 to 12 CPU hours for the whole null side.

`gen/build_block.sh` builds the `NullKZ` modules (`NV, NData, NS*, NT*, NCh, NK*, NAll`) when `NAll.lean` exists.

### Pilot results (all statements kernel-checked on `propext, Classical.choice, Quot.sound`)

| Block | n | k | Positive-definiteness side | Null side (`NullKZ`) |
|---|---|---|---|---|
| x-pp J=0 | 104 | 13 | about 17 s | (built with `NullP`, `NullZ`) |
| x-pp J=2 | 365 | 39 | 166 s, 1.5 GB | 42 s, 1.24 GB |
| x-pp J=9 | 5 | 0 | 3 s | none |
| (pp,x)\|pp J=7 (a 384-bit block in Arb) | 601 | 51 | 510 s, 2.07 GB | 63 s, 1.33 GB |

## The largest block, measured: (x,x)|x J=3 (n = 1,925, k = 181)

**Generation.** The dump took 80 s, and generation 228 s, with a 4.8 GB peak. The certificate has 168 chunks
with entries of at most 64 bits, so the normalized lift holds at full size. The block's Lean source is 1.7 GB.

**Modules built, one at a time** (the rest of the block was not built):

| Module | What it is | Time | Peak |
|---|---|---|---|
| `V` | test certificate data, 131 MB | 520 s | 0.97 GB |
| `BV` | B certificate data, 250 MB | 952 s | 1.32 GB |
| `C150`, `C166` | late test-matrix chunks | 21 s each | 5.04, 5.22 GB |
| `BC150` | late B chunk | 13 s | 3.23 GB |
| `K150` | link chunk | 5 s | 1.40 GB |
| `L0`–`L167` | all 168 link rows | 1,124 s in all | ≤ 0.83 GB |
| `NS0`–`NS43` | null segments, 44 modules | 289 s in all | ≤ 0.90 GB |
| `NT10` | null T1 chunk | 4.5 s | 1.12 GB |
| `NK0` | 8 keys | 32 s | 0.95 GB |

The big data modules (`V`, `BV`, `All`) are slow because each packed integer has up to 67,000 hex digits and
reading such literals costs more than linear time.

**Estimates for this block:**
- Positive-definiteness side: about 2.5 hours (168 chunks each of D, C, L, K, BD and BC, plus V, BV and All).
- Null side: about 21 minutes.
- Peak memory: 5.2 GB, set by the late test-matrix chunks. The other module types stay at or below 3.2 GB.

## The full run

- **Memory.** A 7 GB machine can run the whole build with one module at a time (peak 5.2 GB). A 16 GB machine
  allows two or three workers if they are scheduled by memory: one late C-chunk alongside smaller modules.
- **Cost.** About 50 to 95 CPU hours for the positive-definiteness side. That range covers the 28-sector rate,
  the n = 601 rate, and the largest block's 2.5 hours scaled by Σ m³ (about 20 largest-block equivalents). The
  null side adds about 5 to 10 hours.
- **Disk.** The largest block has 1.7 GB of source, and its oleans already reach 1 GB with a fifth of its modules
  built. Plan on about 100 GB in all, or delete each block's sources and oleans once its statements are recorded.
- **Orchestration.** A block scheduler on the pattern of `gen/orch.py` (markers, memory budget) still has to be
  written: list the 266 blocks with `expected()`, generate with `gen_block.sh`, build with `gen/build_block.sh`, and
  record the `#print axioms` lines and a readback of each block's statements.
- **Model.** The checkers are written and proved. Running and watching the build can be done by Sonnet. Opus is
  only needed if a module fails in a way that needs a new proof.
- **Outcome.** This route ends in Lean proofs: 266 blocks × (`sector_statement`, `B_posDef`, `null_statement`).
  Joining the blocks to the sector statement stays on paper (the reduction lemma), as before.

## Disk

- **Source size.** The generated Lean source grows as m²: about 350 bytes per m² (n = 601 gives 125 MB), so
  roughly 38 GB for all 266 blocks. The 28 sectors' `Cert/` is 4.6 GB.
- **Not in git.** Keep the block sources out of git, as generated files: record their SHA-256 in a manifest
  (as `docs/MANIFEST-lean-generated.sha256` does), and regenerate them, or archive them outside the repository.

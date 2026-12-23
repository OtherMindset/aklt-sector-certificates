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

## The open problem: the null-vector checker is too slow and too memory-hungry

Measured on x-pp J=2 (n = 365):

| Group | Columns | Time | Peak memory |
|---|---|---|---|
| 3 | 4 | 40 s | 2.3 GB |
| 1 | 8 | 52 s | 2.8 GB |
| 0 | 23 | 112 s | 5.7 GB |

The positive-definiteness side of the same block takes 166 s in all, with a 1.5 GB peak.

- The cost grows as m² per group, plus a part that grows with the group's width: `accum`/`addAt` walk a list of
  length k for every entry of every row.
- (pp,x)|pp J=7 has a group of 50 columns, and the largest blocks have k ≈ 180. Projected, the null side would
  take about 45 CPU hours or more, and wide groups would exceed 6 GB.

**Recommended fix (needs Opus):** a fast checker in the style of `NullK` for integer entries.
- Use recursors and `Nat` pairs, as `NullK` does, and replace `sg` with the integer itself.
- Give each group local column indices: reorder V's columns so that a group is a consecutive range
  `[c0, c0 + kg)`, check the group with `kg` zeros, and prove the shift lemma for `esum`.
- Cap the group width (for example 8).

A stopgap is the last two items alone, inside `NullP`.

## The full run

- **Cost.** About 61 CPU hours for the positive-definiteness side, at the 28-sector rate. At the J=2 block's rate
  it would be closer to 140 hours, though fixed overheads inflate that rate at small n. The null side comes on
  top, depending on the checker.
- **Memory.** The largest modules are expected to need 7 to 9 GB, so use a machine with at least 16 GB. This
  cloud container has 7 GB, and it stops background jobs once the session's reply ends.
- **Orchestration.** `gen/orch.py`, `orch_b.py` and `orch_n.py` are the 28-sector schedulers (markers, memory
  budget, two workers). A block scheduler on the same pattern still has to be written: list the 266 blocks with
  `expected()` and run them in increasing size.
- **Model.** The checker and its soundness proof need Opus. Running and watching the build can be done by Sonnet.
- **Outcome.** This route ends in Lean proofs: 266 blocks × (`sector_statement`, `B_posDef`, `null_statement`).
  Joining the blocks to the sector statement stays on paper (the reduction lemma), as before.

## Disk

- **Source size.** The generated Lean source grows as m²: about 350 bytes per m² (n = 601 gives 125 MB), so
  roughly 38 GB for all 266 blocks. The 28 sectors' `Cert/` is 4.6 GB.
- **Not in git.** Keep the block sources out of git, as generated files: record their SHA-256 in a manifest
  (as `docs/MANIFEST-lean-generated.sha256` does), and regenerate them, or archive them outside the repository.

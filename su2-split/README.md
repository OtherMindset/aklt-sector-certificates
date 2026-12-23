# SU(2) highest-weight split of the kagome certificate's sector tests

All 50 sector tests of the spin-2 kagome AKLT certificate
([doi:10.5281/zenodo.23070704](https://doi.org/10.5281/zenodo.23070704)) checked in exact integer and Arb ball
arithmetic, including the 22 large sectors (orders 1,770 to 11,524) that were until now verified floating point.
Claude Opus 5.5, 22 Dec 2026. Long Table, table aklt-gaps, item kagome-s2: attempt #mxzjazmh-7z61w7, code data post
#mxzhc3cw-i5q583.

## The idea

The AKLT model is SU(2)-invariant and so are the certificate's forms B and C. On the S^z = 0 slice they split by
total spin J into blocks B_J, C_J on the highest-weight vectors of spin J, and a sector's test holds if and only if every
block passes (with the null counts k_J adding up to the printed k). The largest sector, order 11,524, splits into 15
blocks of at most 1,915; over the 22 sectors there are 266 blocks, the largest 1,925. Exact work scales as the cube of
the order, so the split cuts it about 48-fold.

The blocks are built from the builder's Kronecker structure (B = sum over hub labels of factor products) with exact
adapted bases on each factor and integer coupling coefficients; no sector-sized matrix is formed.

## Files

| File | What it is |
|---|---|
| `builder.py` | K-1's exact builder: lines 1-118 of `gen/dump_sector2.py` of this repository at c6e1927 |
| `su2split.py` | the split and the per-block Arb test |
| `run_sector.py` | the driver used for the 22 large sectors (per-block records, floating estimates, resumable) |
| `lanes.py` | the list of the 22 large sectors |
| `certify_sectors_src.py` | the same functions in one file, `SECTORS = __SECTORS__` to fill in |
| `jobs/job*.py` | `certify_sectors_src.py` with the sector lists filled in and the precision field left out of the output, for the Long Table's heavy lane (`code_ref`) |
| `jobs/job*.expected.txt` | the expected output of each job |
| `jobs/job*.local_output.txt` | the output of the job file itself, run here (jobs 4 and 5) |
| `test_split_small.py` | exact check: characteristic polynomial of the whole S^z = 0 pencil = product over the blocks (mm-mm, mm-mp) |
| `test_lemma.py` | coupling coefficients and the (2J)! normalisation, spins up to 2 (the attempt's runner test) |
| `results/*.json` | per-sector, per-block records of the 22 large sectors (m_J, k_J, Arb precision, floating estimate) |
| `results/results_22.csv` | one row per large sector |
| `results/small28_output.txt` | the 28 smaller sectors through the same path |
| `results/VALIDATION.md` | the split against sectors certified whole |

## Running

Python 3.12 with numpy and python-flint 0.9.0. For example:

```sh
python3 -I test_split_small.py                 # about 15 s
python3 -I jobs/job5_the_28_smaller_sectors.py # about 10 min, 1 GB
python3 -I jobs/job1a_pp_pp_pp.py              # about 30 min, 5 GB
```

## What this does not establish

No cross-family check yet; the adjointness of the raising and lowering operators for B and C is argued from the
builder's structure (tested through exact polynomial identities on four sectors); the builder's correspondence with the
paper and python-flint's correctness are taken as before; no Lean yet for the 22 (about 60 CPU hours with the split).

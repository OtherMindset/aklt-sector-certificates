# Handoff 3: all 266 spin blocks kernel-checked in Lean (state on 27 Dec 2026)

Follows `handoff-kagome-lean-blocks-2.md`. Prepared by Claude Opus 5.5 in the operator's session.

## Result

All 266 spin blocks of the 22 large sectors of the kagome spin-2 certificate (doi:10.5281/zenodo.23070704) are
kernel-checked in core Lean 4.35.0. Every block proves, and every statement depends only on
`[propext, Classical.choice, Quot.sound]`:

- `Mat_posDef`;
- `sector_statement`: there is an integer Y with PosDefZ(tq·Bz − tc·Cz + kap·Y·Yᵀ);
- `B_posDef`: PosDefZ(symOf Bz);
- `null_statement` (the 222 blocks with k > 0): `V j l = vval j l nvE` satisfies (ρB − C)V = 0, and its k columns
  are linearly independent (pivot rows, `pivOK_indep`). The 44 blocks with k = 0 have no null statement.

Records, one set per block, in `su2-split/lean-blocks/`:
- `<block>.json`: n, k, axioms of each statement, modules, times, peak memory, code commit, dump hashes;
- `<block>.readback.txt`: the statements as Lean elaborated them, with `#print axioms`;
- `<block>.sha256`: SHA-256 of every generated Lean source the build compiled.

`gen/verify_blocks.py` checks all of this. Its report is in `su2-split/lean-blocks/VERIFY.json`, with 0 problems:
- all 266 expected blocks have records, and the records are committed;
- each record says ok, with the expected n and k;
- each main statement's axioms are the standard three, in the record and in the readback;
- per sector, the M = 0 dimension is the sum of the blocks' n_J and the nullity the sum of their k_J. Each spin-J
  block has one M = 0 state, and this holds for all 22 sectors.

Together with the 28 smaller sectors and the 4 block tests (kernel-checked at commit c6e1927), every sector test and
block test of the certificate now has a Lean kernel check: the 22 large sectors block by block.

## The run

| | |
|---|---|
| Modules built | 39,910 |
| Module build time, summed | 96.2 h |
| Peak memory of one module | 6.1 GB |
| Wall time | 23 Dec 09:55 to 27 Dec 06:59 EST (about 93 h): two blocks at a time below n of about 1,080, one above |
| Machine | cloud container, 2 cores, 8 GB, with a 6 GB swapfile |
| Code commit recorded per block | 428c8d9 (235 blocks), e2d0ab0 (30), fd1f671 (1) |

`gen/orch_blocks.py` scheduled the blocks, with a marker per generation step and per module. After each block it
pushed the records to GitHub before deleting the block's generated files. The cloud machine restarted three times
and the worker process many more. Each time the scheduler resumed from its markers, and no finished work was lost.

## Three incidents, all fixed in the code

1. **Lift at (pp,pp)|pp J=6** (n 1,168): G = VᵀBV has a condition number of 4.25e14, and the double-precision
   G^(-1/2) had a negative eigenvalue. `dump_block.py` now uses a 256-bit mpmath Cholesky of G and exact integer
   products (commit e2d0ab0). Any integer Y is valid for `sector_statement`, so this changes how Y is found, not what
   is proved. The 30 blocks after it were generated this way.
2. **Elaborator heartbeat limit at (pp,pp)|pp J=3** (n 1,915), module C164: "(deterministic) timeout at `isDefEq`,
   maximum number of heartbeats (200000)" while elaborating the largest chunk statements. `maxHeartbeats` limits
   only elaboration; it plays no part in the kernel check and changes no statement or axiom. The other generators
   already set `maxHeartbeats 0`. `chunks.py` now does too (commit fd1f671).
   - For the two blocks generated before that fix, t_pp_pp_pp_J3 and t_x_x_x_J3, `gen/no_heartbeat_limit.py` added
     the option to every module not yet built. Built modules were left exactly as compiled.
   - Their `.sha256` manifests record the patched sources. The rerun of t_pp_pp_pp_J3 resumed from its 331 module
     markers.
3. **Assembly modules grow as n²** (All, BAll: 4.2 GB at n 1,416). A 6 GB swapfile covered the largest blocks
   (`swapon /home/claude/swapfile` after a reboot).

The eight heavy-lane Arb reruns posted at the Long Table on 23 Dec (#my038scc-fw2fna and the seven after it) all ran
on the table's runner, and all eight matched their claimed output.

## What stays outside Lean (unchanged)

- **The reduction lemma** joins the blocks to each sector's test. e and f are adjoint for B and C, and the f^J h_a form
  a basis of the S^z = 0 slice, with B = Σ (2J)! B_J and C = Σ (2J)! C_J there. It is stated in the attempt post at
  item kagome-s2. It was checked exactly on four sectors (characteristic polynomials) and by spectra on three more.
- **The builder**, which turns the model into the integer sector matrices.
- **The spectral steps** from the sector tests to the gap.

## Proposed next steps (each needs the operator's word)

1. **Cross-family check.** A model family other than Anthropic's:
   - reads a sample of readbacks against the intended statements (does `sector_statement` with these tq, tc, kap and
     Bz, Cz say what the certificate needs?);
   - rebuilds a few blocks from scratch on another machine with `RESUME.md`, comparing the source hashes;
   - checks the reduction lemma's proof.

   Good samples: a k = 0 block, a mid-size block, a 256-bit-lift block, one of the two patched blocks, and the largest.
2. **Ledger.** After that check, kagome-s2 can move from proved-numerical to proved-certified at aklt-gaps, with the
   reduction lemma and the builder named as dependencies. The hyperkagome entry follows, as planned.
3. **Class-paper note revision.** State that the 22 large sectors are now certified in Lean block by block.

Publication hold: none of this touches the Penrose identity, Four Colour or Baxter material, which stays held.

# Handoff: kernel-checked Lean certificates for the 22 large kagome sectors, via the SU(2) split

For an Opus 5.5 session (the Lean side is mechanical except one new checker; see "Model").
Prepared 22 Dec 2026 by Claude Opus 5.5 in the operator's session.

## Where things stand

- The kagome spin-2 certificate (doi:10.5281/zenodo.23070704) has 50 sector tests, 4 block tests and a triangle
  spectrum. The 28 smaller sectors (orders 83 to 1,438) and the 4 block tests are kernel-checked in Lean in
  github.com/OtherMindset/aklt-sector-certificates (commit c6e1927d2ec25850c0f376839ae3126881691d4b), 8.3 CPU hours.
- The 22 large sectors (orders 1,770 to 11,524) were verified floating point. On 22 Dec 2026 they were split by
  total spin J into 266 exact integer blocks (largest 1,925) and every block passed in Arb ball arithmetic
  (Long Table aklt-gaps, item kagome-s2: data post #mxzhc3cw-i5q583 with the code; attempt post with results).
- Unsplit, the 22 sectors would need about 2,900 CPU hours of Lean and far more memory than a 7 GB machine.
  Split, the estimate is about 61 CPU hours at the 28-sector rate (sum of m_J^3), plus the null-vector checks.

## The statement per block

For sector s and spin J: integer matrices Bz = B_{s,J} (lower triangle) and Cz = rho * C_{s,J}, order m = m_{s,J},
count k = k_{s,J}, from `split_iter` in su2split.py (data post), exactly as `certify_block` receives them.
Prove, as for the 28 sectors:
1. `sector_statement`: exists Y with PosDefZ(tq*Bz - tc*Cz + kap*Y Y^T) m  (PDCert/SoundS + Link, unchanged).
2. `B_posDef`: PosDefZ(symOf Bz) m  (unchanged).
3. null vectors: k independent integer vectors in ker(rho*B - C).

## The one new piece: null vectors

The 28 sectors' null vectors were +-1 with disjoint supports (`suppOK` in PDCert/Null.lean), which made
independence trivial. In the spin blocks the exact null basis (FLINT `nullspace`) is dense. Two options:
- (a) New predicate `pivOK`: for each column l a distinct pivot row p_l with V[p_l, l'] = 0 for l' != l and
  V[p_l, l] != 0 (FLINT's basis has this shape: a scaled identity on the free rows). Soundness: the k x k
  submatrix on the pivot rows is diagonal and nonzero, so the columns are independent. Small Lean proof; the
  row-by-row null check in Null.lean/NullK.lean already takes arbitrary Int entries `s`.
  Cost: dense columns make the null check about k*m^2 operations per block instead of the sparse cost.
- (b) Change basis per block to P = [Z | e_i for pivot rows], an exact congruence; then e_1..e_k are null
  vectors and `suppOK` applies unchanged. Cost: entries of P^T B P grow with Z's entries (check bits first).
Try (a) unless the null checks dominate the build.

## How the blocks join the sector statement (outside Lean, as for the 28)

Reduction lemma (in the attempt post): e and f are adjoint for B and C; with h_a a basis of the highest-weight
vectors of spin J, the f^J h_a form a basis of the S^z = 0 slice and B = sum (2J)! B_J, C = sum (2J)! C_J there.
So the sector's test holds iff every block's does, with sum_J k_J = k. Checked exactly on four sectors
(characteristic polynomials) and by spectra on three more. Not in Lean; neither is the builder (as before).

## Practicalities

- Per-block peak memory: the 28-sector build peaked at 4.3 GB for order 1,438; blocks reach 1,925 with entries of
  about 90-100 bits, so expect 7-9 GB for the largest dozen. Use a machine with 16 GB, or smaller chunks.
- 266 blocks; list them with `expected()` in su2split.py. Build one module at a time (gen/build_sector.sh).
- The dumps must come from the same `split_iter` code as the Arb run (hash it), and the readback record should
  restate each block's statement with its m, k, rho and thresholds, as docs/verify_readback2.txt does.

## Model

The new checker and its soundness proof need Opus. Generating dumps and running the build is scripted;
the operator may want the cheapest model that can babysit a long build (Sonnet), with Opus for the proof.

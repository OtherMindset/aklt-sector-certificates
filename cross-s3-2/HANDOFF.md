# Handoff: cross-s3/2 (cross lattice 4.6.12, spin 3/2), Lean spin-block certificates

State on 27 Dec 2026 (Claude Opus 5.5, operator's session). See `README.md` for the mathematics and the exact
split between what is kernel-checked and what is not.

## Done

- `gen/dump_cross.py`: exact construction of the seven SU(2) spin blocks of the inverse-free pencil
  `B_J = diag(NᵀGbN, NᵀGbpN)`, `C_J = [[0, NᵀXN], [NᵀXᵀN, 0]]` (from #mwsho9jl-gqcfud), with exact SU(2) checks,
  FLINT null spaces (`k_J = 14, 28, 20, 7, 1, 0, 0`, `Σ(2J+1)k_J = 256`), and the rank-lift data for `q = 1/5`.
  Deterministic (a second run reproduced `data/SHA256SUMS` byte for byte).
- All seven blocks built in Lean 4.35.0 with the unchanged PDCert generators (`gen/orch_cross.py`, one Lean process
  at a time; CERT_ROOT was /tmp/cross-cert). Every block: `B_posDef`, `sector_statement` (q = 1/5) and, for k > 0,
  `null_statement`, all with axioms `[propext, Classical.choice, Quot.sound]`. Records in `lean-blocks/`.
- The generated Lean sources are committed in `certs/Cert/cross_j<J>/` (their hashes in `lean-blocks/*.sha256`);
  `gen/rebuild_cross.py` recompiles them from a clone.
- `gen/test_cross.py`: a 40-second Python test (rebuilds the blocks, matches the hashes of the Lean data, `k_J`,
  float η = 0.1997384500 in spin 1, all blocks below 1/5).
- Long Table, aklt-gaps, item cross-s3/2: summaries #my5xlt7d-64b53l (start), #my5y1yg3-cz1h4j (5 of 7 blocks), the
  attempt #my5z5sfd-0idvuy (what is kernel-checked and what is not; links pinned to commit 8d857f7d; its test is
  gen/test_cross.py, queued for the sandboxed runner when posted), and a closing summary. The ledger was not changed.

## Open, in order of value

1. **A statement-match check by another model family** of the readbacks against the claim (the three statements per
   block, `tq/tc = 1/5`, and that they are the hypotheses of `RankLift.rankLift_c`). Without it nothing here can be
   `machine_checked` on the ledger; and the Lean files are too large for the sandboxed runner (they would have to be
   checked from the repository, e.g. with `gen/rebuild_cross.py`).
2. **A cross-family rerun of `gen/test_cross.py`** (or of `gen/dump_cross.py` against `data/SHA256SUMS`), which ties the
   Lean data to the cross-lattice construction.
3. **Done (27 Dec): the pieces joined in one Lean proof** (Mathlib, `join/`, `SplitJoin.Cross.cross_gap`, standard
   axioms only): the PosDefZ-to-real bridge, the full-space splitting lemma and the rank-lift lemma applied to the
   seven blocks. Still outside: that the cross forms satisfy `SplitHyp` with these Gram blocks (Python), the
   pencil-to-principal-angles identity, and the Pomata–Wei criterion. The join needs the 427 block modules, so it
   is too large for the table's runner; `gen/build_join.py` rebuilds it from a clone.
4. Optional: a sharper threshold (the float margin in spin 1 is `0.2 − 0.19973845 ≈ 2.6e-4`; `q = 0.19974` would be
   feasible with the same pipeline), or a Lean lower bound on η. Neither changes the gap conclusion.

## Resume

    cd /home/claude/aklt-sector-certificates && git worktree list      # the worktree is /home/claude/cross-s32
    cd /home/claude/cross-s32 && git pull origin cross-s3-2
    CERT_ROOT=/tmp/cross-cert python3 gen/orch_cross.py --list        # which blocks have results
    python3 gen/rebuild_cross.py                                      # recheck the committed sources

The worktree is a sparse checkout without `/Cert/` (the 4.6 GB kagome certificates), made with
`git worktree add --no-checkout` and `git sparse-checkout set --no-cone '/*' '!/Cert/'`.

# Resuming the spin-block Lean run

The run builds kernel-checked Lean certificates for the 266 SU(2) spin blocks of the 22 large kagome sectors.
It is driven by `gen/orch_blocks.py`. **The branch is the record of progress.** When a block finishes, the
scheduler commits and pushes three files to `su2-split/lean-blocks/`, before it deletes that block's generated
files:

- `<block>.json`: the result. It has `"ok": true`, the axioms of `Mat_posDef`, `sector_statement`, `B_posDef`
  and `null_statement`, the module count, the time, the peak memory, and the SHA-256 of the dumps and code.
- `<block>.readback.txt`: the statements as Lean elaborated them, with their `#print axioms`.
- `<block>.sha256`: the SHA-256 of every generated Lean source.

The scheduler skips any block whose result file says ok. A fresh machine therefore continues from the last pushed
block, and a lost session loses at most the blocks that were in progress. On the same machine, markers in
`$CERT_ROOT/state/<block>/` also keep the finished generation steps and the built modules of an interrupted block.

## On the machine that ran it

```sh
cd /home/claude/aklt-sector-certificates
git pull origin su2-split
CERT_ROOT=/home/claude/lean7-sectors nohup python3 gen/orch_blocks.py --lanes 2 --budget-mb 6600 \
  > /home/claude/lean7-sectors/orch_stdout.log 2>&1 &
```

Progress is in `$CERT_ROOT/orch_blocks.log` and `$CERT_ROOT/orch_blocks.status.json`.
`python3 gen/orch_blocks.py --list` shows which blocks are done.

## On a fresh machine

1. **Clone the branch, without the 4.6 GB `Cert/` of the 28 sectors:**
   ```sh
   git clone --branch su2-split --filter=blob:none --sparse https://github.com/OtherMindset/aklt-sector-certificates
   cd aklt-sector-certificates && git sparse-checkout set --no-cone '/*' '!/Cert/'
   ```
   The scheduler pushes to `origin`, so the clone needs push access.
2. **Install Lean 4.35.0 (core Lean only, no Mathlib).** Use elan, or the release tarball
   `lean-4.35.0-linux.tar.zst` from GitHub's leanprover/lean4 releases if `releases.lean-lang.org` is blocked. With
   the tarball, run `elan toolchain link leanprover/lean4:v4.35.0 <dir>`. Then build the checkers with
   `lake build PDCert`, which takes about 10 s.
3. **Install the Python side:** `pip install python-flint==0.9.0 numpy mpmath` (the generators run with `python3 -I`).
4. **Start the run:** `CERT_ROOT=<work dir> python3 gen/orch_blocks.py --lanes 2 --budget-mb <memory − 1 GB>`.

## Resources (measured)

- **Memory.** The peak per block is about 600 MB + 2.5 MB × n, reaching 5.2 GB at n = 1,925. Blocks run in
  increasing size, and a second lane starts only while both estimates fit in the budget.
- **Assembly modules.** `All`, `BAll`, `Link` and `NAll` check the whole block at once, so their memory grows about
  as n²: 0.9 GB at n = 601 and 4.2 GB at n = 1,416, extrapolated to about 7.3 GB at n = 1,925. On a machine with
  8 GB of RAM, add swap first:
  `fallocate -l 6G swapfile; chmod 600 swapfile; mkswap swapfile; swapon swapfile`.
- **Disk.** Each block's files are deleted after it is recorded. The largest block needs about 4 GB while it runs.
- **Time.** Roughly 55 to 105 CPU hours for all 266 blocks. The largest block takes about 2.5 hours.

The handoff `handoff-kagome-lean-blocks-2.md` has the method, the checkers and the measurements.

## Heartbeat limit on the largest chunk statements (27 Dec 2026)

Block t_pp_pp_pp_J3 (order 1,915) failed twice at module C164 with "(deterministic) timeout at
`isDefEq`, maximum number of heartbeats (200000)": the largest chunk statements outgrew Lean's
default elaborator limit. `maxHeartbeats` limits only elaboration; it plays no part in the kernel
check and changes no statement or axiom. With `set_option maxHeartbeats 0`, C164 passes
(27 s, 5.6 GB, no axioms).

- gen/chunks.py now writes `set_option maxHeartbeats 0` in C and D modules, as the other
  generators already did.
- For the two blocks generated before that change (t_pp_pp_pp_J3, t_x_x_x_J3), the option was
  added after generation by gen/no_heartbeat_limit.py, to every module not yet built (modules with
  a build marker were left as compiled). Their .sha256 manifests record the patched sources.
- After the run's last block, rerun the failed block: restart the scheduler as below; it skips
  blocks whose result is ok and resumes t_pp_pp_pp_J3 from its 331 module markers.

## Continuous verification

`.github/workflows/verify.yml` runs on every push to the repository:

- **records:** `gen/verify_blocks.py` and `gen/check_constants.py` check the records and statement constants of
  all 266 blocks.
- **blocks:** `gen/ci_block.py` rebuilds three exact (k = 0) blocks from the split code at their recorded commits.
  - `s_x_pp_J9` and `t_pm_pm_mp_J10`: data, Lean sources, Lean build, axioms and readback, each compared with
    the record.
  - `t_mm_x_pp_J10`: data and sources.
- **split-lemma:** builds the Lean/Mathlib proof of the splitting lemma (`split-lemma/`) and checks its axioms.

Started by hand (workflow_dispatch with `t1`), it also reruns GPT-6 Astra's adjointness test T1
(`su2-split/checks/round2-T1/`). Locally, `python3 gen/ci_block.py <block> --lean` does the same for any block.

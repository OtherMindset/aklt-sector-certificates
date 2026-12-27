#!/usr/bin/env python3
"""Build the Mathlib join of the seven cross-lattice spin blocks and check its axioms.

usage: SPLIT_LEMMA_DIR=<built split-lemma project> python3 gen/build_join.py [OUT]

1. Checks the SHA-256 of every block source in cross-s3-2/certs/Cert/<block>/ against cross-s3-2/lean-blocks/.
2. Builds the PDCert library (lake build PDCert) at the repository root.
3. Uses the split-lemma Lake project (Lean 4.35.0, Mathlib 56a00585; default: split-lemma/ of this repository,
   after `lake exe cache get && lake build` there) for Mathlib and SplitLemma.
4. Compiles the block modules one at a time into OUT (default /tmp/crossjoin-build), skipping modules already there.
5. Compiles cross-s3-2/join/SplitJoin/Bridge.lean and CrossJoin.lean, runs cross-s3-2/join/Axioms.lean, and checks
   that every theorem printed depends exactly on [propext, Classical.choice, Quot.sound]; writes the output to
   OUT/axioms.txt.

The block modules take about 35 minutes on one core and 2.4 GB of memory at peak; the join itself takes seconds.
"""
import os, sys, re, hashlib, subprocess

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERTS = os.path.join(REPO, "cross-s3-2", "certs")
RES = os.path.join(REPO, "cross-s3-2", "lean-blocks")
JOIN = os.path.join(REPO, "cross-s3-2", "join")
STD = "[propext, Classical.choice, Quot.sound]"
BLOCKS = ["cross_j%d" % j for j in (6, 5, 4, 0, 3, 2, 1)]
sys.path.insert(0, os.path.join(REPO, "gen"))
from rebuild_cross import modules_of  # noqa: E402


def sh(cmd, cwd, env, **kw):
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, **kw)


def main():
    out = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/tmp/crossjoin-build")
    split = os.path.abspath(os.environ.get("SPLIT_LEMMA_DIR", os.path.join(REPO, "split-lemma")))
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env["PATH"]
    for b in BLOCKS:
        for line in open(os.path.join(RES, b + ".sha256")):
            h, p = line.split()
            if hashlib.sha256(open(os.path.join(CERTS, p), "rb").read()).hexdigest() != h:
                sys.exit("hash mismatch: " + p)
    print("source hashes: ok")
    p = sh(["lake", "build", "PDCert"], REPO, env)
    if p.returncode:
        sys.exit(p.stdout + p.stderr)
    root_lp = sh(["lake", "env", "printenv", "LEAN_PATH"], REPO, env).stdout.strip()
    split_lp = sh(["lake", "env", "printenv", "LEAN_PATH"], split, env).stdout.strip()
    if not split_lp:
        sys.exit("no LEAN_PATH from " + split + " (run `lake exe cache get && lake build` there)")
    env["LEAN_PATH"] = ":".join([split_lp, root_lp, out])
    for b in BLOCKS:
        d = os.path.join(CERTS, "Cert", b)
        o = os.path.join(out, "Cert", b)
        os.makedirs(o, exist_ok=True)
        for m in modules_of(d):
            ol = os.path.join(o, m + ".olean")
            if os.path.exists(ol):
                continue
            p = sh(["lean", "--root=" + CERTS, "-o", ol, os.path.join(d, m + ".lean")], REPO, env)
            if p.returncode or re.search(r"\berror\b", p.stdout + p.stderr):
                if os.path.exists(ol):
                    os.remove(ol)
                sys.exit("FAIL %s %s\n%s" % (b, m, (p.stdout + p.stderr)[-2000:]))
        print("block %s: built" % b, flush=True)
    os.makedirs(os.path.join(out, "SplitJoin"), exist_ok=True)
    for m in ("Bridge", "CrossJoin"):
        p = sh(["lean", "--root=" + JOIN, "-o", os.path.join(out, "SplitJoin", m + ".olean"),
                os.path.join(JOIN, "SplitJoin", m + ".lean")], JOIN, env)
        if p.returncode or (p.stdout + p.stderr).strip():
            sys.exit("FAIL %s\n%s" % (m, p.stdout + p.stderr))
        print("SplitJoin.%s: built" % m)
    p = sh(["lean", os.path.join(JOIN, "Axioms.lean")], JOIN, env)
    txt = p.stdout + p.stderr
    open(os.path.join(out, "axioms.txt"), "w").write(txt)
    print(txt)
    lines = [l for l in txt.splitlines() if "depends on axioms" in l]
    if p.returncode or len(lines) != 6 or any(not l.endswith(STD) for l in lines) or "sorryAx" in txt:
        sys.exit("axiom check FAILED")
    print("axioms: all six theorems depend exactly on " + STD)


if __name__ == "__main__":
    main()

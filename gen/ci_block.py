#!/usr/bin/env python3
"""Rebuild one spin block from the split code and compare it with its record (for CI).

usage: ci_block.py BLOCK [--lean] [--keep]

At the block's recorded code commit (a scratch git worktree), this
  1. regenerates the block's integer data with gen/dump_block.py (split_iter) and compares the SHA-256 of
     M.json and link.json with the record's dump_sha256;
  2. regenerates the Lean sources (chunks, mkall, linkgen, bcert, and nullgen_kz if k > 0) and compares their
     SHA-256 with <block>.sha256 (Readback.lean, which the readback step writes, is compared in step 3);
  3. with --lean: builds PDCert and every module of the block with Lean, writes Readback.lean as the scheduler
     does, compares its hash, runs it, checks the axioms and compares the readback with <block>.readback.txt.

For a block with k = 0 everything is exact. For k > 0 the lift Y comes from floating point (or a 256-bit
Cholesky factor), so files that hold Y may differ across machines; use k = 0 blocks for byte comparisons.
Exits non-zero on any mismatch. Writes nothing to the repository.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
LB = os.path.join(REPO, "su2-split", "lean-blocks")
STD = "[propext, Classical.choice, Quot.sound]"


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def run(cmd, cwd, env=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    if p.returncode != 0:
        sys.exit("FAILED: %s\n%s" % (" ".join(cmd), (p.stdout + p.stderr)[-3000:]))
    return p.stdout + p.stderr


def modules_of(d):
    def cnt(prefix):
        return len([f for f in os.listdir(d) if re.fullmatch(prefix + r"\d+\.lean", f)])
    K, KB = cnt("C"), cnt("BC")
    mods = ["V"] + ["D%d" % i for i in range(K)] + ["C%d" % i for i in range(K)] + ["All", "LV"]
    mods += ["L%d" % i for i in range(K)] + ["K%d" % i for i in range(K)] + ["Link", "BV"]
    mods += ["BD%d" % i for i in range(KB)] + ["BC%d" % i for i in range(KB)] + ["BAll"]
    if os.path.exists(os.path.join(d, "NAll.lean")):
        NS, NK = cnt("NS"), cnt("NK")
        mods += ["NV", "NData"] + ["NS%d" % i for i in range(NS)] + ["NT%d" % i for i in range(NS)] + ["NCh"]
        mods += ["NK%d" % i for i in range(NK)] + ["NAll"]
    return mods


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    lean, keep = "--lean" in sys.argv, "--keep" in sys.argv
    if len(args) != 1:
        sys.exit(__doc__)
    name = args[0]
    rec = json.load(open(os.path.join(LB, name + ".json")))
    recorded = {}
    for line in open(os.path.join(LB, name + ".sha256")):
        h, path = line.split()
        recorded[os.path.basename(path)] = h
    rb_recorded = open(os.path.join(LB, name + ".readback.txt")).read()
    kind, ts, J, n, k = rec["kind"], rec["types"], rec["spin"], rec["n"], rec["k"]

    tmp = tempfile.mkdtemp(prefix="ciblock-")
    wt = os.path.join(tmp, "wt")
    run(["git", "worktree", "add", "--detach", wt, rec["code_commit"]], REPO)
    try:
        # 1. the block's integer data
        Mj, Lj = os.path.join(tmp, name + "_M.json"), os.path.join(tmp, name + "_link.json")
        run([sys.executable, "-I", "gen/dump_block.py", kind, ",".join(ts), str(J), Mj, Lj], wt)
        for p in (Mj, Lj):
            want = rec["dump_sha256"][os.path.basename(p)]
            got = sha(p)
            print("%-28s %s %s" % (os.path.basename(p), got[:16], "match" if got == want else "MISMATCH"))
            if got != want:
                sys.exit("data hash mismatch for %s" % p)
        # 2. the Lean sources
        root = os.path.join(tmp, "croot")
        os.makedirs(os.path.join(root, "certs", "Cert"))
        env = dict(os.environ, CERT_ROOT=root)
        py = [sys.executable, "-I"]
        run(py + ["gen/chunks.py", name, "--json", Mj, "--scale", "--budget", "12000", "--maxrows", "40"], wt, env)
        run(py + ["gen/mkall.py", name], wt, env)
        run(py + ["gen/linkgen.py", name, Lj, Mj], wt, env)
        run(py + ["gen/bcert.py", name, Lj], wt, env)
        if k > 0:
            run(py + ["gen/nullgen_kz.py", name, Lj], wt, env)
        d = os.path.join(root, "certs", "Cert", name)
        gen = sorted(f for f in os.listdir(d) if f.endswith(".lean"))
        bad = [f for f in gen if recorded.get(f) != sha(os.path.join(d, f))]
        missing = [f for f in recorded if f != "Readback.lean" and f not in gen]
        print("generated sources: %d, matching the record: %d" % (len(gen), len(gen) - len(bad)))
        if bad or missing:
            sys.exit("source hash mismatch: %s; missing: %s" % (bad[:10], missing[:10]))
        if not lean:
            print("OK (data and sources)")
            return
        # 3. the Lean build and the readback
        lenv = dict(os.environ)
        lenv["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + lenv["PATH"]
        run(["lake", "build", "PDCert"], wt, lenv)
        lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=wt, env=lenv, capture_output=True,
                            text=True).stdout.strip()
        certs = os.path.join(root, "certs")
        lenv["LEAN_PATH"] = lp + ":" + os.path.join(certs, "build")
        out = os.path.join(certs, "build", "Cert", name)
        os.makedirs(out, exist_ok=True)
        axioms = {}
        mods = modules_of(d)
        for m in mods:
            txt = run(["lean", "--root=" + certs, "-o", os.path.join(out, m + ".olean"), os.path.join(d, m + ".lean")],
                      wt, lenv)
            if re.search(r"\berror\b", txt):
                sys.exit("module %s: %s" % (m, txt[-1500:]))
            for l in txt.splitlines():
                if "depends on axioms" in l:
                    axioms[l.split("'")[1]] = l.strip()
        mains = ["Mat_posDef", "sector_statement", "B_posDef"] + (["null_statement"] if k > 0 else [])
        for th in mains:
            line = axioms.get("Cert.%s.%s" % (name, th), "")
            if not line.endswith("depends on axioms: " + STD):
                sys.exit("axioms of %s: %r" % (th, line))
        rb = os.path.join(d, "Readback.lean")
        with open(rb, "w") as f:
            f.write("import Cert.%s.Link\nimport Cert.%s.BAll\n" % (name, name))
            if k > 0:
                f.write("import Cert.%s.NAll\n" % name)
            f.write("\nset_option pp.proofs false\n\n")
            for th in mains[1:]:
                f.write("#check @Cert.%s.%s\n#print axioms Cert.%s.%s\n" % (name, th, name, th))
        if sha(rb) != recorded.get("Readback.lean"):
            sys.exit("Readback.lean hash differs from the record")
        rbtxt = run(["lean", "--root=" + certs, rb], wt, lenv)
        got = ("Readback of block %s (%s, spin %d): n = %d, k = %d. Statements as Lean %s elaborated them.\n\n%s"
               % (name, rec["sector"], J, n, k, "4.35.0", rbtxt))
        if got != rb_recorded:
            sys.exit("readback differs from the record")
        print("Lean: %d modules built; Mat_posDef, %s with standard axioms; readback matches the record"
              % (len(mods), ", ".join(mains[1:])))
        print("OK (data, sources, Lean build, readback)")
    finally:
        subprocess.run(["git", "worktree", "remove", "--force", wt], cwd=REPO, capture_output=True)
        if not keep:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()

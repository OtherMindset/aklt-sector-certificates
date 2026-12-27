#!/usr/bin/env python3
"""Rebuild (kernel-check again) the committed Lean sources of the cross-lattice spin blocks.

usage: python3 gen/rebuild_cross.py [cross_j0 ...]      (default: all seven blocks)

For each block: checks the SHA-256 of every source in cross-s3-2/certs/Cert/<block>/ against
cross-s3-2/lean-blocks/<block>.sha256, builds the PDCert library (lake build PDCert), compiles the modules one at
a time with `lean` into a temporary directory, and checks that Mat_posDef, sector_statement, B_posDef and
null_statement (k > 0) depend exactly on [propext, Classical.choice, Quot.sound]. Needs Lean 4.35.0 (elan) and
about 1.5 GB of memory; about 15 minutes for all seven blocks on one core.
"""
import os, sys, re, json, hashlib, subprocess, tempfile, shutil

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(REPO, "cross-s3-2", "certs")
RES = os.path.join(REPO, "cross-s3-2", "lean-blocks")
STD = "[propext, Classical.choice, Quot.sound]"
sys.path.insert(0, os.path.join(REPO, "gen"))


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
    names = sys.argv[1:] or ["cross_j%d" % j for j in (6, 5, 4, 0, 3, 2, 1)]
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env["PATH"]
    subprocess.run(["lake", "build", "PDCert"], cwd=REPO, env=env, check=True)
    lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=REPO, env=env, capture_output=True, text=True).stdout.strip()
    build = tempfile.mkdtemp(prefix="cross-rebuild-")
    env["LEAN_PATH"] = lp + ":" + build
    ok_all = True
    for name in names:
        d = os.path.join(SRC, "Cert", name)
        want = {}
        for line in open(os.path.join(RES, name + ".sha256")):
            h, p = line.split()
            want[os.path.basename(p)] = h
        have = {f: hashlib.sha256(open(os.path.join(d, f), "rb").read()).hexdigest() for f in os.listdir(d) if f.endswith(".lean")}
        assert have == want, "sources differ from the manifest for %s" % name
        out = os.path.join(build, "Cert", name); os.makedirs(out, exist_ok=True)
        axioms = {}
        for m in modules_of(d) + ["Readback"]:
            p = subprocess.run(["lean", "--root=" + SRC, "-o", os.path.join(out, m + ".olean"), os.path.join(d, m + ".lean")],
                               cwd=REPO, env=env, capture_output=True, text=True)
            txt = p.stdout + p.stderr
            if p.returncode != 0 or re.search(r"\berror\b", txt):
                raise SystemExit("%s/%s failed: %s" % (name, m, txt[-1500:]))
            for l in txt.splitlines():
                if "depends on axioms" in l:
                    axioms[l.split("'")[1]] = l.strip()
        k = json.load(open(os.path.join(RES, name + ".json")))["k"]
        mains = ["Mat_posDef", "sector_statement", "B_posDef"] + (["null_statement"] if k > 0 else [])
        good = all(axioms.get("Cert.%s.%s" % (name, th), "").endswith(STD) for th in mains)
        ok_all &= good
        print(name, "rebuilt;", "axioms standard" if good else "AXIOMS DIFFER", flush=True)
        shutil.rmtree(out, ignore_errors=True)
    shutil.rmtree(build, ignore_errors=True)
    print("ALL OK" if ok_all else "FAILED")
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()

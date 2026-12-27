#!/usr/bin/env python3
"""Generate a chunked, multi-module Lean certificate for PDCert.Chunked.

usage: chunks.py NAME (--json file.json | --synth n kind) --budget ENTRIES [--seed s]
Writes certs/Cert/NAME/{V,D<k>,C<k>,All}.lean and certs/Cert/NAME/build.sh (compiles modules in order,
timing each with /usr/bin/time -v under the RSS watchdog).
"""
import sys, os, json, argparse, time
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pdcert import synth, float_chol_cert, scaled_cert, lit, to_fmpz
from kron import kron_pack

ROOT = os.environ.get("CERT_ROOT", "/home/claude/lean7-sectors")

def nl(x):
    return "(nat_lit 0x%x)" % x

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("--json")
    ap.add_argument("--synth", nargs=2)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--budget", type=int, default=30000, help="max lower-triangle entries per chunk")
    ap.add_argument("--maxrows", type=int, default=10**9, help="max rows per chunk")
    ap.add_argument("--scale", action="store_true", help="use G = 2^(2s) L' L'^T with the largest uniform shift s")
    a = ap.parse_args()
    t0 = time.time()
    if a.json:
        M = json.load(open(a.json))["M"]
    else:
        M = synth(int(a.synth[0]), a.synth[1], a.seed)
    n = len(M)
    assert all(M[i][j] == M[j][i] for i in range(n) for j in range(i))
    if a.scale:
        c, s2, L, Ef = scaled_cert(M)
        t = (c.bit_length() - 1) // 2
    else:
        c, L, t, marg = float_chol_cert(M, dense=True)
        s2 = 0
        Lf = to_fmpz(L); Ef = to_fmpz(M) * c - Lf * Lf.transpose()
    w, beta, U, V = kron_pack(n, L)
    B = 1 << w
    assert n * 4 * beta * beta < B
    E = [[int(Ef[i, j]) for j in range(i + 1)] for i in range(n)]
    # chunk boundaries (by entries)
    bounds = [0]; cnt = 0
    for i in range(n):
        if (cnt + (i + 1) > a.budget or i - bounds[-1] >= a.maxrows) and i > bounds[-1]:
            bounds.append(i); cnt = 0
        cnt += i + 1
    bounds.append(n)
    K = len(bounds) - 1
    # states: state[i] = acc before processing row i-1 ... define S[b] = state after processing rows >= b (length b)
    S = {n: [0] * n}
    acc = [0] * n
    for i in range(n - 1, -1, -1):
        row = E[i]
        assert len(acc) == i + 1
        R = sum(abs(x) for x in row[:i])
        if not (R + acc[i] < row[i]):
            raise RuntimeError("row %d fails" % i)
        acc = [acc[j] + abs(row[j]) for j in range(i)]
        S[i] = acc
    assert S[0] == []
    d = os.path.join(ROOT, "certs", "Cert", a.name)
    os.makedirs(d, exist_ok=True)
    mod = "Cert.%s" % a.name
    hdr = "import PDCert.Fast\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s\n\n" % mod
    with open(os.path.join(d, "V.lean"), "w") as f:
        f.write(hdr)
        for k in range(K):
            lo, hi = bounds[k], bounds[k + 1]
            f.write("noncomputable def Vseg%d : List Nat :=\n[" % k + ",\n ".join(nl(x) for x in V[lo:hi]) + "]\n\n")
        f.write("noncomputable def V : List Nat := " + " ++ ".join("Vseg%d" % k for k in range(K)) + "\n\n")
        f.write("end %s\n" % mod)
    macros = "local macro \"p!\" k:num : term => `(Int.ofNat (nat_lit $k))\nlocal macro \"n!\" k:num : term => `(Int.negSucc (nat_lit $k))\n\n"
    for k in range(K):
        lo, hi = bounds[k], bounds[k + 1]
        with open(os.path.join(d, "D%d.lean" % k), "w") as f:
            f.write(hdr + macros)
            f.write("noncomputable def M%d : List (List Int) :=\n[" % k + ",\n ".join("[" + ", ".join(lit(M[i][j]) for j in range(i + 1)) + "]" for i in range(lo, hi)) + "]\n\n")
            f.write("noncomputable def U%d : List Nat :=\n[" % k + ",\n ".join(nl(x) for x in U[lo:hi]) + "]\n\n")
            f.write("end %s\n" % mod)
        with open(os.path.join(d, "C%d.lean" % k), "w") as f:
            f.write("import %s.V\nimport %s.D%d\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s\n\n" % (mod, mod, k, mod))
            if a.scale:
                f.write("theorem chunk%d : PDCert.Fast.chunkOKS %d %d %d %d %d %d M%d U%d Vseg%d V\n    [%s]\n    [%s] = true := by decide +kernel\n\n"
                        % (k, n, c, w, beta, s2, lo, k, k, k, ", ".join(str(x) for x in S[hi]), ", ".join(str(x) for x in S[lo])))
            else:
                f.write("theorem chunk%d : PDCert.Fast.chunkOKF %d %d %d %d %d M%d U%d Vseg%d V\n    [%s]\n    [%s] = true := by decide +kernel\n\n"
                        % (k, n, c, w, beta, lo, k, k, k, ", ".join(str(x) for x in S[hi]), ", ".join(str(x) for x in S[lo])))
            f.write("#print axioms chunk%d\n\nend %s\n" % (k, mod))
    with open(os.path.join(d, "build.sh"), "w") as f:
        f.write("#!/bin/bash\n# compile modules in dependency order; one process per module\n")
        f.write("cd %s/certs\n" % ROOT)
        f.write("export PATH=/home/claude/leantc/lean-4.35.0-linux/bin:$PATH\n")
        f.write("export LEAN_PATH=%s/.lake/build/lib/lean:%s/certs/build\n" % (ROOT, ROOT))
        f.write("mkdir -p build/Cert/%s logs\n" % a.name)
        f.write("run() { m=$1; python3 %s/gen/watch.py ${MEMLIM:-5000} ${TLIM:-1200} /usr/bin/time -v lean -o build/Cert/%s/$m.olean Cert/%s/$m.lean > logs/%s_$m.log 2>&1; st=$?; "
                "u=$(grep 'User time' logs/%s_$m.log | awk '{print $4}'); r=$(grep 'Maximum resident' logs/%s_$m.log | awk '{print $6}'); "
                "ax=$(grep -o 'depends on axioms.*\\|does not depend on any axioms' logs/%s_$m.log); "
                "echo -e \"%s\\t$m\\tuser=${u}s\\tmaxrss=$((r/1024))MB\\texit=$st\\tsize=$(stat -c %%s Cert/%s/$m.lean)B\\t$ax\" | tee -a logs/summary.tsv; }\n"
                % (ROOT, a.name, a.name, a.name, a.name, a.name, a.name, a.name, a.name))
        f.write("run V\n")
        for k in range(K):
            f.write("run D%d\n" % k)
        f.write("for k in ${CHUNKS:-%s}; do run C$k; done\n" % " ".join(str(k) for k in range(K)))
    os.chmod(os.path.join(d, "build.sh"), 0o755)
    sizes = {fn: os.path.getsize(os.path.join(d, fn)) for fn in os.listdir(d) if fn.endswith(".lean")}
    print("name=%s n=%d c=2^%d s2=%d w=%d bits(L)<=%d chunks=%d bounds=%s gen=%.1fs total_lean_bytes=%d" %
          (a.name, n, 2 * t, s2, w, beta.bit_length() - 1, K, bounds, time.time() - t0, sum(sizes.values())), flush=True)
    print(" sizes:", {k: v for k, v in sorted(sizes.items())})

if __name__ == "__main__":
    main()

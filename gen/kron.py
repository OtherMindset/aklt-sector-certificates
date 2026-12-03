#!/usr/bin/env python3
"""Emit a Lean file for PDCert.Kron.checkK from (M, c, L).

usage (library): kron_pack(n, L) -> (w, beta, U, V);  emit_kron(path, n, c, M, w, beta, U, V)
CLI: kron.py n kind out [--seed s]   (synthetic M as in pdcert.py)
     kron.py --json file.json out    (real matrix: {"n":..,"M":[[..]]})
"""
import sys, json, argparse, time
sys.set_int_max_str_digits(0)
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from pdcert import synth, float_chol_cert, lit

def kron_pack(n, L):
    b = max(abs(v) for r in L for v in r).bit_length()
    beta = 1 << b                      # |L i k| < beta
    w = 1
    while not (n * 4 * beta * beta < (1 << w)): w += 1
    B = 1 << w
    U, V = [], []
    for r in L:
        u = [v + beta for v in r] + [beta] * (n - len(r))
        assert all(0 <= d < 2 * beta for d in u)
        U.append(sum(d << (w * k) for k, d in enumerate(u)))
        V.append(sum(d << (w * (n - 1 - k)) for k, d in enumerate(u)))
    return w, beta, U, V

def py_checkK(n, c, M, w, beta, U, V):
    """Mirror of the Lean checker (exact)."""
    B = 1 << w; sh = w * (n - 1); K0 = n * beta * beta
    t = lambda x: beta * (x % (B - 1))
    E = [[c * M[i][j] + t(U[i]) + t(V[j]) - (((U[i] * V[j]) >> sh) % B) - K0 for j in range(i + 1)] for i in range(n)]
    acc = [0] * n
    for i in range(n):
        for j in range(i + 1): acc[j] += abs(E[i][j])
    ok = n * 4 * beta * beta < B
    for i in range(n):
        ok &= (sum(abs(x) for x in E[i]) + acc[i] < 3 * max(E[i][i], 0))
    return ok

def emit_kron(path, n, c, M, w, beta, U, V, name="pd", tactic="decide +kernel", nothm=False, hexlit=False):
    Mlow = [[int(M[i][j]) for j in range(i + 1)] for i in range(n)]
    nl = (lambda x: "(nat_lit 0x%x)" % x) if hexlit else (lambda x: "(nat_lit %d)" % x)
    with open(path, "w") as f:
        f.write("import PDCert.Kron\n\nset_option maxRecDepth 100000\n\nnamespace Bench\n\n")
        f.write("local macro \"p!\" k:num : term => `(Int.ofNat (nat_lit $k))\n")
        f.write("local macro \"n!\" k:num : term => `(Int.negSucc (nat_lit $k))\n\n")
        f.write("noncomputable def M : List (List Int) :=\n[" + ",\n ".join("[" + ", ".join(lit(v) for v in r) + "]" for r in Mlow) + "]\n\n")
        f.write("noncomputable def U : List Nat :=\n[" + ",\n ".join(nl(x) for x in U) + "]\n\n")
        f.write("noncomputable def V : List Nat :=\n[" + ",\n ".join(nl(x) for x in V) + "]\n\n")
        if not nothm:
            f.write("theorem %s : PDCert.Kron.checkK %d %d %d %d M U V = true := by %s\n\n" % (name, n, c, w, beta, tactic))
            f.write("#print axioms %s\n\n" % name)
        f.write("end Bench\n")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("n", nargs="?", type=int)
    ap.add_argument("kind", nargs="?")
    ap.add_argument("out")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--json")
    ap.add_argument("--nothm", action="store_true")
    ap.add_argument("--pycheck", action="store_true")
    ap.add_argument("--hex", action="store_true")
    ap.add_argument("--tri", action="store_true", help="triangular L (zero padding; causes kernel hash collisions)")
    a = ap.parse_args()
    t0 = time.time()
    if a.json:
        d = json.load(open(a.json)); M = d["M"]; n = len(M)
    else:
        n = a.n; M = synth(n, a.kind, a.seed)
    c, L, t, marg = float_chol_cert(M, dense=not a.tri)
    w, beta, U, V = kron_pack(n, L)
    if a.pycheck: assert py_checkK(n, c, M, w, beta, U, V)
    emit_kron(a.out, n, c, M, w, beta, U, V, nothm=a.nothm, hexlit=a.hex)
    print("n=%d c=2^%d maxbits(M)=%d bits(L)<=%d w=%d gen=%.1fs" % (n, 2 * t, max(abs(v) for r in M for v in r).bit_length(), beta.bit_length() - 1, w, time.time() - t0))

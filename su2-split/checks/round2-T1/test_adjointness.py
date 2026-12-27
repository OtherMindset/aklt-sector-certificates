
"""T1 all-weight tests using the supplied builder formulas and ef/frame_action.
The local Gram matrices are independently rebuilt with unbounded Python integers.
"""
import types
from pathlib import Path
from collections import defaultdict
from itertools import product
from math import comb
import json
import numpy as np

here = Path(__file__).resolve().parent
source = (here / "test_split_small_sympy.py").read_text()
prefix = source.split("\nok = True\n")[0]
b = types.ModuleType("ported_builder_defs")
exec(compile(prefix, str(here / "test_split_small_sympy.py"), "exec"), b.__dict__)

def independent_gm(ns, edges, degrees):
    """Expand each ground-map column as a sparse polynomial, then form P^T W P."""
    columns = list(product(*(range(d+1) for d in degrees)))
    row_columns = defaultdict(list)
    for j, t in enumerate(columns):
        poly = defaultdict(int)
        for bits in product((0, 1), repeat=len(edges)):
            powers = list(t)
            sign = 1
            for bit, (u, v) in zip(bits, edges):
                if bit:
                    powers[u] += 1; sign = -sign
                else:
                    powers[v] += 1
            assert all(0 <= k <= 4 for k in powers)
            poly[tuple(powers)] += sign
        for r, coefficient in poly.items():
            if coefficient:
                row_columns[r].append((j, coefficient))
    M = np.zeros((len(columns), len(columns)), dtype=object)
    for r, entries in row_columns.items():
        weight = 1
        for k in r: weight *= 12 // comb(4, k)
        for i, ci in entries:
            for j, cj in entries:
                M[i, j] += weight * ci * cj
    return columns, M

colsL, GL = independent_gm(
    6, [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(2,5)], [2,2,1,2,2,1])
colsH, MH = independent_gm(3, [(0,1),(0,2),(1,2)], [2,2,2])
print("Independent Python-integer local Gram rebuild:",
      "GL_equal", bool(np.array_equal(GL, b.GL)),
      "MH_equal", bool(np.array_equal(MH, b.MH)), flush=True)
assert colsL == b.cL and np.array_equal(GL, b.GL)
assert np.array_equal(MH, b.MH)
# Use the independently rebuilt unbounded-integer arrays in all following builds.
b.GL = GL
b.MH = MH
b.Mo = b.O(MH)
b.TD.clear()

# The supplied build returns weight zero. Remove only its two weight filters.
build_text = prefix[prefix.index("def build("):prefix.index("from fractions import Fraction")]
build_all_text = build_text.replace("def build(", "def build_all(", 1)
build_all_text = build_all_text.replace(
    " if d1['wa'][a]+d2['wa'][b]+w(z)+wc[c]==0", "")
build_all_text = build_all_text.replace(
    " if d1['wa'][a]+w(j)+w(z)+wc[c]==0", "")
exec(compile(build_all_text, "all_weight_extension_of_build", "exec"), b.__dict__)

def maxabs(A):
    return max((abs(int(x)) for x in np.asarray(A).flat), default=0)

def right_sparse(A, S):
    """Exact product A*S, iterating only over S's nonzero entries."""
    R = np.zeros((A.shape[0], S.shape[1]), dtype=object)
    for i, j in zip(*np.nonzero(S)):
        R[:, j] += int(S[i, j]) * A[:, i]
    return R

def adjoint_residual(G, E, F):
    return right_sparse(G.T, E).T - right_sparse(G, F)

results = []
for kind, labels in [("pair", ("mm", "mm")),
                     ("triple", ("mm", "mm", "mm"))]:
    t1, tl = labels[0], labels[-1]
    SC, SA = b.basis(tl)[0], b.basis(t1)[1]
    A = b.Space(b.frame_action(SA, b.E81), b.frame_action(SA, b.F81), b.td(t1)["wa"])
    C = b.Space(b.frame_action(SC, b.E324), b.frame_action(SC, b.F324), b.td(tl)["wc"])
    Z = b.Space(b.EZ, b.FZ, [2, 0, -2])
    if kind == "pair":
        representation = A.tensor(Z).tensor(Z).tensor(C)
    else:
        t2 = labels[1]
        SA2 = b.basis(t2)[1]
        A2 = b.Space(b.frame_action(SA2, b.E81), b.frame_action(SA2, b.F81), b.td(t2)["wa"])
        representation = A.tensor(A2).tensor(Z).tensor(C)
    E, F, w = representation.E, representation.F, representation.w
    Bf, Cf, rho, n = b.build_all(kind, *labels)
    B, Cz = b.to_np(Bf), b.to_np(Cf)
    assert n == representation.d
    B0, C0, rho0, n0 = b.build(kind, *labels)
    iz = np.where(w == 0)[0]
    DB, DCz = adjoint_residual(B, E, F), adjoint_residual(Cz, E, F)
    sl2 = right_sparse(E, F) - right_sparse(F, E) - np.diag(w).astype(object)
    wrong_weight = w[:, None] != w[None, :]
    record = dict(
        kind=kind, labels=list(labels), all_weight_dimension=n,
        zero_weight_dimension=n0, rho=int(rho),
        B_symmetric=bool(np.array_equal(B, B.T)),
        Cz_symmetric=bool(np.array_equal(Cz, Cz.T)),
        full_slice_B_matches_builder=bool(np.array_equal(B[np.ix_(iz, iz)], b.to_np(B0))),
        full_slice_Cz_matches_builder=bool(np.array_equal(Cz[np.ix_(iz, iz)], b.to_np(C0))),
        rho_matches=(rho == rho0),
        sl2_maxabs=maxabs(sl2),
        B_adjointness_nonzero_entries=int(np.count_nonzero(DB)),
        B_adjointness_maxabs=maxabs(DB),
        Cz_adjointness_nonzero_entries=int(np.count_nonzero(DCz)),
        Cz_adjointness_maxabs=maxabs(DCz),
        physical_C_adjointness_maxabs=str(b.Fraction(maxabs(DCz), rho)),
        B_wrong_weight_maxabs=maxabs(B[wrong_weight]),
        Cz_wrong_weight_maxabs=maxabs(Cz[wrong_weight])
    )
    print(json.dumps(record, indent=2), flush=True)
    assert all(record[k] for k in [
        "B_symmetric", "Cz_symmetric", "full_slice_B_matches_builder",
        "full_slice_Cz_matches_builder", "rho_matches"])
    assert maxabs(DB) == maxabs(DCz) == maxabs(sl2) == 0
    results.append(record)
print("T1 PASS", flush=True)

from fractions import Fraction
from itertools import product
import sys

def rep(n):
    # spin n/2 on monomials u^(n-k) v^k, k = 0..n: e = u d/dv, f = v d/du (column k -> row k-1 / k+1)
    e = [[0]*(n+1) for _ in range(n+1)]; f = [[0]*(n+1) for _ in range(n+1)]
    for k in range(n+1):
        if k > 0: e[k-1][k] = k
        if k < n: f[k+1][k] = n - k
    return e, f, [n - 2*k for k in range(n+1)]

def kron(a, b):
    return [[a[i][j]*b[k][l] for j in range(len(a)) for l in range(len(b))] for i in range(len(a)) for k in range(len(b))]
def eye(n): return [[int(i == j) for j in range(n)] for i in range(n)]
def add(a, b): return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]
def mv(a, v): return [sum(x*y for x, y in zip(r, v)) for r in a]

def coupling(l1, l2, L):
    p = (l1 + l2 - L)//2; c = [Fraction(1)]
    for r in range(p):
        c.append(-c[-1]*Fraction((p - r)*(l2 - p + r + 1), (r + 1)*(l1 - r)))
    return c

ok = True
for n1, n2 in product(range(0, 5), range(0, 5)):
    e1, f1, w1 = rep(n1); e2, f2, w2 = rep(n2)
    E = add(kron(e1, eye(n2+1)), kron(eye(n1+1), e2)); F = add(kron(f1, eye(n2+1)), kron(eye(n1+1), f2))
    for L in range(abs(n1 - n2), n1 + n2 + 1, 2):
        c = coupling(n1, n2, L); p = len(c) - 1
        # x_r = f^r (highest monomial) in each factor, as vectors; v = sum c_r x_r (x) y_{p-r}
        def chain(f, n, r):
            v = [1] + [0]*n
            for _ in range(r): v = mv(f, v)
            return v
        v = [0]*((n1+1)*(n2+1))
        for r in range(p + 1):
            x = chain(f1, n1, r); y = chain(f2, n2, p - r)
            for i in range(n1+1):
                for j in range(n2+1): v[i*(n2+1)+j] += c[r]*x[i]*y[j]
        hw = all(t == 0 for t in mv(E, v)) and any(t != 0 for t in v)
        # e^J f^J h = (2J)! h for integer J = L/2 (L even), the normalisation in the lemma
        norm_ok = True
        if L % 2 == 0:
            J = L//2; u = v
            for _ in range(J): u = mv(F, u)
            for _ in range(J): u = mv(E, u)
            fact = 1
            for t in range(2, 2*J + 1): fact *= t
            norm_ok = all(a == fact*b for a, b in zip(u, v))
        ok &= hw and norm_ok
        if not (hw and norm_ok): print('fail', n1, n2, L, hw, norm_ok)
print('coupled highest-weight vectors and (2J)! normalisation:', 'all hold' if ok else 'FAIL')
sys.exit(0 if ok else 1)

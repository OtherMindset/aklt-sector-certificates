
"""Exact SymPy replacement for the subset of python-flint used by test_split_small.py.
All matrix computations are over ZZ or QQ; no floating point is used.
"""
import sympy as sp
from sympy.polys.matrices import DomainMatrix

_x = sp.Symbol("x")

class _ExactMatrix:
    def __init__(self, *args):
        if len(args) == 1:
            a = args[0]
            self.M = a.M.copy() if isinstance(a, _ExactMatrix) else sp.Matrix(a)
        elif len(args) == 3:
            self.M = sp.Matrix(int(args[0]), int(args[1]), args[2])
        else:
            raise TypeError(args)

    def nrows(self): return self.M.rows
    def ncols(self): return self.M.cols
    def __getitem__(self, key): return self.M[key]
    def entries(self): return list(self.M)
    def transpose(self): return self.__class__(self.M.T)
    def __eq__(self, other):
        return isinstance(other, _ExactMatrix) and self.M == other.M
    def __add__(self, other):
        return self.__class__(self.M + other.M)
    def __sub__(self, other):
        return self.__class__(self.M - other.M)
    def __mul__(self, other):
        if isinstance(other, _ExactMatrix):
            return self.__class__(self.M * other.M)
        return self.__class__(self.M * sp.sympify(other))
    def __rmul__(self, other):
        return self.__class__(sp.sympify(other) * self.M)
    def inv(self):
        return fmpq_mat(self.M.inv(method="DM"))
    def solve(self, other):
        A = DomainMatrix.from_Matrix(self.M).convert_to(sp.QQ)
        B = DomainMatrix.from_Matrix(other.M).convert_to(sp.QQ)
        return fmpq_mat((A.inv() * B).to_Matrix())
    def numer_denom(self):
        den = sp.ilcm(*[x.q for x in self.M]) if len(self.M) > 1 else (
            self.M[0].q if len(self.M) else 1)
        return fmpz_mat(self.M * den), int(den)
    def nullspace(self):
        A = DomainMatrix.from_Matrix(self.M).convert_to(sp.ZZ)
        rows = A.nullspace().to_Matrix()
        return fmpz_mat(rows.T), rows.rows
    def rank(self):
        return DomainMatrix.from_Matrix(self.M).rank()
    def charpoly(self):
        A = DomainMatrix.from_Matrix(self.M).convert_to(sp.QQ)
        coeffs = [sp.QQ.to_sympy(c) for c in A.charpoly()]
        return sp.Poly.from_list(coeffs, _x, domain=sp.QQ)

class fmpz_mat(_ExactMatrix):
    def __init__(self, *args):
        super().__init__(*args)
        if any(not x.is_Integer for x in self.M):
            raise ValueError("non-integer entry in fmpz_mat")

class fmpq_mat(_ExactMatrix):
    pass

fmpq = sp.Rational
def fmpq_poly(coefficients):
    return sp.Poly.from_list(list(reversed(coefficients)), _x, domain=sp.QQ)

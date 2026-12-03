/-!
# A kernel-checkable certificate of positive definiteness (core Lean only)

A symmetric integer matrix `M` of order `n` is given by its lower triangle:
`M : List (List Int)`, row `i` = `[M i 0, ..., M i i]`.

Certificate: a positive integer `c` and an integer matrix `L` (rows `L i`, any lengths;
in practice lower triangular, row `i` of length `i+1`).

The checker forms the lower triangle of `E = c • M - L Lᵀ` and checks that `E` is strictly
diagonally dominant with positive diagonal:
  `E i i > ∑_{j ≠ i} |E i j|`   for every `i < n`.
Then `E ≻ 0` (Gershgorin), `L Lᵀ ⪰ 0`, hence `c • M = L Lᵀ + E ≻ 0` and `M ≻ 0`.
-/

namespace PDCert

/-- Dot product of two integer lists, truncated to the shorter one. -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- `eRow c Li Mi Ls = [c * M i j - dot (L i) (L j) | j]`, as long as both `Mi` and `Ls` last. -/
def eRow (dotF : List Int → List Int → Int) (c : Int) (Li : List Int) :
    List Int → List (List Int) → List Int
  | [], _ => []
  | _ :: _, [] => []
  | m :: ms, Lj :: Ls => (c * m - dotF Li Lj) :: eRow dotF c Li ms Ls

/-- Lower triangle of `E = c • M - L Lᵀ`, row by row. `L0` is the full list of rows of `L`. -/
def eRows (dotF : List Int → List Int → Int) (c : Int) (L0 : List (List Int)) :
    List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | _ :: _, [] => []
  | Mi :: Ms, Li :: Ls => eRow dotF c Li Mi L0 :: eRows dotF c L0 Ms Ls

/-- Rows `i, i+1, ...` have lengths `i+1, i+2, ...`. -/
def rowsShape : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: rs => Nat.beq r.length (i + 1) && rowsShape (i + 1) rs

/-- Entrywise `acc j + |r j|`, padding the shorter list with zeros. -/
def addAbs : List Nat → List Int → List Nat
  | as, [] => as
  | [], e :: es => e.natAbs :: addAbs [] es
  | a :: as, e :: es => (a + e.natAbs) :: addAbs as es

/-- Column sums of absolute values: `(colAbs rows acc).getD j 0 = acc j + ∑_i |rows i j|`. -/
def colAbs : List (List Int) → List Nat → List Nat
  | [], acc => acc
  | r :: rs, acc => colAbs rs (addAbs acc r)

/-- `∑ |r k|`. -/
def rowAbs : List Int → Nat
  | [] => 0
  | e :: es => e.natAbs + rowAbs es

/-- Row `j` of the lower triangle is `[E j 0, ..., E j j]`; `a` is `∑_{i ≥ j} |E i j|`.
The off-diagonal absolute row sum of the symmetric matrix is `rowAbs r + a - 2 |E j j|`,
so strict diagonal dominance with positive diagonal follows from `rowAbs r + a < 3 E j j`
(which forces `E j j > 0`). -/
def diagCheck : List (List Int) → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | r :: rs, a :: as => Nat.blt (rowAbs r + a) (3 * (r.getLastD 0).toNat) && diagCheck rs as

/-- The checker, parametrized by the dot-product routine. -/
def checkWith (dotF : List Int → List Int → Int) (n c : Nat) (M L : List (List Int)) : Bool :=
  let E := eRows dotF (Int.ofNat c) L M L
  Nat.beq M.length n && rowsShape 0 M && Nat.blt 0 c &&
    Nat.beq E.length n && rowsShape 0 E && diagCheck E (colAbs E [])

/-- The checker with the plain dot product. -/
def check (n c : Nat) (M L : List (List Int)) : Bool := checkWith dot n c M L

end PDCert

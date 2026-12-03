import PDCert.Kron
/-!
# Chunked evaluation of the packed checker

The rows of `E = c • M - L Lᵀ` (lower triangle, packed dot products as in `PDCert.Kron`) are
processed from the last row to the first. The state is `acc : List Nat` with
`acc j = ∑_{i' > i} |E i' j|` for the columns `j ≤ i` still open. Row `i` (lower part
`[E i 0, …, E i i]`) is accepted if
  `rowAbs (E i) + acc i < 2 E i i`  (`rowAbs` includes `|E i i|`),
i.e. `E i i > ∑_{j<i} |E i j| + ∑_{i'>i} |E i' i|` (strict diagonal dominance of the symmetric `E`),
and the new state is `[acc j + |E i j| | j < i]`.

Because the state is an explicit list of small numbers, a run over consecutive rows can be split
into chunks whose initial and final states are written down as literals; each chunk is then a
separate `decide +kernel` theorem, and the kernel's caches are released between chunks.
-/

namespace PDCert.Chunked
open PDCert PDCert.Kron

/-- Walk `E i` and `acc` together; at the last position check `R + a < 2 e`
(`R = rowAbs (E i)` includes `|E i i|`, so this is `∑_{j<i}|E i j| + a < E i i` when `E i i > 0`). -/
def lastOK (R : Nat) : List Int → List Nat → Bool
  | [], _ => false
  | _ :: _, [] => false
  | [e], [a] => Nat.blt (Nat.add R a) (Nat.mul 2 e.toNat)
  | [_], _ :: _ :: _ => false
  | _ :: _ :: _, [_] => false
  | _ :: e' :: es, _ :: a' :: as => lastOK R (e' :: es) (a' :: as)

/-- `[acc j + |E i j| | j < i]` (drops the last position). -/
def newAcc : List Int → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | [_], _ :: _ => []
  | e :: e' :: es, a :: as => Nat.add a e.natAbs :: newAcc (e' :: es) as

/-- Process one row, given its entries `Ei`. -/
def stepRow (Ei : List Int) : Option (List Nat) → Option (List Nat)
  | none => none
  | some acc => match lastOK (rowAbs Ei) Ei acc with
    | true => some (newAcc Ei acc)
    | false => none

/-- Run over rows (natural order in the list; processed from the last to the first). -/
def runRows (c K0 B sh : Nat) (cols : List (Nat × Nat)) :
    List (List Int) → List (Nat × Nat) → Option (List Nat) → Option (List Nat)
  | [], _, s => s
  | _ :: _, [], _ => none
  | Mi :: Ms, (Ui, ti) :: rs, s => stepRow (kRow c K0 B sh Ui ti Mi cols) (runRows c K0 B sh cols Ms rs s)

/-- Boolean equality of `Option (List Nat)` (no `Decidable` instances, no axioms). -/
def listBeq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.beq a b && listBeq as bs

def optBeq : Option (List Nat) → List Nat → Bool
  | none, _ => false
  | some l, r => listBeq l r

/-- One chunk: rows `a, …, a + r - 1` of `M` (lower triangle) and `U`, their reversals `Vseg`,
the full column list `V`, the incoming state `sIn` (length `a + r`) and the outgoing `sOut`
(length `a`). Checks shapes, packing, and the run. -/
def chunkOK (n c w beta a : Nat) (M : List (List Int)) (U Vseg V : List Nat) (sIn sOut : List Nat) : Bool :=
  let B := Nat.shiftLeft 1 w
  let sh := Nat.mul w (Nat.sub n 1)
  let K0 := Nat.mul n (Nat.mul beta beta)
  rowsShape a M && Nat.beq U.length M.length &&
    packOK w B (Nat.mul 2 beta) n U Vseg &&
    optBeq (runRows c K0 B sh (tagRows beta (Nat.sub B 1) V) M (tagRows beta (Nat.sub B 1) U) (some sIn)) sOut

/-- The global parameter checks (cheap). -/
def paramsOK (n c w beta : Nat) (V : List Nat) : Bool :=
  Nat.blt 0 c && Nat.blt (Nat.mul n (Nat.mul 4 (Nat.mul beta beta))) (Nat.shiftLeft 1 w) &&
    Nat.beq V.length n

end PDCert.Chunked

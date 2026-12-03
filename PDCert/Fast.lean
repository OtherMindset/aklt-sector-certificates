import PDCert.Kron
/-!
# Leaner chunk runner (Nat only in the inner loop)

Same mathematics as `PDCert.Chunked`; entries of `E` are never formed as `Int`:
`E i j = X - Y` with
  `X = c * M⁺ i j + t i + t j`,  `Y = S i j + c * M⁻ i j + K0`,
so `|E i j| = (X - Y) + (Y - X)` in truncated `Nat` subtraction.
Columns are passed as two parallel lists `Vs` (packed reversed rows) and `Ts` (`t j`).
-/

namespace PDCert.Fast
open PDCert PDCert.Kron

/-- `X` part of an entry. -/
@[inline] def xPart (c ti tj : Nat) (m : Int) : Nat := Nat.add (Nat.mul c (posPart m)) (Nat.add ti tj)
/-- `Y` part of an entry. -/
@[inline] def yPart (c K0 B sh Ui Vj : Nat) (m : Int) : Nat :=
  Nat.add (Nat.mod (Nat.shiftRight (Nat.mul Ui Vj) sh) B) (Nat.add (Nat.mul c (negPart m)) K0)

/-- `|E i j|` for `j = 0, …, i` (as long as `Mi`, `Vs`, `Ts` last). -/
def absRow (c K0 B sh Ui ti : Nat) : List Int → List Nat → List Nat → List Nat
  | [], _, _ => []
  | _ :: _, [], _ => []
  | _ :: _, _ :: _, [] => []
  | m :: ms, v :: vs, t :: ts =>
      Nat.add (Nat.sub (xPart c ti t m) (yPart c K0 B sh Ui v m)) (Nat.sub (yPart c K0 B sh Ui v m) (xPart c ti t m))
        :: absRow c K0 B sh Ui ti ms vs ts

/-- `max(E i i, 0)`: the last entry of the row, positive part. -/
def diagPos (c K0 B sh Ui ti : Nat) : List Int → List Nat → List Nat → Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | _ :: _, _ :: _, [] => 0
  | [m], v :: _, t :: _ => Nat.sub (xPart c ti t m) (yPart c K0 B sh Ui v m)
  | _ :: m' :: ms, _ :: vs, _ :: ts => diagPos c K0 B sh Ui ti (m' :: ms) vs ts

def sumList : List Nat → Nat
  | [] => 0
  | a :: as => Nat.add a (sumList as)

/-- At the last position, `R + a < 2 d`, where `R` includes `|E i i|` (`= d` when `E i i ≥ 0`). -/
def lastOK (R d : Nat) : List Nat → List Nat → Bool
  | [], _ => false
  | _ :: _, [] => false
  | [_], [a] => Nat.blt (Nat.add R a) (Nat.mul 2 d)
  | [_], _ :: _ :: _ => false
  | _ :: _ :: _, [_] => false
  | _ :: e' :: es, _ :: a' :: as => lastOK R d (e' :: es) (a' :: as)

/-- `[acc j + |E i j| | j < i]`. -/
def newAcc : List Nat → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | [_], _ :: _ => []
  | e :: e' :: es, a :: as => Nat.add a e :: newAcc (e' :: es) as

def stepRow (A : List Nat) (d : Nat) : Option (List Nat) → Option (List Nat)
  | none => none
  | some acc => match lastOK (sumList A) d A acc with
    | true => some (newAcc A acc)
    | false => none

def runRows (c K0 B sh : Nat) (Vs Ts : List Nat) :
    List (List Int) → List Nat → List Nat → Option (List Nat) → Option (List Nat)
  | [], _, _, s => s
  | _ :: _, [], _, _ => none
  | _ :: _, _ :: _, [], _ => none
  | Mi :: Ms, u :: us, t :: ts, s =>
      stepRow (absRow c K0 B sh u t Mi Vs Ts) (diagPos c K0 B sh u t Mi Vs Ts) (runRows c K0 B sh Vs Ts Ms us ts s)

/-- Fused single pass over row `i`: accumulates `R = ∑_{j<i} |E i j|`, emits the new state
`[acc j + |E i j| | j < i]`, and at the last position (`j = i`) checks `R + acc i < E i i`
(strict diagonal dominance of the symmetric matrix: `acc i = ∑_{i' > i} |E i' i|`). -/
def rowF (c K0 B sh Ui ti : Nat) (R : Nat) : List Int → List Nat → List Nat → List Nat → Option (List Nat)
  | [], _, _, _ => none
  | _ :: _, [], _, _ => none
  | _ :: _, _ :: _, [], _ => none
  | _ :: _, _ :: _, _ :: _, [] => none
  | [m], v :: _, t :: _, [a] =>
      match Nat.blt (Nat.add R a) (Nat.sub (xPart c ti t m) (yPart c K0 B sh Ui v m)) with
      | true => some []
      | false => none
  | [_], _ :: _, _ :: _, _ :: _ :: _ => none
  | _ :: _ :: _, _ :: _, _ :: _, [_] => none
  | m :: m' :: ms, v :: vs, t :: ts, a :: a' :: as =>
      let A := Nat.add (Nat.sub (xPart c ti t m) (yPart c K0 B sh Ui v m)) (Nat.sub (yPart c K0 B sh Ui v m) (xPart c ti t m))
      match rowF c K0 B sh Ui ti (Nat.add R A) (m' :: ms) vs ts (a' :: as) with
      | none => none
      | some rest => some (Nat.add a A :: rest)

def runRowsF (c K0 B sh : Nat) (Vs Ts : List Nat) :
    List (List Int) → List Nat → List Nat → Option (List Nat) → Option (List Nat)
  | [], _, _, s => s
  | _ :: _, [], _, _ => none
  | _ :: _, _ :: _, [], _ => none
  | Mi :: Ms, u :: us, t :: ts, s =>
      match runRowsF c K0 B sh Vs Ts Ms us ts s with
      | none => none
      | some acc => rowF c K0 B sh u t 0 Mi Vs Ts acc

def tags (beta mask : Nat) : List Nat → List Nat
  | [] => []
  | u :: us => Nat.mul beta (Nat.mod u mask) :: tags beta mask us

def listBeq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.beq a b && listBeq as bs

def optBeq : Option (List Nat) → List Nat → Bool
  | none, _ => false
  | some l, r => listBeq l r

/-- One chunk (see `PDCert.Chunked.chunkOK`). -/
def chunkOK (n c w beta a : Nat) (M : List (List Int)) (U Vseg V : List Nat) (sIn sOut : List Nat) : Bool :=
  let B := Nat.shiftLeft 1 w
  let sh := Nat.mul w (Nat.sub n 1)
  let K0 := Nat.mul n (Nat.mul beta beta)
  rowsShape a M && Nat.beq U.length M.length &&
    packOK w B (Nat.mul 2 beta) n U Vseg &&
    optBeq (runRows c K0 B sh V (tags beta (Nat.sub B 1) V) M U (tags beta (Nat.sub B 1) U) (some sIn)) sOut

/-- Run part only, fused rows (for benchmarking). -/
def runOKF (n c w beta : Nat) (M : List (List Int)) (U V : List Nat) (sIn sOut : List Nat) : Bool :=
  let B := Nat.shiftLeft 1 w
  let sh := Nat.mul w (Nat.sub n 1)
  let K0 := Nat.mul n (Nat.mul beta beta)
  optBeq (runRowsF c K0 B sh V (tags beta (Nat.sub B 1) V) M U (tags beta (Nat.sub B 1) U) (some sIn)) sOut

/-- One chunk, fused rows. -/
def chunkOKF (n c w beta a : Nat) (M : List (List Int)) (U Vseg V : List Nat) (sIn sOut : List Nat) : Bool :=
  let B := Nat.shiftLeft 1 w
  let sh := Nat.mul w (Nat.sub n 1)
  let K0 := Nat.mul n (Nat.mul beta beta)
  rowsShape a M && Nat.beq U.length M.length &&
    packOK w B (Nat.mul 2 beta) n U Vseg &&
    optBeq (runRowsF c K0 B sh V (tags beta (Nat.sub B 1) V) M U (tags beta (Nat.sub B 1) U) (some sIn)) sOut

/-- Run part only (for benchmarking). -/
def runOK (n c w beta : Nat) (M : List (List Int)) (U V : List Nat) (sIn sOut : List Nat) : Bool :=
  let B := Nat.shiftLeft 1 w
  let sh := Nat.mul w (Nat.sub n 1)
  let K0 := Nat.mul n (Nat.mul beta beta)
  optBeq (runRows c K0 B sh V (tags beta (Nat.sub B 1) V) M U (tags beta (Nat.sub B 1) U) (some sIn)) sOut

/-! ### Scaled variant: `G = 2^s2 • (L' L'ᵀ)` with a small-entry factor `L'`

The packed products and offsets are those of `L'`; only `S`, `t` and `K0` are shifted left by `s2`.
With `s2 = 0` this is `chunkOKF`. -/

@[inline] def yPartS (c K0 B sh s2 Ui Vj : Nat) (m : Int) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.mod (Nat.shiftRight (Nat.mul Ui Vj) sh) B) s2) (Nat.add (Nat.mul c (negPart m)) K0)

def rowS (c K0 B sh s2 Ui ti : Nat) (R : Nat) : List Int → List Nat → List Nat → List Nat → Option (List Nat)
  | [], _, _, _ => none
  | _ :: _, [], _, _ => none
  | _ :: _, _ :: _, [], _ => none
  | _ :: _, _ :: _, _ :: _, [] => none
  | [m], v :: _, t :: _, [a] =>
      match Nat.blt (Nat.add R a) (Nat.sub (xPart c ti t m) (yPartS c K0 B sh s2 Ui v m)) with
      | true => some []
      | false => none
  | [_], _ :: _, _ :: _, _ :: _ :: _ => none
  | _ :: _ :: _, _ :: _, _ :: _, [_] => none
  | m :: m' :: ms, v :: vs, t :: ts, a :: a' :: as =>
      let A := Nat.add (Nat.sub (xPart c ti t m) (yPartS c K0 B sh s2 Ui v m))
        (Nat.sub (yPartS c K0 B sh s2 Ui v m) (xPart c ti t m))
      match rowS c K0 B sh s2 Ui ti (Nat.add R A) (m' :: ms) vs ts (a' :: as) with
      | none => none
      | some rest => some (Nat.add a A :: rest)

def runRowsS (c K0 B sh s2 : Nat) (Vs Ts : List Nat) :
    List (List Int) → List Nat → List Nat → Option (List Nat) → Option (List Nat)
  | [], _, _, s => s
  | _ :: _, [], _, _ => none
  | _ :: _, _ :: _, [], _ => none
  | Mi :: Ms, u :: us, t :: ts, s =>
      match runRowsS c K0 B sh s2 Vs Ts Ms us ts s with
      | none => none
      | some acc => rowS c K0 B sh s2 u t 0 Mi Vs Ts acc

def tagsS (beta mask s2 : Nat) : List Nat → List Nat
  | [] => []
  | u :: us => Nat.shiftLeft (Nat.mul beta (Nat.mod u mask)) s2 :: tagsS beta mask s2 us

/-- One chunk, scaled factor. -/
def chunkOKS (n c w beta s2 a : Nat) (M : List (List Int)) (U Vseg V : List Nat) (sIn sOut : List Nat) : Bool :=
  let B := Nat.shiftLeft 1 w
  let sh := Nat.mul w (Nat.sub n 1)
  let K0 := Nat.shiftLeft (Nat.mul n (Nat.mul beta beta)) s2
  rowsShape a M && Nat.beq U.length M.length &&
    packOK w B (Nat.mul 2 beta) n U Vseg &&
    optBeq (runRowsS c K0 B sh s2 V (tagsS beta (Nat.sub B 1) s2 V) M U (tagsS beta (Nat.sub B 1) s2 U) (some sIn)) sOut

end PDCert.Fast

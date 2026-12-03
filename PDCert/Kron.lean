import PDCert.Basic
/-!
# Packed (Kronecker-substitution) variant of the checker

Same certificate as `PDCert.check` (`c`, integer `L` with `E = c • M - L Lᵀ` strictly diagonally
dominant), but the `n²/2` dot products `⟨L i, L j⟩` are computed by single GMP multiplications.

Row `i` of `L` (padded with zeros to length `n`) is stored as offset digits `u i k = L i k + β`
with `0 ≤ u i k < 2β`, packed in base `B = 2^w`:
  `U i = ∑_k u i k * B^k`,   `V i = ∑_k u i k * B^(n-1-k)`   (digit reversal).
If `n * (2β)^2 < B`, every coefficient of the product `U i * V j` is `< B`, so
  `S i j := (U i * V j / B^(n-1)) % B = ∑_k u i k * u j k`,
and `⟨L i, L j⟩ = S i j - β (σ i + σ j) + n β²` with `σ i = ∑_k u i k = U i % (B - 1)`.
The checker verifies the digit bounds, `U i < B^n`, and `V i = rev (U i)` (one pass over the digits).
All arithmetic is on `Nat` (kernel GMP-accelerated); the entries of `E` are produced as `Int` by
`Int.subNatNat` and passed to the generic diagonal-dominance check of `PDCert.Basic`.
-/

namespace PDCert.Kron

/-- `revChk w tb k x acc v`: pops the low `k` base-`2^w` digits of `x` (lowest first), checks each is
`< tb`, pushes them onto `acc` (so the digit order is reversed), and finally checks that nothing of
`x` is left and that the result equals `v`. -/
def revChk (w B tb : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, x, acc, v => Nat.beq x 0 && Nat.beq acc v
  | k + 1, x, acc, v =>
      Nat.blt (Nat.mod x B) tb &&
        revChk w B tb k (Nat.shiftRight x w) (Nat.add (Nat.shiftLeft acc w) (Nat.mod x B)) v

def posPart : Int → Nat
  | .ofNat k => k
  | .negSucc _ => 0

def negPart : Int → Nat
  | .ofNat _ => 0
  | .negSucc k => k + 1

/-- One entry `E i j = c M i j - ⟨L i, L j⟩` from packed data. -/
def entry (c K0 B sh Ui ti : Nat) (m : Int) (Vj tj : Nat) : Int :=
  Int.subNatNat (Nat.add (Nat.mul c (posPart m)) (Nat.add ti tj))
    (Nat.add (Nat.mod (Nat.shiftRight (Nat.mul Ui Vj) sh) B) (Nat.add (Nat.mul c (negPart m)) K0))

def kRow (c K0 B sh Ui ti : Nat) : List Int → List (Nat × Nat) → List Int
  | [], _ => []
  | _ :: _, [] => []
  | m :: ms, (Vj, tj) :: cs => entry c K0 B sh Ui ti m Vj tj :: kRow c K0 B sh Ui ti ms cs

def kRows (c K0 B sh : Nat) (cols : List (Nat × Nat)) :
    List (List Int) → List (Nat × Nat) → List (List Int)
  | [], _ => []
  | _ :: _, [] => []
  | Mi :: Ms, (Ui, ti) :: rs => kRow c K0 B sh Ui ti Mi cols :: kRows c K0 B sh cols Ms rs

/-- Per-row checks on the packed data: digits `< 2β`, `U i < B^n`, `V i = rev (U i)`. -/
def packOK (w B tb n : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | u :: us, v :: vs => revChk w B tb n u 0 v && packOK w B tb n us vs

def tagRows (beta mask : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | u :: us => (u, Nat.mul beta (Nat.mod u mask)) :: tagRows beta mask us

/-- The packed checker. -/
def checkK (n c w beta : Nat) (M : List (List Int)) (U V : List Nat) : Bool :=
  let B := Nat.shiftLeft 1 w
  let sh := Nat.mul w (Nat.sub n 1)
  let K0 := Nat.mul n (Nat.mul beta beta)
  let E := kRows c K0 B sh (tagRows beta (Nat.sub B 1) V) M (tagRows beta (Nat.sub B 1) U)
  Nat.beq M.length n && rowsShape 0 M && Nat.blt 0 c &&
    Nat.blt (Nat.mul n (Nat.mul 4 (Nat.mul beta beta))) B &&
    packOK w B (Nat.mul 2 beta) n U V &&
    Nat.beq E.length n && rowsShape 0 E && diagCheck E (colAbs E [])

end PDCert.Kron

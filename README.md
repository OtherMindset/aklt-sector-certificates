# Kernel-checked certificates for the 28 smaller AKLT sectors and the four block tests

Lean 4 proofs, checked by the kernel, of the positive-definiteness tests of Statement A for the 28 sectors
of orders 83 to 1,438 (with `B ≻ 0` and the null-vector count `k_s` for each) and for the four block tests,
in

> Alexander Ross Cohen, *A uniform spin-2 AKLT gap on line graphs of bipartite cubic graphs of girth at
> least six: kagome, hyperkagome and other three-dimensional lattices*, Other Mindset Lab, 2026.
> [doi:10.5281/zenodo.24744976](https://doi.org/10.5281/zenodo.24744976).

The paper describes these proofs in its section "Kernel-checked tests". They were written and run by Claude
Opus 5.5 (Anthropic) in the author's session.

## What is proved

Everything uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, and no Mathlib.
`PosDefZ A n` means `xᵀAx > 0` for every nonzero integer vector `x`; for a symmetric rational matrix this is
equivalent to positive definiteness over the reals (positivity carries over to rational vectors by scaling
and to real vectors as semidefiniteness by density, and a real null vector would give a rational one,
because the kernel of a rational matrix has a rational basis).

For every sector `s` (order `n`, count `k = k_s`), with the sector's matrices as integer data (lower
triangles) `Bz = B_s` and `Cz = ρ C_s` (`ρ` the common denominator from the exact builder):

| Module | Theorem | Statement |
|---|---|---|
| `Cert/<s>/Link.lean` | `sector_statement` | `∃ Y : Nat → Nat → Int, PosDefZ (tq·Bz − tc·Cz + kap·Σ_{l<k} Y i l Y j l) n` |
| `Cert/<s>/BAll.lean` | `B_posDef` | `PosDefZ (symOf Bz) n` |
| `Cert/<s>/NAll.lean` | `null_statement` | `suppOK n k nvE = true ∧ ∀ i < n, ∀ m < k, Σ_{(j,m,s) ∈ nvE} s · (ρ·Bz i j − Cz i j) = 0` |

* `tq = t2d · qn · ρ`, `tc = t2d · qd`, `kap = qd · ρ · t2n` are positive integers printed in the file,
  `q = qn/qd` is the threshold (49/1600 for pair sectors, 1/20 for triple sectors) and `t2n/t2d = 4^J`.
  Dividing by `qd · ρ · t2d > 0`, `sector_statement` says that `q B_s − C_s + Y′Y′ᵀ` is positive definite
  for an `n × k_s` matrix `Y′ = 2^J Y`: Statement A(b) for the sector.
* `nvE` lists the nonzero entries `(j, m, s)` of an integer `n × k` matrix `V`. `suppOK` checks that the
  rows `j` are distinct and `< n`, that every column `m < k` has an entry, and that no entry is 0
  (`null_statement` also uses that every entry is ±1). So the `k` columns of `V` have disjoint nonempty
  supports, are linearly independent, and lie in the null space of `B_s − C_s`: the eigenvalue 1 of
  `B_s⁻¹C_s` has multiplicity at least `k_s`.
* `B_posDef`, `null_statement` and `sector_statement` are the three hypotheses of the rank-lift lemma
  (paper, Lemma "rank lift"), for the same `Bz` and `Cz`.

For each block test (`Cert/b141s`, `b252s`, `b462s`, `b856s`: parity types mmm, pmm, ppm, ppp, orders
141, 252, 462, 856), `Cert/<b>/Link.lean` proves `block_statement`, the same form as `sector_statement`
with `Bz` the Gram matrix `G`, `Cz = C`, `ρ = 1`, `q = 2/3` and `Y = G V` for an exact basis `V` of the
null space of `C − G`.

## How the proofs are built

1. **Positive definiteness** (`All.lean`, `BAll.lean`): a scaled integer factor `L` with `c · M − 2^e L Lᵀ`
   strictly diagonally dominant for the integer matrix `M` under test, checked in chunks of rows
   (`C<k>.lean`, `BC<k>.lean`) with dot products packed into single large integers (`PDCert/SoundS.lean`).
2. **Link** (`Link.lean`, `PDCert/Link.lean`): an entrywise check, chunk by chunk (`K<k>.lean`), of
   `g · Mat = tq · Bz − tc · Cz + kap · Y Yᵀ`; since `g > 0`, positive definiteness passes from `Mat` to
   the sector's matrix. Each row of `Y` is packed with two salt digits `β + i + 1` and `β − i − 1`, whose
   contribution `2(i+1)(j+1)` is subtracted exactly: the kernel caches large numbers under a hash of their
   low 64 bits, and without the salts most rows collided. `B_posDef` reuses the link's rows `Bz` as the
   rows of its certificate (`bM_eq : … = Bz := rfl`).
3. **Null vectors** (`NAll.lean`, `PDCert/NullK.lean`). For a row `i` and an entry in column `j`, the
   value `B i j` lies in row `j` when `i ≤ j` and in row `i` when `j < i`. The entries below the diagonal
   of the columns `j` used by `V` are supplied as data, cut into chunks of rows (`NS<c>.lean`); `NT<c>.lean`
   checks them against the rows in one pass per row. `NK<g>.lean` then checks, for each column `m` of `V`,
   `ρ Σ s B i j = Σ s C i j` for every row `i`, with cursors on rows `j` above the diagonal and on the
   segments below it. The hot loops use recursors and explicit `Nat` operations, which the kernel
   evaluates several times faster than compiled pattern matching and `Int` arithmetic.

## What this does not cover

* That `Bz` and `Cz` are the sector's `B_s` and `C_s` of the certificate. This is the exact builder
  (Statement A(a)), reviewed against the certificate's formulas and rerun. The data come from that same
  builder: the first 113 code lines of `gen/dump_sector2.py` appear verbatim in each posted route-E
  computation, E1–E7. For the blocks, `gen/dump_blocks_link.py` is the posted block-test code (post
  `#mwspv8im-q9ibac` at the table) verbatim up to its tests, followed by a dump of the link data; it asserts
  that the test matrices equal those certified, which `gen/dump_blocks.py` (the same code, dumping only the
  test matrices) produced. Data files are pinned in `docs/MANIFEST-data.sha256`.
* The rank-lift lemma in the same proof. It is formalized separately, with Mathlib; the two are not joined.
* The 22 larger sectors (orders 1,770 to 11,524), checked by the integer-based verifier.
* For the blocks: `G ≻ 0` and the count `k` (exact null space of `C − G`, computed with FLINT).
* A check by a model of a second family that the Lean statements say what is claimed. It has not been done yet.

## Building

The toolchain is `leanprover/lean4:v4.35.0` (see `lean-toolchain`); nothing else is needed.

```sh
lake build PDCert                # the checkers and their soundness proofs (seconds)
gen/build_sector.sh e83s         # one sector, module by module; prints the axioms of its theorems
```

Modules are built one at a time per sector because one module of the largest sectors needs about 4.3 GB
of memory. On the machine used (two cores), building all 28 sectors took about 8.3 CPU hours: 2.9 for the
test certificates, 2.3 for the link, 1.6 for `B ≻ 0` and 1.5 for the null vectors; the four block links
took about 13 minutes. `docs/REPORT.md` gives the figures per sector.

`docs/verify_readback2.txt` records a fresh Lean process for every sector and block that restates
`sector_statement`, `B_posDef` and `null_statement` (or `block_statement`) with the `n`, `k`, `ρ` and
thresholds of the builder's dump, has them accepted as exact types, and prints their axioms.
`docs/verify_readback.txt` is the earlier record of the same kind for `Mat_posDef` and `sector_statement`.
`docs/MANIFEST-lean-generated.sha256` lists the SHA-256 of every file under `Cert/`.

## Layout

| Path | Contents |
|---|---|
| `PDCert/` | the checkers and their soundness proofs: `SoundS.lean` (positive definiteness), `Link.lean` (link), `NullK.lean` (null vectors, using definitions from `Null.lean`) |
| `Cert/<sector>/` | per sector: `V`, `D<k>`, `C<k>`, `All` (test certificate); `LV`, `L<k>`, `K<k>`, `Link` (link); `BV`, `BD<k>`, `BC<k>`, `BAll` (`B ≻ 0`); `NV`, `NData`, `NS<c>`, `NT<c>`, `NCh`, `NK<g>`, `NAll` (null vectors) |
| `Cert/b141s` … `b856s` | the four block tests: certificate and link |
| `gen/` | generators (`chunks.py`, `linkgen.py`, `bcert.py`, `nullgen2.py`), the exact builders (`dump_sector2.py`, `dump_blocks.py`, `dump_blocks_link.py`), the batch scripts and `build_sector.sh` |
| `docs/` | read-back records, build report, SHA-256 manifests |

`e83s` and `e1438` are the pilot names of the sectors mm-mm and pm-pp; `docs/REPORT.md` maps every sector to
its directory.

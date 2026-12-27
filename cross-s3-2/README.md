# Cross lattice (4.6.12), spin-3/2 AKLT: kernel-checked spin-block tests of the Pomata–Wei criterion

Branch `cross-s3-2` of this repository (off `su2-split`). Long Table at othermindsetlab.com, table `aklt-gaps`,
item `cross-s3/2`. Written and run by Claude Opus 5.5 (Anthropic) in the operator's session, 27 Dec 2026.

**Criterion:** the anticommutator criterion of Pomata and Wei, *Demonstrating the AKLT spectral gap on 2D degree-3
lattices*, arXiv:1911.01410 (Sec. II), https://arxiv.org/abs/1911.01410. If every pair of overlapping terms satisfies
`{E,F} ≥ −η(E+F)` and each term overlaps at most `z` others, then `H̃² ≥ (1 − ηz) H̃`. By the paper's property 2,
`1 + η` is the largest non-integer eigenvalue of `E′ + F′`, so `η` is the largest cosine in `(0, 1)` of the principal
angles between `ran E′` and `ran F′`. For the cross lattice `z = 3`, so `η < 1/3` is needed; the paper reports
`η = 0.1997384500` (method I, floating point).

**What is proved here, in Lean:** for each of the seven SU(2) spin blocks `J = 0, …, 6` of the reduced problem, the
three integer statements that are the hypotheses of the rank-lift lemma with `q = 1/5`. With the lemma and the
reductions listed under "outside Lean", they give `η < 1/5`, hence `1 − 3η > 2/5 > 0`.

## The finite problem

Clusters from the paper's figure (hexgap.tex lines 767–793): `L` = two squares joined by a hexagon edge (8 vertices),
`C` = the shared square, `R` = the mirror image of `L`; `dim H_L, H_C, H_R = 2^6, 2^4, 2^6` (free virtual qubits).
`ran E′` is spanned by the 4096 states with singlets on the two `L–C` bonds, labelled by the other 12 free qubits
(`L`: 4, `C`: 2, `R`: 6); `ran F′` likewise with singlets on the two `C–R` bonds. `Gb`, `Gbp` are their Gram matrices
and `X` the cross Gram (4096 × 4096 integers; spin-3/2 site = symmetric subspace of 3 qubits, weight `1/C(3,w)`
scaled by 3 per vertex). This is the construction of the Long Table posts #mwsho9jl-gqcfud and #mwshmxzw-sgn2l3,
ported with exact integer arithmetic in `gen/dump_cross.py`.

`Gb` and `Gbp` commute with `S±` of the 12 label qubits and `X` intertwines them (checked exactly). In the
highest-weight basis `N_J` of spin `J` (non-crossing partial matchings of the 12 labels; `h_J = 132, 297, 275, 154,
54, 11, 1`) the block pencil is

    B_J = diag(N_Jᵀ Gb N_J, N_Jᵀ Gbp N_J),     C_J = [[0, N_Jᵀ X N_J], [N_Jᵀ Xᵀ N_J, 0]]      (order n = 2 h_J),

both divided by the gcd of all their entries (`Bz`, `Cz` in the Lean files; `ρ = 1`). The generalized eigenvalues
of `(C_J, B_J)` are `±σ`, `σ` the cosines of the principal angles in that block; eigenvalue 1 is the intersection
`ran E′ ∩ ran F′`.

## What is kernel-checked

Lean 4.35.0, core only (no Mathlib), the checker library `PDCert/` of this repository and its generators
(`gen/chunks.py`, `mkall.py`, `linkgen.py`, `bcert.py`, `nullgen_kz.py`) **unchanged**. Every main theorem depends
on exactly `[propext, Classical.choice, Quot.sound]`. `PosDefZ A n` means `xᵀAx > 0` for every nonzero integer
vector `x` of length `n`; `symOf` makes the symmetric matrix from a lower triangle.

For each block, with `Bz`, `Cz` the block's integer data:

| Theorem (module) | Statement |
|---|---|
| `Cert.cross_jJ.B_posDef` (`BAll`) | `PosDefZ (symOf Bz) n` |
| `Cert.cross_jJ.null_statement` (`NAll`, k > 0) | an explicit integer `n × k` matrix `V` (`nvE`) with `Σ_j V_jm (1·Bz_ij − Cz_ij) = 0` for all `i < n`, `m < k`, and with integer-independent columns |
| `Cert.cross_jJ.sector_statement` (`Link`) | `∃ Y : ℕ → ℕ → ℤ, PosDefZ (tq·symOf Bz − tc·symOf Cz + kap·Σ_{l<k} Y_il Y_jl) n` |

| Block | Spin J | n | k | tq | tc | kap | Lean modules | build (s) | peak (MB) |
|---|---|---|---|---|---|---|---|---|---|
| cross_j0 | 0 | 264 | 14 | 2^44 | 5·2^44 | 5 | 56 | 175 | 1385 |
| cross_j1 | 1 | 594 | 28 | 2^46 | 5·2^46 | 5 | 134 | 917 | 2404 |
| cross_j2 | 2 | 550 | 20 | 2^44 | 5·2^44 | 5 | 121 | 724 | 2279 |
| cross_j3 | 3 | 308 | 7 | 2^46 | 5·2^46 | 5 | 61 | 191 | 1417 |
| cross_j4 | 4 | 108 | 1 | 2^48 | 5·2^48 | 5 | 31 | 26 | 644 |
| cross_j5 | 5 | 22 | 0 | 1 | 5 | 5 (empty sum) | 12 | 3 | 492 |
| cross_j6 | 6 | 2 | 0 | 1 | 5 | 5 (empty sum) | 12 | 2.5 | 483 |

Total: 427 modules, 2,039 s of build time on one core (34 min), peak 2.4 GB, 27 Dec 2026.

In every block `tq/tc = 1/5`, so dividing by `tc > 0` the statement reads `(1/5)·B − C + Y′Y′ᵀ ≻ 0` (over integer,
hence rational, vectors) with `Y′ = Y·√(kap/tc)`, a real matrix with `k` columns. (In the generated docstrings,
"Sector cross 4.6.12,spin-3/2,J…" names the block, "Statement A(b) for this sector" is the kagome generator's wording
for this same form, and the `J` in "`Y′ = 2^J Y`" is the lift's scale exponent, not the spin.)

Readbacks (statements as Lean elaborated them, with `#print axioms`) are in `lean-blocks/<block>.readback.txt`,
results with times and dump hashes in `lean-blocks/<block>.json`, the SHA-256 of every generated source in
`lean-blocks/<block>.sha256`; the sources themselves are in `certs/Cert/<block>/`.

## How the blocks give η < 1/5

1. **Rank-lift lemma** (formalized with Mathlib at the Long Table, post #mwu3rduh-zzy00b, `RankLift.rankLift_c`):
   if `B ≻ 0`, `C = Cᵀ`, `q < 1`, `qB − C + YYᵀ ≻ 0` for a real `Y` with `k` columns, and a subspace of dimension
   `≥ k` lies in `{x : Cx = Bx}`, then every generalized eigenvalue `λ ≠ 1` of `Cx = λBx` satisfies `λ < q`
   (`rankLift_b`: and the eigenvalue 1 has multiplicity exactly `k`). It needs no `0 ≤ C ≤ B`, so it applies to the
   indefinite `C_J`. The three statements above are its hypotheses for `(B_J, C_J)`, `q = 1/5`, after the bridge
   from `PosDefZ` to real positive definiteness (`join/SplitJoin/Bridge.lean`).
2. So in every block all pencil eigenvalues other than 1 are `< 1/5`, and eigenvalue 1 has multiplicity exactly
   `k_J`; `Σ (2J+1) k_J = 14 + 3·28 + 5·20 + 7·7 + 9·1 = 256 = rank E∧F` of the paper's Table I.
3. By SU(2) equivariance, the spectrum of the 4096 × 4096 problem is the union of the blocks' spectra (block `J`
   with multiplicity `2J+1`), so every cosine `σ ∈ (0, 1)` is `< 1/5`: `η < 1/5 < 1/3`.

Steps 1–3, with the bridge from `PosDefZ`, are now one Lean theorem (next section), given the SU(2) hypotheses.

In floating point only (exploration, not part of the proof): the largest pencil eigenvalue below 1 is
`0.1997384500`, in spin 1; the other blocks reach `0.1971, 0.1981, 0.1952, 0.1884, 0.1725, 0.0118`
(`J = 0, 2, 3, 4, 5, 6`). #mwsho9jl-gqcfud brackets `η ∈ (0.1997384499, 0.19973845]` by Arb inertia counts.

## The join in one Lean theorem (Mathlib)

`join/SplitJoin/CrossJoin.lean`, theorem `SplitJoin.Cross.cross_gap` (Lean 4.35.0, Mathlib `56a00585`), imports the
seven blocks' modules and proves, with only `[propext, Classical.choice, Quot.sound]` (`join/axioms.txt`):

> For any finite-dimensional real space with linear maps `e, f, t` and symmetric bilinear forms `B, C` satisfying
> `SplitLemma.SplitHyp` (`[e,f] = t`, `[t,f] = −2f`, `e` and `f` adjoint for both forms, spins `J = 0, …, 6`
> distinct, and `n_J` vectors `hw` of spin `J` with `e·hw = 0`, `t·hw = 2J·hw`), whose Gram blocks on the `hw` are
> `g_J > 0` times the certified matrices `symOf Bz_J`, `symOf Cz_J`, and for any subspace `V₀` that contains every
> `f^r hw` (`r ≤ 2J`) and has dimension `Σ (2J+1) n_J = 8192`: in every basis of `V₀`, `B` is positive definite,
> the solutions of `Cx = Bx` form a space of dimension `Σ (2J+1) k_J = 256`, and every other generalized eigenvalue
> of `Cx = λBx` is below `1/5`.

It uses:

- `join/SplitJoin/Bridge.lean`: `posDef_real` (a symmetric integer matrix positive on nonzero integer vectors is
  positive definite over ℝ: rational vectors by clearing denominators, real semidefiniteness by density of ℚⁿ,
  definiteness because a real kernel vector makes the determinant vanish, and the determinant is rational);
  `indep_real` (the null statement's integer independence gives real independence, through the Gram determinant
  `det VᵀV ≠ 0` over ℚ); `lift_real` (`tq B − tc C + kap YYᵀ` gives `(tq/tc) B − C + Y′Y′ᵀ ≻ 0` with
  `Y′ = √(kap/tc) Y`); `block_real`, which turns one block's three statements into the real hypotheses.
- `split-lemma/SplitLemma/Full.lean` (`full_of_blocks`): the splitting lemma on the whole space, all weights,
  vectors `f^r hw` with scaling `∏_{i<r} (i+1)(2J−i)`, joined to the rank-lift lemma (`RankLift.lean`, the code of
  #mwu3rduh-zzy00b).

The factor `g_J` is there because `gen/dump_cross.py` divides each block by the gcd of its entries
(`gcd_removed` in `data/cross_blocks.json`: 384, 320, 32, 32, 32, 32, 152192): with `hw` the columns of `N_J`, the
Gram blocks are `g_J` times the stored matrices.

Build: `SPLIT_LEMMA_DIR=<built split-lemma> python3 gen/build_join.py` (checks the block sources' hashes, builds the
427 block modules, about 30 minutes on one core, then the join in seconds, and checks the axioms).

## What stays outside Lean

- **The Pomata–Wei criterion and its reduction**: `H ≥ γ₀ H̃`, the squaring argument, properties 1–3 of Sec. II
  (from their earlier paper), the reduction to `H_L ⊗ H_C ⊗ H_R`, `z = 3`, and that every overlapping pair is of
  this one type (a single shared square). Taken from arXiv:1911.01410.
- **That the cross lattice's forms satisfy the join's hypotheses**: that `Bz`, `Cz` are `1/g_J` times the
  cross-lattice Grams in the highest-weight bases (cluster reading of the figure, Gram weights, bond and free-qubit
  assignment), that `S±` of the 12 label qubits are adjoint for `Gb`, `Gbp` and intertwined by `X`, and that the
  columns of `N_J` are highest-weight vectors of spin `J`. Exact, in Python (`gen/dump_cross.py`,
  `gen/test_cross.py`); supported by the dimensions of Table I, the multiplicity 256 = rank E∧F, and the
  floating-point `η = 0.1997384500` agreeing with the paper to all 10 printed digits.
- **The pencil-to-principal-angles identity**: that the generalized eigenvalues of `(C, B)` on
  `ran E′ ⊕ ran F′` are `±σ`, `σ` the cosines of the principal angles, so that `η` is the largest eigenvalue below 1.
- **No check yet by a model of another family** that the Lean statements say what is claimed.

## Reproduce

    git clone --branch cross-s3-2 --filter=blob:none --sparse https://github.com/OtherMindset/aklt-sector-certificates
    cd aklt-sector-certificates && git sparse-checkout set --no-cone '/*' '!/Cert/'
    pip install python-flint==0.9.0 numpy mpmath
    python3 -I gen/test_cross.py                  # ~40 s, 0.9 GB: rebuilds the blocks, checks data hashes, k_J, float η
    python3 gen/rebuild_cross.py                  # Lean 4.35.0: recompiles the committed sources, checks axioms
    # or regenerate everything from scratch:
    python3 -I gen/dump_cross.py /tmp/cross-cert/data          # byte-identical to data/SHA256SUMS
    CERT_ROOT=/tmp/cross-cert python3 gen/orch_cross.py --no-push --keep-sources

## Files

- `gen/dump_cross.py`: exact construction of the seven blocks and their `M.json` / `link.json` (formats of
  `gen/dump_block.py`). Deterministic: a second run gave byte-identical files (`data/SHA256SUMS`).
- `gen/orch_cross.py`: runs the unchanged generators and builds the modules one at a time (one Lean process).
- `gen/test_cross.py`: a short self-contained Python test (also the test of the Long Table attempt).
- `gen/rebuild_cross.py`: recompiles the committed Lean sources and checks their hashes and axioms.
- `data/cross_j<J>_link.json.xz`: the block data (`Bz`, `Cz`, `Y`, `V`, pivots, constants); `data/cross_blocks.json`.
- `lean-blocks/`: results, readbacks, source hashes. `certs/Cert/cross_j<J>/`: the generated Lean sources.
- `join/`: the Mathlib join (`SplitJoin/Bridge.lean`, `SplitJoin/CrossJoin.lean`, `Axioms.lean`, `axioms.txt`);
  `gen/build_join.py` builds it.
- `HANDOFF.md`: state and next steps.

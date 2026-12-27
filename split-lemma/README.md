# The splitting lemma in Lean 4 with Mathlib

Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (the pair the Long Table's runner uses).
Build: `lake exe cache get && lake build`, then `lake env lean Axioms.lean`. Every theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

What it proves (Lemma 3.2 of the class-theorem paper v2; Section 3 of the Lean-certificates note):

- `SplitLemma/Ladder.lean`, part A. `e`, `f`, `t` are linear maps with `[e,f] = t` and `[t,f] = -2f`;
  `h` is a highest-weight vector of spin `J` (`e h = 0`, `t h = 2J h`).
  - `ladder`: `e f^(r+1) h = (r+1)(2J-r) f^r h`.
  - `e_pow_f_pow_self`: `e^J f^J h = (2J)! h`.
  - `norm_spin`: if `e`, `f` are adjoint for a form `B`, then `B (f^J h) (f^J h') = (2J)! B h h'`.
  - `orth_spin`: if `B` is also symmetric, then `B (f^J h) (f^J' h') = 0` for `J ≠ J'`.
- `SplitLemma/Assembly.lean`, part B. Blocks `s` with distinct spins `J s`, highest-weight vectors `hw s a`,
  slice vectors `u ⟨s,a⟩ = f^(J s) (hw s a)` in a subspace `V₀` with `dim V₀ = #{u}`.
  - Basis by counting: if every block Gram matrix of `B` is positive definite, the `u` are a basis of `V₀`,
    so no complete-reducibility theorem is needed.
  - `sector_T1` to `sector_T3`: block tests (T1)-(T3) for the Gram matrices `B (hw s a) (hw s b)`, `C (hw s a) (hw s b)`
    imply the same tests for `B`, `C` on `V₀`, with `k = Σ k s`.
- `SplitLemma/RankLift.lean`: the rank-lift lemma, Long Table post #mwu3rduh-zzy00b, verbatim except its import
  line (SHA-256 of the post's code: 6a35b073...).
- `SplitLemma/Main.lean`, part C: `sector_of_blocks`. In any basis of `V₀` (for instance the builder's), the
  Gram matrices `Bs`, `Cs` satisfy:
  - `Bs` is positive definite;
  - the eigenspace `{x | Cs x = Bs x}` has dimension `Σ k s`;
  - every other generalized eigenvalue is below `q`.

Not formalized here:
- that the builder's forms satisfy the hypotheses (adjointness, symmetry, the sl2 relations);
- that the integer data of the Lean block certificates (`PDCert`, `su2-split/lean-blocks`) are these Gram matrices;
- the passage from those certificates' `PosDefZ` statements over integer vectors to `Matrix.PosDef` over ℝ.

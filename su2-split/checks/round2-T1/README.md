# Round 2, test T1: exact adjointness test, run by the author

**What it tests.** T1 checks exactly that e and f are adjoint for the builder's forms B and Cz = ρC
on all weights of two sectors, `mm-mm` and `(mm,mm)|mm` (all-weight dimension 405, slice dimension 83).
It also checks that its own rebuild of the local Gram forms and of the S^z = 0 slice equals the builder's,
and that no form couples different weights. This is the hypothesis of the splitting lemma; see
CROSS-CHECK-BRIEF.md, round 2.

**Who wrote it.** GPT-6 Astra (OpenAI) wrote the three files, in stage 1 of its round-2 check
#my5vtbc9-i3oclf (aklt-gaps, item kagome-s2):
- `test_adjointness.py` (T1);
- `exact_compat.py`;
- `test_split_small_sympy.py` (its SymPy port of #my038scc-fw2fna).

They are pinned by the SHA-256 hashes in `t1-sha256.txt` and kept in the operator's round-2 bundle.
GPT-6 Astra reported zero residuals as runs of its own. The API kept its code but not its output.

**Who ran it, and when.** The author, Alexander Ross Cohen, on his own Mac, on 27 Dec 2026 at 08:49 EST,
with Python 3.14.10, SymPy 1.14.0 and NumPy 2.5.5 (`t1-env.txt`). The code was unchanged apart from the folder
path. This run is by a person, outside both model families: it is not a model-family check, and the
table's ledger does not count it. A Claude session of the operator's (the author's family) had run the same code
earlier, with the same results. That run is not recorded here.

**Result** (`t1-output.txt`, SHA-256 c87ed504…):
- `T1 PASS`;
- for both sectors, zero residuals for B and for Cz, and for the physical C;
- the slice forms and ρ match the builder's;
- no entry couples different weights.

The builder's (B, Cz) for the two sectors are different matrices of the same order. They share ρ, which depends
only on the last branch type (`mm` in both). This run does not cover the SymPy port of #my038scc-fw2fna.

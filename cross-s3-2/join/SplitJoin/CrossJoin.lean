import SplitJoin.Bridge
import SplitLemma.Full
import Cert.cross_j0.BAll
import Cert.cross_j0.NAll
import Cert.cross_j1.BAll
import Cert.cross_j1.NAll
import Cert.cross_j2.BAll
import Cert.cross_j2.NAll
import Cert.cross_j3.BAll
import Cert.cross_j3.NAll
import Cert.cross_j4.BAll
import Cert.cross_j4.NAll
import Cert.cross_j5.BAll
import Cert.cross_j6.BAll

/-!
# The cross lattice at spin 3/2: the seven blocks joined

The seven spin blocks `J = 0, …, 6` of the cross-lattice (4.6.12) spin-3/2 pencil were each certified in core
Lean (`Cert.cross_jJ`: `B_posDef`, `null_statement`, `sector_statement`, with `ρ = 1`, `q = tq/tc = 1/5`). This
file joins them, in Mathlib, through the full-space splitting lemma `SplitLemma.Full.full_of_blocks`:

for any real space with operators `e, f, t` and symmetric forms `B, C` satisfying `SplitHyp` (the `sl₂`
relations, adjointness of `e` and `f` for both forms, and highest-weight vectors of spin `J`), whose Gram
blocks on the highest-weight vectors are positive multiples `g_J` of the certified integer matrices, and with
a subspace `V₀` that contains the vectors `f^r hw` (`r ≤ 2J`) and has dimension `Σ (2J+1) n_J = 8192`: in any
basis of `V₀`, `B` is positive definite, the eigenvalue 1 of the pencil `C x = λ B x` has multiplicity `Σ (2J+1) k_J = 256`, and every other
eigenvalue is below `1/5`.

What is not proved here: that the cross lattice's own forms satisfy these hypotheses (the Python construction
and its exact equivariance check), that the pencil's eigenvalues are the cosines of the principal angles
between `ran E′` and `ran F′`, and the Pomata–Wei reduction from those angles to the gap.
-/

open Matrix Module SplitLemma

namespace SplitJoin
namespace Cross

/-- Block sizes `n_J`. -/
def nJ : Fin 7 → ℕ := ![264, 594, 550, 308, 108, 22, 2]

/-- Null-space dimensions `k_J`. -/
def kJ : Fin 7 → ℕ := ![14, 28, 20, 7, 1, 0, 0]

/-- The certified `B` blocks (lower triangles). -/
noncomputable def BzJ : Fin 7 → List (List Int) :=
  ![Cert.cross_j0.Bz, Cert.cross_j1.Bz, Cert.cross_j2.Bz, Cert.cross_j3.Bz, Cert.cross_j4.Bz,
    Cert.cross_j5.Bz, Cert.cross_j6.Bz]

/-- The certified `C` blocks (lower triangles; `ρ = 1`). -/
noncomputable def CzJ : Fin 7 → List (List Int) :=
  ![Cert.cross_j0.Cz, Cert.cross_j1.Cz, Cert.cross_j2.Cz, Cert.cross_j3.Cz, Cert.cross_j4.Cz,
    Cert.cross_j5.Cz, Cert.cross_j6.Cz]

/-- What each block gives over ℝ. -/
def BlockData (s : Fin 7) : Prop :=
  (toMat (PDCert.SoundS.symOf (BzJ s)) (nJ s)).PosDef ∧
    ∃ w : Fin (kJ s) → Fin (nJ s) → ℝ, LinearIndependent ℝ w ∧
      (∀ l, (toMat (PDCert.SoundS.symOf (BzJ s)) (nJ s) - toMat (PDCert.SoundS.symOf (CzJ s)) (nJ s)) *ᵥ w l = 0) ∧
      ∃ Y : Matrix (Fin (nJ s)) (Fin (kJ s)) ℝ,
        ((1 / 5 : ℝ) • toMat (PDCert.SoundS.symOf (BzJ s)) (nJ s) -
          toMat (PDCert.SoundS.symOf (CzJ s)) (nJ s) + Y * Yᵀ).PosDef

theorem block0 : BlockData 0 :=
  block_real (n := 264) (k := 14) Cert.cross_j0.Bz Cert.cross_j0.Cz Cert.cross_j0.nvE
    17592186044416 87960930222080 5 (by norm_num) (by norm_num) (1 / 5) (by norm_num)
    Cert.cross_j0.B_posDef Cert.cross_j0.sector_statement Cert.cross_j0.null_statement

theorem block1 : BlockData 1 :=
  block_real (n := 594) (k := 28) Cert.cross_j1.Bz Cert.cross_j1.Cz Cert.cross_j1.nvE
    70368744177664 351843720888320 5 (by norm_num) (by norm_num) (1 / 5) (by norm_num)
    Cert.cross_j1.B_posDef Cert.cross_j1.sector_statement Cert.cross_j1.null_statement

theorem block2 : BlockData 2 :=
  block_real (n := 550) (k := 20) Cert.cross_j2.Bz Cert.cross_j2.Cz Cert.cross_j2.nvE
    17592186044416 87960930222080 5 (by norm_num) (by norm_num) (1 / 5) (by norm_num)
    Cert.cross_j2.B_posDef Cert.cross_j2.sector_statement Cert.cross_j2.null_statement

theorem block3 : BlockData 3 :=
  block_real (n := 308) (k := 7) Cert.cross_j3.Bz Cert.cross_j3.Cz Cert.cross_j3.nvE
    70368744177664 351843720888320 5 (by norm_num) (by norm_num) (1 / 5) (by norm_num)
    Cert.cross_j3.B_posDef Cert.cross_j3.sector_statement Cert.cross_j3.null_statement

theorem block4 : BlockData 4 :=
  block_real (n := 108) (k := 1) Cert.cross_j4.Bz Cert.cross_j4.Cz Cert.cross_j4.nvE
    281474976710656 1407374883553280 5 (by norm_num) (by norm_num) (1 / 5) (by norm_num)
    Cert.cross_j4.B_posDef Cert.cross_j4.sector_statement Cert.cross_j4.null_statement

theorem block5 : BlockData 5 :=
  block_real (n := 22) (k := 0) Cert.cross_j5.Bz Cert.cross_j5.Cz []
    1 5 5 (by norm_num) (by norm_num) (1 / 5) (by norm_num)
    Cert.cross_j5.B_posDef Cert.cross_j5.sector_statement (null_empty 22 _ _)

theorem block6 : BlockData 6 :=
  block_real (n := 2) (k := 0) Cert.cross_j6.Bz Cert.cross_j6.Cz []
    1 5 5 (by norm_num) (by norm_num) (1 / 5) (by norm_num)
    Cert.cross_j6.B_posDef Cert.cross_j6.sector_statement (null_empty 2 _ _)

theorem blocks : ∀ s, BlockData s := by
  intro s
  fin_cases s
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6

/-- **The cross lattice at spin 3/2, joined.** For any finite-dimensional real space with `e, f, t` and
symmetric forms `B, C` satisfying `SplitHyp` with spins `J = 0, …, 6` and `n_J` highest-weight vectors of
spin `J`, whose Gram blocks on those vectors are `g_J > 0` times the certified integer matrices `symOf Bz_J`,
`symOf Cz_J` (the same `g_J` for both forms: the generator divided each block by the gcd of its entries),
and with `V₀ ⊇ {f^r hw : r ≤ 2J}` of dimension `Σ (2J+1) n_J = 8192`: in any basis of `V₀`, `B` is positive
definite, the pencil's eigenvalue 1 has multiplicity `256`, and every other eigenvalue is below `1/5`. -/
theorem cross_gap {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (e f t : Module.End ℝ V) (B C : LinearMap.BilinForm ℝ V) (hw : (s : Fin 7) → Fin (nJ s) → V)
    (H : SplitHyp e f t B C (fun s : Fin 7 => (s : ℕ)) hw)
    (g : Fin 7 → ℝ) (hg : ∀ s, 0 < g s)
    (hB : ∀ s, gram B hw s = g s • toMat (PDCert.SoundS.symOf (BzJ s)) (nJ s))
    (hC : ∀ s, gram C hw s = g s • toMat (PDCert.SoundS.symOf (CzJ s)) (nJ s))
    (V₀ : Submodule ℝ V) (hu : ∀ (s : Fin 7) a (r : ℕ), r ≤ 2 * (s : ℕ) → (f ^ r) (hw s a) ∈ V₀)
    (hdim : finrank ℝ V₀ = 8192) {n : ℕ} (b : Basis (Fin n) ℝ V₀) :
    (gramIn B b).PosDef ∧
      finrank ℝ (RankLift.eig1 (gramIn B b) (gramIn C b)) = 256 ∧
      ∀ (lam : ℝ) (x : Fin n → ℝ), x ≠ 0 → gramIn C b *ᵥ x = lam • (gramIn B b *ᵥ x) →
        lam ≠ 1 → lam < 1 / 5 := by
  choose hpos w hwi hwn Y hY using blocks
  have hsum : ∑ s : Fin 7, (2 * (s : ℕ) + 1) * nJ s = 8192 := by
    simp [Fin.sum_univ_seven, nJ]
  have hcard : finrank ℝ V₀ = ∑ s : Fin 7, (2 * (s : ℕ) + 1) * Fintype.card (Fin (nJ s)) := by
    rw [hdim, ← hsum]
    exact Finset.sum_congr rfl fun s _ => by rw [Fintype.card_fin]
  obtain ⟨h1, h2, h3⟩ := Full.full_of_blocks H (fun s => by rw [hB s]; exact (hpos s).smul (hg s)) V₀ hu
    hcard kJ w hwi
    (fun s l => by rw [hB s, hC s, ← smul_sub, Matrix.smul_mulVec, hwn s l, smul_zero])
    (1 / 5) (by norm_num) (fun s => Real.sqrt (g s) • Y s)
    (fun s => by
      have hs : Real.sqrt (g s) * Real.sqrt (g s) = g s := Real.mul_self_sqrt (hg s).le
      have hYY : (Real.sqrt (g s) • Y s) * (Real.sqrt (g s) • Y s)ᵀ = g s • (Y s * (Y s)ᵀ) := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]
      have hE : ∀ M N P : Matrix (Fin (nJ s)) (Fin (nJ s)) ℝ,
          (1 / 5 : ℝ) • (g s • M) - g s • N + g s • P = g s • ((1 / 5 : ℝ) • M - N + P) := by
        intro M N P; rw [smul_add, smul_sub, smul_comm (g s) (1 / 5 : ℝ)]
      rw [hB s, hC s, hYY, hE]
      exact (hY s).smul (hg s)) b
  refine ⟨h1, ?_, h3⟩
  rw [h2]; simp [Fin.sum_univ_seven, kJ]

end Cross
end SplitJoin

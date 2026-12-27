import LongTable.P_my5xw2ei_yqm1lg
import LongTable.P_my5xw2o6_djf1tq
import Mathlib.Data.Fintype.BigOperators

/-!
# Splitting by total spin, part C: the sector's conclusion from the blocks' tests

In any basis `b` of the weight-0 slice `V₀`, for instance the builder's, let `Bs`, `Cs` be the Gram
matrices of `B` and `C`. If every spin block passes the tests (T1)-(T3) of the rank-lift lemma for
its own Gram matrices, with multiplicity `k s` and threshold `q < 1`, then `Bs` is positive
definite, the eigenspace `{x | Cs x = Bs x}` has dimension `Σ k s`, and every other generalized
eigenvalue of `(Cs, Bs)` is smaller than `q`.
-/

open Finset Matrix Module

namespace SplitLemma

set_option linter.unusedSectionVars false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*} [∀ s, Fintype (ι s)]
variable {e f t : Module.End ℝ V} {B C : LinearMap.BilinForm ℝ V} {J : σ → ℕ}
  {hw : (s : σ) → ι s → V}

/-- The Gram matrix of a form in a basis of a subspace. -/
noncomputable def gramIn (D : LinearMap.BilinForm ℝ V) {V₀ : Submodule ℝ V} {n : ℕ}
    (b : Basis (Fin n) ℝ V₀) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => D (b i : V) (b j : V)

theorem quadIn (D : LinearMap.BilinForm ℝ V) {V₀ : Submodule ℝ V} {n : ℕ}
    (b : Basis (Fin n) ℝ V₀) (z : Fin n → ℝ) :
    z ⬝ᵥ (gramIn D b *ᵥ z) = D (∑ i, z i • (b i : V)) (∑ i, z i • (b i : V)) := by
  rw [bilin_sum, ← block_dot]; simp [gramIn]

theorem gramIn_transpose {D : LinearMap.BilinForm ℝ V} (hsymm : ∀ x y, D x y = D y x)
    {V₀ : Submodule ℝ V} {n : ℕ} (b : Basis (Fin n) ℝ V₀) : (gramIn D b)ᵀ = gramIn D b := by
  ext i j; simp [gramIn, hsymm]

theorem isHermitian_of_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : Mᵀ = M) :
    M.IsHermitian := by
  unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial, h]

theorem coe_comb {V₀ : Submodule ℝ V} {n : ℕ} (b : Basis (Fin n) ℝ V₀) (z : Fin n → ℝ) :
    ((∑ i, z i • b i : V₀) : V) = ∑ i, z i • (b i : V) := by
  simp

theorem comb_ne_zero {V₀ : Submodule ℝ V} {n : ℕ} (b : Basis (Fin n) ℝ V₀) {z : Fin n → ℝ}
    (hz : z ≠ 0) : (∑ i, z i • b i : V₀) ≠ 0 := by
  intro h
  exact hz (funext ((Fintype.linearIndependent_iff.mp b.linearIndependent) z h))

/-- **Splitting by total spin, with the rank-lift lemma.** From the tests of the spin blocks to
the conclusion for the sector, in any basis of the weight-0 slice. -/
theorem sector_of_blocks (H : SplitHyp e f t B C J hw) (hB1 : ∀ s, (gram B hw s).PosDef)
    (V₀ : Submodule ℝ V) (hu : ∀ p, u f J hw p ∈ V₀)
    (hcard : finrank ℝ V₀ = Fintype.card (Σ s, ι s)) (k : σ → ℕ)
    (w : (s : σ) → Fin (k s) → ι s → ℝ) (hwi : ∀ s, LinearIndependent ℝ (w s))
    (hwn : ∀ s l, (gram B hw s - gram C hw s) *ᵥ w s l = 0) (q : ℝ) (hq1 : q < 1)
    (Y : (s : σ) → Matrix (ι s) (Fin (k s)) ℝ)
    (hY : ∀ s, (q • gram B hw s - gram C hw s + Y s * (Y s)ᵀ).PosDef)
    {n : ℕ} (b : Basis (Fin n) ℝ V₀) :
    (gramIn B b).PosDef ∧
      finrank ℝ (RankLift.eig1 (gramIn B b) (gramIn C b)) = ∑ s, k s ∧
      ∀ (lam : ℝ) (x : Fin n → ℝ), x ≠ 0 → gramIn C b *ᵥ x = lam • (gramIn B b *ᵥ x) →
        lam ≠ 1 → lam < q := by
  -- (T1) for the sector, as a matrix
  have hBs : (gramIn B b).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_of_transpose (gramIn_transpose H.symmB b))
      fun z hz => ?_
    rw [star_trivial, quadIn, ← coe_comb]
    exact sector_T1 H hB1 V₀ hu hcard _ (Submodule.coe_mem _)
      (by rw [ne_eq, Submodule.coe_eq_zero]; exact comb_ne_zero b hz)
  have hCs : (gramIn C b)ᵀ = gramIn C b := gramIn_transpose H.symmC b
  -- (T3) for the sector, as a matrix
  obtain ⟨ℓ, hℓ⟩ := sector_T3 H hB1 V₀ hu hcard k q Y hY
  set K := ∑ s, k s
  have hK : Fintype.card (Σ s, Fin (k s)) = K := by simp [K]
  set eK := Fintype.equivFinOfCardEq hK
  set Ys : Matrix (Fin n) (Fin K) ℝ := Matrix.of fun i l => ℓ (eK.symm l) (b i)
  have hM : (q • gramIn B b - gramIn C b + Ys * Ysᵀ).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_of_transpose ?_) fun z hz => ?_
    · rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
        gramIn_transpose H.symmB, hCs, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [star_trivial, ← block_dot, quad_identity, block_dot, block_dot, quadIn, quadIn,
      ← coe_comb]
    have hx := hℓ (∑ i, z i • b i) (comb_ne_zero b hz)
    have hsum : ∑ l, (∑ a, Ys a l * z a) ^ 2 =
        ∑ i : (Σ s, Fin (k s)), (ℓ i (∑ i, z i • b i)) ^ 2 := by
      rw [← Equiv.sum_comp eK.symm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [Ys, map_sum, map_smul, mul_comm]
    rw [hsum]; exact hx
  -- (T2) for the sector: the coordinates of the null vectors span a subspace inside `eig1`
  obtain ⟨v, hvi, hvV, hvn⟩ := sector_T2 H hB1 V₀ hu hcard k w hwi hwn
  set v₀ : (Σ s, Fin (k s)) → V₀ := fun i => ⟨v i, hvV i⟩
  have hv₀ : LinearIndependent ℝ v₀ := LinearIndependent.of_comp V₀.subtype hvi
  set zv : (Σ s, Fin (k s)) → (Fin n → ℝ) := b.equivFun ∘ v₀
  have hzv : LinearIndependent ℝ zv :=
    hv₀.map' b.equivFun.toLinearMap b.equivFun.ker
  set E := Submodule.span ℝ (Set.range zv)
  have hEk : K ≤ finrank ℝ E := by rw [finrank_span_eq_card hzv, hK]
  have hE : ∀ x ∈ E, gramIn C b *ᵥ x = gramIn B b *ᵥ x := by
    have hle : E ≤ RankLift.eig1 (gramIn B b) (gramIn C b) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RankLift.mem_eig1]
      funext j
      have hrep : (∑ a, b.equivFun (v₀ i) a • (b a : V)) = v i := by
        rw [← coe_comb, b.sum_equivFun]
      simp only [mulVec, dotProduct, gramIn, Matrix.of_apply]
      have hC : ∑ a, C (b j : V) (b a : V) * b.equivFun (v₀ i) a = C (b j : V) (v i) := by
        rw [← hrep, map_sum]; simp [mul_comm]
      have hB : ∑ a, B (b j : V) (b a : V) * b.equivFun (v₀ i) a = B (b j : V) (v i) := by
        rw [← hrep, map_sum]; simp [mul_comm]
      simp only [zv, Function.comp_apply]
      rw [hC, hB, H.symmC, H.symmB, hvn i _ (Submodule.coe_mem (b j))]
    exact fun x hx => RankLift.mem_eig1.mp (hle hx)
  refine ⟨hBs, RankLift.rankLift_b hBs hq1 hM E hEk hE, fun lam x hx hev hlam => ?_⟩
  exact RankLift.rankLift_c hBs hCs hq1 hM E hEk hE hx hev hlam

end SplitLemma

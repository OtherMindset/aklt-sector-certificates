import SplitLemma.Ladder
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Splitting by total spin, part B: from the block tests to the sector's tests

Blocks are indexed by `s : σ`, with distinct spins `J s`; block `s` has highest-weight vectors
`hw s a` (`a : ι s`). The slice vectors are `u ⟨s, a⟩ = f^(J s) (hw s a)`. If they lie in a subspace
`V₀` whose dimension is their number, and every block passes the tests of the rank-lift lemma for
its Gram matrices `B (hw s a) (hw s b)` and `C (hw s a) (hw s b)`, then the sector passes the same
tests on `V₀`, with `k = Σ k s`.
-/

open Finset Matrix Module

set_option linter.unusedSectionVars false

namespace SplitLemma

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Bilinear expansion of a form on two finite linear combinations. -/
theorem bilin_sum {κ κ' : Type*} [Fintype κ] [Fintype κ'] (D : LinearMap.BilinForm ℝ V)
    (x : κ → ℝ) (v : κ → V) (y : κ' → ℝ) (w : κ' → V) :
    D (∑ i, x i • v i) (∑ j, y j • w j) = ∑ i, ∑ j, x i * y j * D (v i) (w j) := by
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul₂, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]; ring

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*} [∀ s, Fintype (ι s)]

/-- The hypotheses on the representation and the forms. -/
structure SplitHyp (e f t : Module.End ℝ V) (B C : LinearMap.BilinForm ℝ V) (J : σ → ℕ)
    (hw : (s : σ) → ι s → V) : Prop where
  hef : e * f - f * e = t
  htf : t * f - f * t = -(2 : ℝ) • f
  adjB : ∀ x y, B (e x) y = B x (f y)
  adjC : ∀ x y, C (e x) y = C x (f y)
  symmB : ∀ x y, B x y = B y x
  symmC : ∀ x y, C x y = C y x
  inj : Function.Injective J
  he : ∀ s a, e (hw s a) = 0
  ht : ∀ s a, t (hw s a) = (2 * J s : ℝ) • hw s a

/-- The slice vectors `f^(J s) (hw s a)`. -/
def u (f : Module.End ℝ V) (J : σ → ℕ) (hw : (s : σ) → ι s → V) (p : Σ s, ι s) : V :=
  (f ^ J p.1) (hw p.1 p.2)

/-- The Gram matrix of a form on the highest-weight vectors of block `s`. -/
def gram (D : LinearMap.BilinForm ℝ V) (hw : (s : σ) → ι s → V) (s : σ) :
    Matrix (ι s) (ι s) ℝ :=
  Matrix.of fun a b => D (hw s a) (hw s b)

/-- The normalization `(2J)!` of block `s`. -/
def cJ (J : σ → ℕ) (s : σ) : ℝ := ((2 * J s).factorial : ℝ)

theorem cJ_pos (J : σ → ℕ) (s : σ) : 0 < cJ J s := by
  unfold cJ; exact_mod_cast Nat.factorial_pos _

variable {e f t : Module.End ℝ V} {B C : LinearMap.BilinForm ℝ V} {J : σ → ℕ}
  {hw : (s : σ) → ι s → V}

/-- A form `D` for which `e`, `f` are adjoint, on a combination of block `s` against any
combination of slice vectors. -/
theorem form_single (H : SplitHyp e f t B C J hw) {D : LinearMap.BilinForm ℝ V}
    (hadj : ∀ x y, D (e x) y = D x (f y)) (hsymm : ∀ x y, D x y = D y x) (s : σ)
    (x : ι s → ℝ) (y : (Σ s, ι s) → ℝ) :
    D (∑ a, x a • u f J hw ⟨s, a⟩) (∑ p, y p • u f J hw p) =
      cJ J s * ∑ a, ∑ b, x a * y ⟨s, b⟩ * D (hw s a) (hw s b) := by
  rw [bilin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single s, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [u]
    rw [norm_spin H.hef H.htf hadj (H.he s a) (H.ht s a)]
    unfold cJ; ring
  · intro s' _ hs'
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [u]
    rw [orth_spin H.hef H.htf hadj hsymm (H.he s a) (H.ht s a) (H.he s' b) (H.ht s' b)
      (fun h => hs' (H.inj h).symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- The block form of `D` on two combinations of slice vectors. -/
theorem form_lc (H : SplitHyp e f t B C J hw) {D : LinearMap.BilinForm ℝ V}
    (hadj : ∀ x y, D (e x) y = D x (f y)) (hsymm : ∀ x y, D x y = D y x)
    (x y : (Σ s, ι s) → ℝ) :
    D (∑ p, x p • u f J hw p) (∑ p, y p • u f J hw p) =
      ∑ s, cJ J s * ∑ a, ∑ b, x ⟨s, a⟩ * y ⟨s, b⟩ * D (hw s a) (hw s b) := by
  have hsplit : ∑ p, x p • u f J hw p = ∑ s, ∑ a, x ⟨s, a⟩ • u f J hw ⟨s, a⟩ :=
    Fintype.sum_sigma _
  rw [hsplit, LinearMap.map_sum₂]
  exact Finset.sum_congr rfl fun s _ => form_single H hadj hsymm s _ y

/-- The block quadratic form as a dot product. -/
theorem block_dot {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    ∑ a, ∑ b, x a * x b * M a b = x ⬝ᵥ (M *ᵥ x) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- With positive definite blocks, the block form is positive on nonzero coefficients. -/
theorem block_pos (J : σ → ℕ) (M : (s : σ) → Matrix (ι s) (ι s) ℝ) (hM : ∀ s, (M s).PosDef)
    (x : (Σ s, ι s) → ℝ) (hx : x ≠ 0) :
    0 < ∑ s, cJ J s * ∑ a, ∑ b, x ⟨s, a⟩ * x ⟨s, b⟩ * M s a b := by
  obtain ⟨⟨s, a⟩, hxa⟩ : ∃ p, x p ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have hq : ∀ s', 0 ≤ ∑ a, ∑ b, x ⟨s', a⟩ * x ⟨s', b⟩ * M s' a b := fun s' => by
    rw [block_dot]
    by_cases h0 : (fun a => x ⟨s', a⟩) = 0
    · rw [h0]; simp
    · have := (hM s').dotProduct_mulVec_pos h0
      rw [star_trivial] at this; exact this.le
  refine Finset.sum_pos' (fun s' _ => mul_nonneg (cJ_pos J s').le (hq s'))
    ⟨s, Finset.mem_univ _, mul_pos (cJ_pos J s) ?_⟩
  rw [block_dot]
  have h0 : (fun a => x ⟨s, a⟩) ≠ 0 := fun h => hxa (congrFun h a)
  have := (hM s).dotProduct_mulVec_pos h0
  rwa [star_trivial] at this

/-- The slice vectors are linearly independent when every block Gram matrix of `B` is positive
definite. -/
theorem u_indep (H : SplitHyp e f t B C J hw) (hB1 : ∀ s, (gram B hw s).PosDef) :
    LinearIndependent ℝ (u f J hw) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  have hg0 : g ≠ 0 := fun h => by obtain ⟨i, hi⟩ := hne; exact hi (by simp [h])
  have hpos := block_pos J (gram B hw) hB1 g hg0
  have hzero := form_lc H H.adjB H.symmB g g
  rw [hg, LinearMap.map_zero₂] at hzero
  simp only [gram, Matrix.of_apply] at hpos
  linarith

variable [FiniteDimensional ℝ V]

/-- Basis by counting: the slice vectors span `V₀` when their number is its dimension. -/
theorem span_eq (H : SplitHyp e f t B C J hw) (hB1 : ∀ s, (gram B hw s).PosDef)
    (V₀ : Submodule ℝ V) (hu : ∀ p, u f J hw p ∈ V₀)
    (hcard : finrank ℝ V₀ = Fintype.card (Σ s, ι s)) :
    Submodule.span ℝ (Set.range (u f J hw)) = V₀ := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hu p
  · rw [finrank_span_eq_card (u_indep H hB1), hcard]

/-- The sector's first test: `B` is positive definite on `V₀`. -/
theorem sector_T1 (H : SplitHyp e f t B C J hw) (hB1 : ∀ s, (gram B hw s).PosDef)
    (V₀ : Submodule ℝ V) (hu : ∀ p, u f J hw p ∈ V₀)
    (hcard : finrank ℝ V₀ = Fintype.card (Σ s, ι s)) :
    ∀ x ∈ V₀, x ≠ 0 → 0 < B x x := by
  intro x hx hx0
  rw [← span_eq H hB1 V₀ hu hcard, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  have hc : c ≠ 0 := by rintro rfl; simp at hx0
  rw [form_lc H H.adjB H.symmB]
  have := block_pos J (gram B hw) hB1 c hc
  simpa only [gram, Matrix.of_apply] using this

/-- `x (qG₁ - G₂ + YYᵀ) x = q x G₁ x - x G₂ x + Σ_l (Σ_a Y a l x a)²`. -/
theorem quad_identity {κ κ' : Type*} [Fintype κ] [Fintype κ'] (q : ℝ) (G₁ G₂ : Matrix κ κ ℝ)
    (Y : Matrix κ κ' ℝ) (x : κ → ℝ) :
    ∑ a, ∑ b, x a * x b * (q • G₁ - G₂ + Y * Yᵀ) a b =
      q * ∑ a, ∑ b, x a * x b * G₁ a b - ∑ a, ∑ b, x a * x b * G₂ a b +
        ∑ l, (∑ a, Y a l * x a) ^ 2 := by
  rw [block_dot, block_dot, block_dot, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  congr 1
  simp only [dotProduct, mulVec, Matrix.transpose_apply, sq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun j _ => by ring

/-- The sector's second test: `Σ k s` independent vectors of `V₀` with `B v = C v` on `V₀`. -/
theorem sector_T2 (H : SplitHyp e f t B C J hw) (hB1 : ∀ s, (gram B hw s).PosDef)
    (V₀ : Submodule ℝ V) (hu : ∀ p, u f J hw p ∈ V₀)
    (hcard : finrank ℝ V₀ = Fintype.card (Σ s, ι s)) (k : σ → ℕ)
    (w : (s : σ) → Fin (k s) → ι s → ℝ) (hwi : ∀ s, LinearIndependent ℝ (w s))
    (hwn : ∀ s l, (gram B hw s - gram C hw s) *ᵥ w s l = 0) :
    ∃ v : (Σ s, Fin (k s)) → V, LinearIndependent ℝ v ∧ (∀ i, v i ∈ V₀) ∧
      ∀ i, ∀ y ∈ V₀, B (v i) y = C (v i) y := by
  refine ⟨fun i => ∑ a, w i.1 i.2 a • u f J hw ⟨i.1, a⟩, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    -- regroup as a combination of the slice vectors
    have hre : ∑ i : (Σ s, Fin (k s)), g i • ∑ a, w i.1 i.2 a • u f J hw ⟨i.1, a⟩ =
        ∑ p : (Σ s, ι s), (∑ l, g ⟨p.1, l⟩ * w p.1 l p.2) • u f J hw p := by
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm (s := (Finset.univ : Finset (Fin (k s))))
        (t := (Finset.univ : Finset (ι s)))
    rw [hre] at hg
    have hc := (Fintype.linearIndependent_iff.mp (u_indep H hB1)) _ hg
    rintro ⟨s, l⟩
    have hs : ∑ l, g ⟨s, l⟩ • w s l = 0 := by
      funext a; simpa [Finset.sum_apply] using hc ⟨s, a⟩
    exact (Fintype.linearIndependent_iff.mp (hwi s)) (fun l => g ⟨s, l⟩) hs l
  · intro i; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hu _)
  · intro i y hy
    rw [← span_eq H hB1 V₀ hu hcard, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨d, rfl⟩ := hy
    rw [form_single H H.adjB H.symmB, form_single H H.adjC H.symmC]
    congr 1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hn := hwn i.1 i.2
    have key : ∀ b, ∑ a, (B (hw i.1 a) (hw i.1 b) - C (hw i.1 a) (hw i.1 b)) * w i.1 i.2 a = 0 :=
      fun b => by
        have := congrFun hn b
        simp only [mulVec, dotProduct, Matrix.sub_apply, gram, Matrix.of_apply,
          Pi.zero_apply] at this
        rw [← this]
        exact Finset.sum_congr rfl fun a _ => by rw [H.symmB, H.symmC]
    calc ∑ a, (∑ b, w i.1 i.2 a * d ⟨i.1, b⟩ * B (hw i.1 a) (hw i.1 b) -
          ∑ b, w i.1 i.2 a * d ⟨i.1, b⟩ * C (hw i.1 a) (hw i.1 b))
        = ∑ b, d ⟨i.1, b⟩ *
            ∑ a, (B (hw i.1 a) (hw i.1 b) - C (hw i.1 a) (hw i.1 b)) * w i.1 i.2 a := by
          simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by simp [key]

/-- The basis of `V₀` made of the slice vectors. -/
noncomputable def sliceBasis (H : SplitHyp e f t B C J hw) (hB1 : ∀ s, (gram B hw s).PosDef)
    (V₀ : Submodule ℝ V) (hu : ∀ p, u f J hw p ∈ V₀)
    (hcard : finrank ℝ V₀ = Fintype.card (Σ s, ι s)) : Basis (Σ s, ι s) ℝ V₀ :=
  (Basis.span (u_indep H hB1)).map (LinearEquiv.ofEq _ _ (span_eq H hB1 V₀ hu hcard))

theorem sliceBasis_apply (H : SplitHyp e f t B C J hw) (hB1 : ∀ s, (gram B hw s).PosDef)
    (V₀ : Submodule ℝ V) (hu : ∀ p, u f J hw p ∈ V₀)
    (hcard : finrank ℝ V₀ = Fintype.card (Σ s, ι s)) (p : Σ s, ι s) :
    (sliceBasis H hB1 V₀ hu hcard p : V) = u f J hw p := by
  simp [sliceBasis]

/-- The sector's third test: `Σ k s` linear functionals `ℓ` with `qB - C + Σ ℓ²` positive
definite on `V₀`. -/
theorem sector_T3 (H : SplitHyp e f t B C J hw) (hB1 : ∀ s, (gram B hw s).PosDef)
    (V₀ : Submodule ℝ V) (hu : ∀ p, u f J hw p ∈ V₀)
    (hcard : finrank ℝ V₀ = Fintype.card (Σ s, ι s)) (k : σ → ℕ) (q : ℝ)
    (Y : (s : σ) → Matrix (ι s) (Fin (k s)) ℝ)
    (hY : ∀ s, (q • gram B hw s - gram C hw s + Y s * (Y s)ᵀ).PosDef) :
    ∃ ℓ : (Σ s, Fin (k s)) → (V₀ →ₗ[ℝ] ℝ), ∀ x : V₀, x ≠ 0 →
      0 < q * B (x : V) (x : V) - C (x : V) (x : V) + ∑ i, (ℓ i x) ^ 2 := by
  set bu := sliceBasis H hB1 V₀ hu hcard with hbu
  refine ⟨fun i => Real.sqrt (cJ J i.1) • ∑ a, Y i.1 a i.2 • bu.coord ⟨i.1, a⟩, ?_⟩
  intro x hx
  set c : (Σ s, ι s) → ℝ := fun p => bu.repr x p with hcdef
  have hxc : (x : V) = ∑ p, c p • u f J hw p := by
    conv_lhs => rw [← bu.sum_repr x]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Submodule.coe_smul, hbu, sliceBasis_apply]
  have hc : c ≠ 0 := by
    intro h
    apply hx
    have h0 : bu.repr x = 0 := Finsupp.ext fun p => congrFun h p
    simpa using h0
  have hl : ∀ i : (Σ s, Fin (k s)),
      (Real.sqrt (cJ J i.1) • ∑ a, Y i.1 a i.2 • bu.coord ⟨i.1, a⟩) x =
        Real.sqrt (cJ J i.1) * ∑ a, Y i.1 a i.2 * c ⟨i.1, a⟩ := by
    intro i
    simp [LinearMap.sum_apply, Basis.coord_apply, hcdef, smul_eq_mul]
  simp only [hl]
  rw [hxc, form_lc H H.adjB H.symmB, form_lc H H.adjC H.symmC, Fintype.sum_sigma]
  have hsq : ∀ s, ∑ l, (Real.sqrt (cJ J s) * ∑ a, Y s a l * c ⟨s, a⟩) ^ 2 =
      cJ J s * ∑ l, (∑ a, Y s a l * c ⟨s, a⟩) ^ 2 := by
    intro s
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow, Real.sq_sqrt (cJ_pos J s).le]
  simp only [hsq]
  have hpos := block_pos J (fun s => q • gram B hw s - gram C hw s + Y s * (Y s)ᵀ) hY c hc
  have key : ∀ s, ∑ a, ∑ b, c ⟨s, a⟩ * c ⟨s, b⟩ *
      (q • gram B hw s - gram C hw s + Y s * (Y s)ᵀ) a b =
        q * ∑ a, ∑ b, c ⟨s, a⟩ * c ⟨s, b⟩ * B (hw s a) (hw s b) -
          ∑ a, ∑ b, c ⟨s, a⟩ * c ⟨s, b⟩ * C (hw s a) (hw s b) +
            ∑ l, (∑ a, Y s a l * c ⟨s, a⟩) ^ 2 := fun s => by
    rw [quad_identity]; simp [gram]
  simp only [key, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hpos
  rw [Finset.mul_sum]
  convert hpos using 2
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

end SplitLemma

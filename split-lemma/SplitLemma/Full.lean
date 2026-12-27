import SplitLemma.General

/-!
# Splitting by total spin on the whole space

With the hypotheses `SplitHyp` of part B, the vectors `f^r (hw s a)`, `0 ≤ r ≤ 2 J s`, are block-orthogonal
for `B` and `C`, with blocks indexed by `(s, r)` and scaling `∏_{i<r} (i+1)(2J-i) > 0`. If they lie in a
subspace `V₀` whose dimension is their number (for instance the whole space), the blocks' rank-lift tests give,
in any basis of `V₀`: `B` positive definite, the eigenvalue 1 of multiplicity `Σ (2J+1) k`, and every other
generalized eigenvalue below `q`.
-/

open Finset Matrix Module

namespace SplitLemma
namespace Full

set_option linter.unusedSectionVars false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*} [∀ s, Fintype (ι s)]
variable {e f t : Module.End ℝ V} {B C : LinearMap.BilinForm ℝ V} {J : σ → ℕ}
  {hw : (s : σ) → ι s → V}

theorem adj_f {D : LinearMap.BilinForm ℝ V} (hadj : ∀ x y, D (e x) y = D x (f y))
    (hsymm : ∀ x y, D x y = D y x) (x y : V) : D (f x) y = D x (e y) := by
  rw [hsymm, ← hadj, hsymm]

theorem t_selfadj {D : LinearMap.BilinForm ℝ V} (hef : e * f - f * e = t)
    (hadj : ∀ x y, D (e x) y = D x (f y)) (hsymm : ∀ x y, D x y = D y x) (x y : V) :
    D (t x) y = D x (t y) := by
  have ht : ∀ z, t z = e (f z) - f (e z) := fun z => by
    rw [← hef]; simp [Module.End.mul_apply]
  rw [ht x, ht y, LinearMap.map_sub₂, map_sub, hadj (f x) y, adj_f hadj hsymm (e x) y,
    ← adj_f hadj hsymm x (f y), ← hadj x (e y)]

/-- Highest-weight vectors of different spins are orthogonal. -/
theorem hw_orth {D : LinearMap.BilinForm ℝ V} (hef : e * f - f * e = t)
    (hadj : ∀ x y, D (e x) y = D x (f y)) (hsymm : ∀ x y, D x y = D y x) {h h' : V} {j j' : ℕ}
    (hh : t h = (2 * j : ℝ) • h) (hh' : t h' = (2 * j' : ℝ) • h') (hne : j ≠ j') : D h h' = 0 := by
  have h1 := t_selfadj hef hadj hsymm h h'
  rw [hh, hh', LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ((2 * j : ℝ) - 2 * j') * D h h' = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast (by linarith : (j : ℝ) = j')) hne
  · exact h3

/-- The scaling `∏_{i<r} (i+1)(2J-i)` of the vectors `f^r h`. -/
def cR (j r : ℕ) : ℝ := ∏ i ∈ range r, ((i : ℝ) + 1) * ((2 * j : ℝ) - i)

theorem cR_pos {j r : ℕ} (hr : r ≤ 2 * j) : 0 < cR j r := by
  unfold cR
  refine Finset.prod_pos fun i hi => mul_pos (by positivity) ?_
  have : i < r := mem_range.mp hi
  have : (i : ℝ) < 2 * j := by exact_mod_cast (by omega : i < 2 * j)
  linarith

theorem e_pow_f_pow_r (hef : e * f - f * e = t) (htf : t * f - f * t = -(2 : ℝ) • f) {h : V}
    {j : ℕ} (he : e h = 0) (hh : t h = (2 * j : ℝ) • h) (r : ℕ) :
    (e ^ r) ((f ^ r) h) = cR j r • h := by
  have := e_pow_f_pow hef htf he hh 0 r
  simpa [cR] using this

theorem full_diag {D : LinearMap.BilinForm ℝ V} (hef : e * f - f * e = t)
    (htf : t * f - f * t = -(2 : ℝ) • f) (hadj : ∀ x y, D (e x) y = D x (f y)) {h : V} {j : ℕ}
    (he : e h = 0) (hh : t h = (2 * j : ℝ) • h) (r : ℕ) (h' : V) :
    D ((f ^ r) h) ((f ^ r) h') = cR j r * D h h' := by
  rw [← adj_pow hadj, e_pow_f_pow_r hef htf he hh, LinearMap.map_smul₂, smul_eq_mul]

theorem full_lt {D : LinearMap.BilinForm ℝ V} (hef : e * f - f * e = t)
    (htf : t * f - f * t = -(2 : ℝ) • f) (hadj : ∀ x y, D (e x) y = D x (f y)) {h : V} {j : ℕ}
    (he : e h = 0) (hh : t h = (2 * j : ℝ) • h) {r r' : ℕ} (hr : r < r') (h' : V) :
    D ((f ^ r) h) ((f ^ r') h') = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, r' = (d + 1) + r := ⟨r' - r - 1, by omega⟩
  rw [← adj_pow hadj, pow_add, Module.End.mul_apply, e_pow_f_pow_r hef htf he hh, map_smul,
    pow_succ, Module.End.mul_apply, he, map_zero, smul_zero, LinearMap.map_zero₂]

/-- The vectors `f^r (hw s a)` of different blocks `(s, r)` are orthogonal. -/
theorem full_cross (H : SplitHyp e f t B C J hw) {D : LinearMap.BilinForm ℝ V}
    (hadj : ∀ x y, D (e x) y = D x (f y)) (hsymm : ∀ x y, D x y = D y x) {s s' : σ} {r r' : ℕ}
    (hne : s ≠ s' ∨ r ≠ r') (a : ι s) (b : ι s') :
    D ((f ^ r) (hw s a)) ((f ^ r') (hw s' b)) = 0 := by
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · exact full_lt H.hef H.htf hadj (H.he s a) (H.ht s a) hlt _
  · subst heq
    have hss : s ≠ s' := by rcases hne with h | h; exact h; exact absurd rfl h
    rw [full_diag H.hef H.htf hadj (H.he s a) (H.ht s a),
      hw_orth H.hef hadj hsymm (H.ht s a) (H.ht s' b) (fun h => hss (H.inj h)), mul_zero]
  · rw [hsymm]; exact full_lt H.hef H.htf hadj (H.he s' b) (H.ht s' b) hgt _

/-- The block index of the whole space: a spin block `s` and a level `r ≤ 2 J s`. -/
abbrev Idx (J : σ → ℕ) := Σ s : σ, Fin (2 * J s + 1)

/-- All the vectors `f^r (hw s a)`. -/
def uF (f : Module.End ℝ V) (J : σ → ℕ) (hw : (s : σ) → ι s → V)
    (q : Σ p : Idx J, ι p.1) : V :=
  (f ^ (q.1.2 : ℕ)) (hw q.1.1 q.2)

theorem bg_full (H : SplitHyp e f t B C J hw) {D : LinearMap.BilinForm ℝ V}
    (hadj : ∀ x y, D (e x) y = D x (f y)) (hsymm : ∀ x y, D x y = D y x) :
    Gen.BlockGram D (uF f J hw) (fun p : Idx J => cR (J p.1) p.2) (fun p => gram D hw p.1) where
  cross := by
    rintro ⟨s, r⟩ ⟨s', r'⟩ hne a b
    refine full_cross H hadj hsymm ?_ a b
    by_contra hc
    push Not at hc
    obtain ⟨rfl, hr⟩ := hc
    exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hr)))
  diag := by
    rintro ⟨s, r⟩ a b
    simp only [uF, gram, Matrix.of_apply]
    exact full_diag H.hef H.htf hadj (H.he s a) (H.ht s a) r _

theorem card_full : Fintype.card (Σ p : Idx J, ι p.1) = ∑ s, (2 * J s + 1) * Fintype.card (ι s) := by
  rw [Fintype.card_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  show ∑ _y : Fin (2 * J s + 1), Fintype.card (ι s) = (2 * J s + 1) * Fintype.card (ι s)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Splitting by total spin on a whole space, with the rank-lift lemma.** -/
theorem full_of_blocks (H : SplitHyp e f t B C J hw) (hB1 : ∀ s, (gram B hw s).PosDef)
    (V₀ : Submodule ℝ V) (hu : ∀ s a (r : ℕ), r ≤ 2 * J s → (f ^ r) (hw s a) ∈ V₀)
    (hcard : finrank ℝ V₀ = ∑ s, (2 * J s + 1) * Fintype.card (ι s)) (k : σ → ℕ)
    (w : (s : σ) → Fin (k s) → ι s → ℝ) (hwi : ∀ s, LinearIndependent ℝ (w s))
    (hwn : ∀ s l, (gram B hw s - gram C hw s) *ᵥ w s l = 0) (q : ℝ) (hq1 : q < 1)
    (Y : (s : σ) → Matrix (ι s) (Fin (k s)) ℝ)
    (hY : ∀ s, (q • gram B hw s - gram C hw s + Y s * (Y s)ᵀ).PosDef)
    {n : ℕ} (b : Basis (Fin n) ℝ V₀) :
    (gramIn B b).PosDef ∧
      finrank ℝ (RankLift.eig1 (gramIn B b) (gramIn C b)) = ∑ s, (2 * J s + 1) * k s ∧
      ∀ (lam : ℝ) (x : Fin n → ℝ), x ≠ 0 → gramIn C b *ᵥ x = lam • (gramIn B b *ᵥ x) →
        lam ≠ 1 → lam < q := by
  have HG : Gen.Hyp B C (uF f J hw) (fun p : Idx J => cR (J p.1) p.2) (fun p => gram B hw p.1)
      (fun p => gram C hw p.1) V₀ :=
    { symmB := H.symmB
      symmC := H.symmC
      bgB := bg_full H H.adjB H.symmB
      bgC := bg_full H H.adjC H.symmC
      cpos := fun p => cR_pos (by omega)
      posB := fun p => hB1 p.1
      symmGC := fun p => by ext a b; simp [gram, H.symmC]
      mem := fun q => hu _ _ _ (by have := q.1.2.isLt; omega)
      card := by rw [hcard, card_full] }
  obtain ⟨h1, h2, h3⟩ := Gen.sector_main HG (fun p => k p.1) (fun p => w p.1) (fun p => hwi p.1)
    (fun p => hwn p.1) q hq1 (fun p => Y p.1) (fun p => hY p.1) b
  refine ⟨h1, ?_, h3⟩
  rw [h2, Fintype.sum_sigma]
  simp

end Full
end SplitLemma

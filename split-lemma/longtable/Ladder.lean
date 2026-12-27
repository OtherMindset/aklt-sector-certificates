import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Splitting by total spin, part A: the ladder identity and cross-spin orthogonality

`e`, `f`, `t` are linear maps on a vector space `V` over a field with `[e, f] = t` and
`[t, f] = -2 f`. A highest-weight vector of spin `J` is an `h` with `e h = 0` and `t h = 2J h`.
If `e` and `f` are adjoint for a bilinear form `B`, that is `B (e x) y = B x (f y)`, then
`B (f^J h) (f^J' h') = 0` for `J ≠ J'` when `B` is symmetric, and
`B (f^J h) (f^J h') = (2J)! B h h'`.
-/

open Finset

namespace SplitLemma

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
variable {e f t : Module.End 𝕜 V}

theorem tf_apply (htf : t * f - f * t = -(2 : 𝕜) • f) (x : V) :
    t (f x) = f (t x) - (2 : 𝕜) • f x := by
  have := congrArg (fun g : Module.End 𝕜 V => g x) htf
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
  rw [sub_eq_iff_eq_add] at this
  rw [this, neg_smul, neg_add_eq_sub]

theorem ef_apply (hef : e * f - f * e = t) (x : V) : e (f x) = f (e x) + t x := by
  have := congrArg (fun g : Module.End 𝕜 V => g x) hef
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
  rw [← this]; abel

/-- Weights go down by 2 under `f`. -/
theorem weight_pow (htf : t * f - f * t = -(2 : 𝕜) • f) {h : V} {μ : 𝕜} (hh : t h = μ • h)
    (r : ℕ) : t ((f ^ r) h) = (μ - 2 * r) • (f ^ r) h := by
  induction r with
  | zero => simpa using hh
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, tf_apply htf, ih, map_smul, ← sub_smul]
    congr 1; push_cast; ring

/-- The ladder identity `e f^(r+1) h = (r+1)(μ - r) f^r h` for a highest-weight vector `h`. -/
theorem ladder (hef : e * f - f * e = t) (htf : t * f - f * t = -(2 : 𝕜) • f) {h : V} {μ : 𝕜}
    (he : e h = 0) (hh : t h = μ • h) (r : ℕ) :
    e ((f ^ (r + 1)) h) = (((r : 𝕜) + 1) * (μ - r)) • (f ^ r) h := by
  induction r with
  | zero => simp [ef_apply hef, he, hh]
  | succ r ih =>
    have hf : f ((f ^ r) h) = (f ^ (r + 1)) h := by rw [pow_succ', Module.End.mul_apply]
    rw [pow_succ' f (r + 1), Module.End.mul_apply, ef_apply hef, ih, map_smul, hf,
      weight_pow htf hh (r + 1), ← add_smul]
    congr 1; push_cast; ring

/-- `e^m f^(m+s) h = (∏_{i<m} (s+i+1)(μ-(s+i))) f^s h`. -/
theorem e_pow_f_pow (hef : e * f - f * e = t) (htf : t * f - f * t = -(2 : 𝕜) • f) {h : V}
    {μ : 𝕜} (he : e h = 0) (hh : t h = μ • h) (s m : ℕ) :
    (e ^ m) ((f ^ (m + s)) h) =
      (∏ i ∈ range m, (((s + i : ℕ) : 𝕜) + 1) * (μ - ((s + i : ℕ) : 𝕜))) • (f ^ s) h := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : m + 1 + s = (m + s) + 1 := by omega
    rw [h1, pow_succ e m, Module.End.mul_apply, ladder hef htf he hh (m + s), map_smul, ih,
      smul_smul, prod_range_succ, mul_comm, add_comm m s]

/-- `∏_{i<J} (i+1)(2J-i) = (2J)!`. -/
theorem prod_ladder_nat (J : ℕ) : ∏ i ∈ range J, (i + 1) * (2 * J - i) = (2 * J).factorial := by
  rw [prod_mul_distrib, prod_range_add_one_eq_factorial, ← Nat.descFactorial_eq_prod_range]
  have h := Nat.factorial_mul_descFactorial (n := 2 * J) (k := J) (by omega)
  rwa [show 2 * J - J = J by omega] at h

theorem prod_ladder [CharZero 𝕜] (J : ℕ) :
    ∏ i ∈ range J, (((0 + i : ℕ) : 𝕜) + 1) * ((2 * J : 𝕜) - ((0 + i : ℕ) : 𝕜)) =
      ((2 * J).factorial : 𝕜) := by
  rw [← prod_ladder_nat J, Nat.cast_prod]
  refine prod_congr rfl fun i hi => ?_
  have hi : i ≤ 2 * J := by rw [mem_range] at hi; omega
  push_cast [Nat.cast_sub hi, zero_add]; ring

/-- `e^J f^J h = (2J)! h` for a highest-weight vector of spin `J`. -/
theorem e_pow_f_pow_self [CharZero 𝕜] (hef : e * f - f * e = t)
    (htf : t * f - f * t = -(2 : 𝕜) • f) {h : V} {J : ℕ} (he : e h = 0)
    (hh : t h = (2 * J : 𝕜) • h) : (e ^ J) ((f ^ J) h) = ((2 * J).factorial : 𝕜) • h := by
  have := e_pow_f_pow hef htf he hh 0 J
  rwa [add_zero, prod_ladder, pow_zero, Module.End.one_apply] at this

variable {B : LinearMap.BilinForm 𝕜 V}

/-- Adjointness for powers: `B (e^n x) y = B x (f^n y)`. -/
theorem adj_pow (hadj : ∀ x y, B (e x) y = B x (f y)) (n : ℕ) (x y : V) :
    B ((e ^ n) x) y = B x ((f ^ n) y) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, hadj, ← Module.End.mul_apply, ← pow_succ']

/-- Normalization: `B (f^J h) (f^J h') = (2J)! B h h'`. -/
theorem norm_spin [CharZero 𝕜] (hef : e * f - f * e = t) (htf : t * f - f * t = -(2 : 𝕜) • f)
    (hadj : ∀ x y, B (e x) y = B x (f y)) {h : V} {J : ℕ} (he : e h = 0)
    (hh : t h = (2 * J : 𝕜) • h) (h' : V) :
    B ((f ^ J) h) ((f ^ J) h') = ((2 * J).factorial : 𝕜) * B h h' := by
  rw [← adj_pow hadj, e_pow_f_pow_self hef htf he hh, LinearMap.map_smul₂, smul_eq_mul]

theorem orth_lt [CharZero 𝕜] (hef : e * f - f * e = t) (htf : t * f - f * t = -(2 : 𝕜) • f)
    (hadj : ∀ x y, B (e x) y = B x (f y)) {h : V} {J J' : ℕ} (he : e h = 0)
    (hh : t h = (2 * J : 𝕜) • h) (hJ : J < J') (h' : V) :
    B ((f ^ J) h) ((f ^ J') h') = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, J' = (d + 1) + J := ⟨J' - J - 1, by omega⟩
  rw [← adj_pow hadj, pow_add, Module.End.mul_apply, e_pow_f_pow_self hef htf he hh, map_smul,
    pow_succ, Module.End.mul_apply, he, map_zero, smul_zero, LinearMap.map_zero₂]

/-- Orthogonality across spins: `B (f^J h) (f^J' h') = 0` for `J ≠ J'`. -/
theorem orth_spin [CharZero 𝕜] (hef : e * f - f * e = t) (htf : t * f - f * t = -(2 : 𝕜) • f)
    (hadj : ∀ x y, B (e x) y = B x (f y)) (hsymm : ∀ x y, B x y = B y x) {h h' : V} {J J' : ℕ}
    (he : e h = 0) (hh : t h = (2 * J : 𝕜) • h) (he' : e h' = 0)
    (hh' : t h' = (2 * J' : 𝕜) • h') (hJ : J ≠ J') : B ((f ^ J) h) ((f ^ J') h') = 0 := by
  rcases lt_or_gt_of_ne hJ with hlt | hgt
  · exact orth_lt hef htf hadj he hh hlt h'
  · rw [hsymm]; exact orth_lt hef htf hadj he' hh' hgt h

end SplitLemma
